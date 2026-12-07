Require Import Syntax.im_syntax.
Require Import Kripke.kripke_sem.
Require Import Sahlqvist_prelims.sahlqvist_syntax.

(** * Valuations on a fixed frame

    The minimum-valuation argument compares valuations at the same world
    of the same frame. Each valuation assigns to every proposition letter
    an upward-closed set of worlds containing the exploding world.
    Pairing the valuation with its frame gives the model used by [forces]. *)

Record valuation (F : frame) := {
  vholds : @nodes F -> nat -> Prop;
  vup : forall x y, @ireachable F x y ->
    forall p, vholds x p -> vholds y p;
  vexpl : forall p, vholds (@expl F) p
}.

Arguments vholds {F} _ _ _.
Arguments vup {F} _ _ _ _ _ _.
Arguments vexpl {F} _ _.

Definition vmodel {F : frame} (V : valuation F) : model :=
  {| fra := F;
     val := vholds V;
     persist := vup V;
     val_expl := vexpl V |}.

Definition model_valuation (M : model) : valuation (@fra M) :=
  {| vholds := @val M;
     vup := @persist M;
     vexpl := @val_expl M |}.

Lemma vmodel_model_valuation (M : model) :
  vmodel (model_valuation M) = M.
Proof.
  destruct M. reflexivity.
Qed.

(** * Validity on a frame

    A formula is valid on [F] when it holds at every world under every
    valuation on [F]. Quantifying over these valuations gives the same
    notion as [fvalid], which quantifies over models with frame [F]. *)

Definition frame_valid (F : frame) (φ : form) : Prop :=
  forall (V : valuation F) w, forces (vmodel V) w φ.

Lemma frame_valid_iff_fvalid (F : frame) (φ : form) :
  frame_valid F φ <-> fvalid F φ.
Proof.
  unfold frame_valid, fvalid, mvalid.
  split.
  - intros H M Hframe. subst F.
    rewrite <- (vmodel_model_valuation M).
    apply H.
  - intros H V w.
    exact (H (vmodel V) eq_refl w).
Qed.

(** * Monotonicity of positive formulas

    We order valuations by inclusion at each proposition letter. Truth
    of a positive formula is preserved when the valuation grows. This lets
    us check a positive consequent under the least valuation satisfying
    a given branch at a world. *)

Definition valuation_le {F : frame} (V U : valuation F) : Prop :=
  forall w p, vholds V w p -> vholds U w p.

Lemma positive_monotone {F : frame} (V U : valuation F) (φ : form) :
  positive φ -> valuation_le V U ->
  forall w, forces (vmodel V) w φ -> forces (vmodel U) w φ.
Proof.
  intros Hpos Hle.
  induction Hpos as
    [p | | |φ ψ Hp IHp Hq IHq |φ ψ Hp IHp Hq IHq
       |φ Hp IHp |φ Hp IHp]; intros w Hforce; cbn in *.
  - exact (Hle w p Hforce).
  - exact Hforce.
  - intros y Hwy Hbot. exact Hbot.
  - destruct Hforce as [Hφ Hψ]. split.
    + exact (IHp w Hφ).
    + exact (IHq w Hψ).
  - destruct Hforce as [Hφ | Hψ].
    + left. exact (IHp w Hφ).
    + right. exact (IHq w Hψ).
  - intros y Hwy z Hyz. apply IHp.
    exact (Hforce y Hwy z Hyz).
  - intros y Hwy. destruct (Hforce y Hwy) as [z [Hyz Hz]].
    exists z. split; [exact Hyz | exact (IHp z Hz)].
Qed.

(** * Paths for iterated boxes

    Each box contributes an intuitionistic step followed by a modal step.
    After the last modal step we may still move upwards, by persistence.
    Thus [box_path F 0] is the intuitionistic preorder itself. *)

Fixpoint box_path (F : frame) (n : nat) (x y : @nodes F) : Prop :=
  match n with
  | 0 => @ireachable F x y
  | S k => exists u v,
      @ireachable F x u /\ @mreachable F u v /\ box_path F k v y
  end.

Lemma box_path_up {F : frame} (n : nat) (x y z : @nodes F) :
  box_path F n x y -> @ireachable F y z -> box_path F n x z.
Proof.
  revert x y z.
  induction n as [|n IH]; intros x y z Hpath Hyz.
  - cbn in *. eapply ireach_tran; eassumption.
  - destruct Hpath as [u [v [Hxu [Huv Hvy]]]].
    exists u, v. split; [exact Hxu |].
    split; [exact Huv |].
    eapply IH; eassumption.
Qed.

Lemma box_path_start {F : frame} (n : nat) (x y z : @nodes F) :
  @ireachable F x y -> box_path F n y z -> box_path F n x z.
Proof.
  intros Hxy Hpath. destruct n as [|n].
  - cbn in *. eapply ireach_tran; eassumption.
  - destruct Hpath as [u [v [Hyu [Huv Hvz]]]].
    exists u, v. split.
    + eapply ireach_tran; eassumption.
    + split; assumption.
Qed.

(** Forcing [iter_box n φ] at [w] amounts to forcing [φ] at every endpoint
    of such a path from [w]. Applied to a boxed atom, this tells us where
    its proposition letter must hold in the minimum valuation. *)

Lemma iter_box_forces {F : frame} (V : valuation F)
    (n : nat) (φ : form) (w : @nodes F) :
  forces (vmodel V) w (iter_box n φ) <->
  forall z, box_path F n w z -> forces (vmodel V) z φ.
Proof.
  revert w. induction n as [|n IH]; intro w.
  - cbn [iter_box box_path]. split.
    + intros H z Hwz. eapply Persistence; eassumption.
    + intro H. apply H. apply ireach_refl.
  - cbn [iter_box forces box_path]. split.
    + intros H z [u [v [Hwu [Huv Hvz]]]].
      exact (proj1 (IH v) (H u Hwu v Huv) z Hvz).
    + intros H u Hwu v Huv. apply (proj2 (IH v)).
      intros z Hvz. apply H. exists u, v.
      repeat split; assumption.
Qed.
