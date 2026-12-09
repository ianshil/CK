(** * A sufficient frame condition for Scott--Lemmon schemes

    The condition is defined for every final diamond exponent [ell]. The
    semantic proof covers [ell = 0] and [ell = 1] on backward-confluent
    frames, without assuming diamond distributivity. *)

From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Complepth Require Import general_epth_completeness.
From Syntax Require Export Scott_Lemmon_syntax.

(** ** Paths, alternating choices, and their meeting point

    Fix a path of [k] modal steps from [w] to [v]. Either [v] reaches the
    exploding world in [ell] steps, or the game starting at [w] must reach
    its terminal condition. Each path counts only modal steps, with a
    zero-length path relating a world to itself. *)

Fixpoint Scott_Lemmon_path (F : frame) (n : nat)
    (x y : @nodes F) : Prop :=
  match n with
  | 0 => x = y
  | S n => exists z, @mreachable F x z /\ Scott_Lemmon_path F n z y
  end.

(* m alternating choices: choose a future, then handle every modal successor.
   At m = 0 the terminal condition is applied at the starting world. *)

Fixpoint Scott_Lemmon_game (F : frame) (m : nat)
    (Q : @nodes F -> Prop) (x : @nodes F) : Prop :=
  match m with
  | 0 => Q x
  | S m => exists x', @ireachable F x x' /\
      forall y, @mreachable F x' y -> Scott_Lemmon_game F m Q y
  end.

(* The two branches meet after n steps from a future of z, and ell steps
   from the target v. At ell = 0 the common endpoint must be v itself. *)

Definition Scott_Lemmon_terminal (F : frame) (n ell : nat)
    (v z : @nodes F) : Prop :=
  exists u u', @ireachable F z u /\
    Scott_Lemmon_path F n u u' /\ Scott_Lemmon_path F ell v u'.

Definition Scott_Lemmon_frame_condition (F : frame)
    (m n k ell : nat) : Prop :=
  forall w v, Scott_Lemmon_path F k w v ->
    Scott_Lemmon_path F ell v (@expl F) \/
    Scott_Lemmon_game F m (Scott_Lemmon_terminal F n ell v) w.

Definition Scott_Lemmon_34_frame_condition
    (F : frame) (m n k : nat) : Prop :=
  Scott_Lemmon_frame_condition F m n k 0.

Definition Scott_Lemmon_34_one_diamond_frame_condition
    (F : frame) (m n k : nat) : Prop :=
  Scott_Lemmon_frame_condition F m n k 1.

(* These reductions explain the exploding-world alternative in each variant. *)

Lemma Scott_Lemmon_path_zero F x y :
  Scott_Lemmon_path F 0 x y <-> x = y.
Proof. reflexivity. Qed.

Lemma Scott_Lemmon_path_one F x y :
  Scott_Lemmon_path F 1 x y <-> @mreachable F x y.
Proof.
  cbn. split.
  - intros [z [Hxz ->]]. exact Hxz.
  - intro Hxy. exists y. auto.
Qed.

(** ** Reading iterated boxes along modal paths

    If [slf_box n A] holds at [w], then [A] holds at the end of every
    [n]-step modal path starting at an intuitionistic future of [w].
    Backward confluence gives the converse by lifting a future of an
    endpoint back to a future of the starting world. *)

Lemma Scott_Lemmon_path_lift F : backward_confluent F ->
  forall n x y z, Scott_Lemmon_path F n x y -> @ireachable F y z ->
  exists x', @ireachable F x x' /\ Scott_Lemmon_path F n x' z.
Proof.
  intros Hback n. induction n as [|n IH]; cbn; intros x y z Hxy Hyz.
  - subst y. exists z. auto.
  - destruct Hxy as [u [Hxu Huy]].
    destruct (IH u y z Huy Hyz) as [u' [Huu' Hu'z]].
    destruct (Hback x u u' Hxu Huu') as [x' [Hxx' Hx'u']].
    exists x'. split; [exact Hxx' |]. exists u'. auto.
Qed.

Lemma Scott_Lemmon_box_path (M : model) n A :
  forall w, forces M w (slf_box n A) ->
  forall u v, ireachable w u -> Scott_Lemmon_path (@fra M) n u v ->
    forces M v A.
Proof.
  induction n as [|n IH]; cbn; intros w HA u v Hwu Hpath.
  - subst v. eapply Persistence; eassumption.
  - destruct Hpath as [z [Huz Hzv]].
    exact (IH z (HA u Hwu z Huz) z v (ireach_refl z) Hzv).
Qed.

Lemma Scott_Lemmon_box_pure_sufficient (M : model) :
  backward_confluent (@fra M) -> forall k A w,
  (forall u v, ireachable w u -> Scott_Lemmon_path (@fra M) k u v ->
    forces M v A) -> forces M w (slf_box k A).
Proof.
  intros Hback k. induction k as [|k IH]; cbn; intros A w Hpaths.
  - exact (Hpaths w w (ireach_refl w) eq_refl).
  - intros t Hwt u Htu. apply (IH A u).
    intros u' v Huu' Hu'v.
    destruct (Hback t u u' Htu Huu') as [t' [Htt' Ht'u']].
    apply (Hpaths t' v).
    + eapply ireach_tran; eassumption.
    + exists u'. auto.
Qed.

(** Lemma 2.7 of Canonicity Chronicles for Constructive Modal Logics.
    Iterated boxes quantify over modal paths from each future of the
    starting world. A final diamond requires a witness one modal step
    beyond each endpoint.
*)

Lemma backward_confluent_box_paths (M : model) n A w :
  backward_confluent (@fra M) ->
  (forces M w (slf_box n A) <->
   forall v u, ireachable w v -> Scott_Lemmon_path (@fra M) n v u ->
     forces M u A) /\
  (forces M w (slf_box n (◊ A)) <->
   forall v u, ireachable w v -> Scott_Lemmon_path (@fra M) n v u ->
     exists s, mreachable u s /\ forces M s A).
Proof.
  intro Hback. split.
  - split.
    + apply Scott_Lemmon_box_path.
    + apply Scott_Lemmon_box_pure_sufficient, Hback.
  - split.
    + intros Hbox v u Hwv Hpath.
      exact (Scott_Lemmon_box_path M n (◊ A) w Hbox v u Hwv Hpath
               u (ireach_refl u)).
    + intro Hpaths. apply (Scott_Lemmon_box_pure_sufficient M Hback).
      intros v u Hwv Hpath t Hut.
      destruct (Scott_Lemmon_path_lift (@fra M) Hback n v u t Hpath Hut)
        as [v' [Hvv' Hpath']].
      apply (Hpaths v' t); [eapply ireach_tran; eassumption | exact Hpath'].
Qed.

(** ** From the frame condition to validity

    At each future chosen by the game, an initial diamond in the antecedent
    supplies a modal successor. After [m] choices, the [n] boxes carry the
    formula to the common endpoint. The final step turns such witnesses at
    every future of [v] into the required zero or one diamond. *)

Lemma Scott_Lemmon_game_realize (M : model) m n ell v :
  forall w A,
  Scott_Lemmon_game (@fra M) m (Scott_Lemmon_terminal (@fra M) n ell v) w ->
  forces M w (slf_dia m (slf_box n A)) ->
  exists z, Scott_Lemmon_path (@fra M) ell v z /\ forces M z A.
Proof.
  induction m as [|m IH]; cbn; intros w A Hgame Hleft.
  - destruct Hgame as [u [z [Hwu [Huz Hvz]]]].
    exists z. split; [exact Hvz |]. eapply Scott_Lemmon_box_path; eassumption.
  - destruct Hgame as [w' [Hww' Hfuture]].
    destruct (Hleft w' Hww') as [u [Hw'u Hleftu]].
    exact (IH u A (Hfuture u Hw'u) Hleftu).
Qed.

(* For zero or one diamond, witnesses at every future are exactly what the
   forcing clause needs. No collapse of iterated diamonds is used. *)

Lemma Scott_Lemmon_short_diamond (M : model) ell A v :
  (ell = 0 \/ ell = 1) ->
  (forall v', ireachable v v' ->
    exists z, Scott_Lemmon_path (@fra M) ell v' z /\ forces M z A) ->
  forces M v (slf_dia ell A).
Proof.
  intros [-> | ->] Hpaths.
  - destruct (Hpaths v (ireach_refl v)) as [z [Hvz Hz]].
    cbn in Hvz. subst z. exact Hz.
  - cbn. intros v' Hvv'.
    destruct (Hpaths v' Hvv') as [z [Hv'z Hz]].
    exists z. split; [apply Scott_Lemmon_path_one, Hv'z | exact Hz].
Qed.

Theorem sufficient_Scott_Lemmon F m n k ell :
  (ell = 0 \/ ell = 1) ->
  backward_confluent F -> Scott_Lemmon_frame_condition F m n k ell ->
  forall A, fvalid F (Scott_Lemmon m n k ell A).
Proof.
  intros Hell Hback Hframe A M HM w. subst F.
  change (forces M w
    ((slf_dia m (slf_box n A)) → (slf_box k (slf_dia ell A)))).
  cbn [forces]. intros s Hws Hleft.
  apply (Scott_Lemmon_box_pure_sufficient M Hback k (slf_dia ell A) s).
  intros t v Hst Htv. apply Scott_Lemmon_short_diamond; [exact Hell |].
  intros v' Hvv'.
  destruct (Scott_Lemmon_path_lift (@fra M) Hback k t v v' Htv Hvv')
    as [t' [Htt' Ht'v']].
  destruct (Hframe t' v' Ht'v') as [Hv'expl | Hgame].
  - exists expl. split; [exact Hv'expl | apply Expl].
  - apply (Scott_Lemmon_game_realize M m n ell v' t' A Hgame).
    eapply Persistence; [exact Hleft |]. eapply ireach_tran; eassumption.
Qed.

Theorem sufficient_Scott_Lemmon_34 F m n k :
  backward_confluent F -> Scott_Lemmon_34_frame_condition F m n k ->
  forall A, fvalid F (Scott_Lemmon_34 m n k A).
Proof. apply sufficient_Scott_Lemmon. left. reflexivity. Qed.

Theorem sufficient_Scott_Lemmon_34_one_diamond F m n k :
  backward_confluent F -> Scott_Lemmon_34_one_diamond_frame_condition F m n k ->
  forall A, fvalid F (Scott_Lemmon_34_one_diamond m n k A).
Proof. apply sufficient_Scott_Lemmon. right. reflexivity. Qed.

(** ** Four diamond and Geach

    For four diamond the initial [k]-path has length zero, so the game
    argument applies directly without backward confluence. Geach is the
    instance with [m], [n], [k], and [ell] all equal to one. *)

Section Examples.

Lemma sufficient_four_diamond F :
  Scott_Lemmon_34_one_diamond_frame_condition F 2 0 0 ->
  forall A, fvalid F (Scott_Lemmon_four_diamond A).
Proof.
  intros Hframe A M HM w. subst F. intros s Hws Hleft.
  apply (Scott_Lemmon_short_diamond M 1 A s); [right; reflexivity |].
  intros t Hst. destruct (Hframe t t eq_refl) as [Hexpl | Hgame].
  - exists expl. split; [exact Hexpl | apply Expl].
  - apply (Scott_Lemmon_game_realize M 2 0 1 t t A Hgame).
    eapply Persistence; eassumption.
Qed.

Corollary sufficient_geach F :
  backward_confluent F -> Scott_Lemmon_34_one_diamond_frame_condition F 1 1 1 ->
  forall A, fvalid F (Scott_Lemmon_geach A).
Proof. exact (sufficient_Scott_Lemmon_34_one_diamond F 1 1 1). Qed.

End Examples.

Print Assumptions sufficient_Scott_Lemmon.
Print Assumptions sufficient_Scott_Lemmon_34.
Print Assumptions sufficient_Scott_Lemmon_34_one_diamond.
