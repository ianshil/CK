From Stdlib Require Import Arith Lia Logic.Classical_Prop.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Complepth.SL.limit Require Import Diamond_density_algebra Diamond_density_interpretation.

(** * Separating points by their theories

    Observing the space up to a cutoff sends each later point to its
    own limit. For a sufficiently large cutoff two distinct points have
    distinct observations. The points giving a particular observation
    form a clopen, so a formula naming it distinguishes their theories. *)

Local Definition density_observe (N : nat) (x : density_point) :=
  match x with
  | density_a n => if n <? N then x else density_ainf
  | density_b n => if n <? N then x else density_binf
  | _ => x
  end.

Local Lemma density_observe_eventually x :
  exists k, forall N, k <= N -> density_observe N x = x.
Proof.
  destruct x as [|n| |n|].
  - exists 0. reflexivity.
  - exists (S n). intros N H. unfold density_observe. rewrite (proj2 (Nat.ltb_lt n N) H). reflexivity.
  - exists 0. reflexivity.
  - exists (S n). intros N H. unfold density_observe. rewrite (proj2 (Nat.ltb_lt n N) H). reflexivity.
  - exists 0. reflexivity.
Qed.

Lemma density_points_separate x y :
  (forall A, density_point_theory x A <-> density_point_theory y A) -> x = y.
Proof.
  intros Hsame.
  destruct (density_observe_eventually x) as [i Hx].
  destruct (density_observe_eventually y) as [j Hy].
  set (N := Nat.max i j).
  set (P := fun z => density_observe N z = x).
  assert (Hcl : density_clopen P).
  { exists N. intros n Hn. unfold P, density_observe.
    rewrite (proj2 (Nat.ltb_ge n N) Hn). tauto. }
  destruct (density_name_exists P Hcl) as [A HA].
  assert (HPx : P x) by (apply Hx, Nat.le_max_l).
  assert (HPy : P y) by (apply (HA y), (Hsame A), (HA x), HPx).
  unfold P in HPy. rewrite Hy in HPy by apply Nat.le_max_r. symmetry. exact HPy.
Qed.

(** * Realising a theory at a point

    Suppose a proper, deductively closed theory contains every formula
    true throughout the space. If each point missed a member of the
    theory, formulas missed at the two limits would exclude both tails.
    Finitely many further conjuncts would exclude the root and the
    remaining points. The resulting conjunction and its everywhere-true
    negation would then both belong to the theory. *)

Section TheoryClassification.
Variable D : form -> Prop.
Hypothesis Hclosed : closed density_axioms D.

Local Lemma density_conjoin A B : D A -> D B -> D (A ∧ B).
Proof. intros HA HB. apply Hclosed, ND_AndI; apply Id; assumption. Qed.

Local Lemma density_exclude_prefix
    (Hmiss : forall x, exists A, D A /\ ~ density_eval A x) N :
  exists F, D F /\ ~ density_eval F density_root /\
    forall n, n < N ->
      ~ density_eval F (density_a n) /\ ~ density_eval F (density_b n).
Proof.
  induction N as [|N IH].
  - destruct (Hmiss density_root) as [F [HF Hroot]].
    exists F. repeat split; auto; lia.
  - destruct IH as [F [HF [Hroot Hprefix]]].
    destruct (Hmiss (density_a N)) as [A [HA HnotA]].
    destruct (Hmiss (density_b N)) as [B [HB HnotB]].
    exists (F ∧ (A ∧ B)). split.
    + apply density_conjoin; [exact HF | apply density_conjoin; assumption].
    + split; [intros [H _]; exact (Hroot H) |].
      intros n Hn. destruct (Nat.eq_dec n N) as [-> | Hlt].
      * split; [intros [_ [H _]]; exact (HnotA H) | intros [_ [_ H]]; exact (HnotB H)].
      * destruct (Hprefix n (ltac:(lia))) as [Ha Hb].
        split; intros [H _]; contradiction.
Qed.

Local Lemma density_realize
    (Hproper : ~ D ⊥)
    (Htop : forall A, (forall x, density_eval A x) -> D A) :
  exists x, forall A, D A -> density_eval A x.
Proof.
  apply NNPP. intro Hnone.
  assert (Hmiss : forall x, exists A, D A /\ ~ density_eval A x).
  { intro x. apply NNPP. intro H. apply Hnone. exists x.
    intros A HA. apply NNPP. intro Hx. apply H. exists A. auto. }
  destruct (Hmiss density_ainf) as [A [HA Ha]].
  destruct (Hmiss density_binf) as [B [HB Hb]].
  set (tail := A ∧ B).
  assert (Hainf : ~ density_eval tail density_ainf) by (intros [H _]; exact (Ha H)).
  assert (Hbinf : ~ density_eval tail density_binf) by (intros [_ H]; exact (Hb H)).
  destruct (density_eval_clopen tail) as [N Htail].
  destruct (density_exclude_prefix Hmiss N) as [F [HF [Hroot Hprefix]]].
  assert (Hneg : D (¬ (tail ∧ F))).
  { apply Htop. intros x [Ht Hf]. destruct x as [|n| |n|].
    - exact (Hroot Hf).
    - destruct (le_lt_dec N n) as [Hle | Hlt].
      + apply Hainf, (proj1 (Htail n Hle)), Ht.
      + exact (proj1 (Hprefix n Hlt) Hf).
    - exact (Hainf Ht).
    - destruct (le_lt_dec N n) as [Hle | Hlt].
      + apply Hbinf, (proj2 (Htail n Hle)), Ht.
      + exact (proj2 (Hprefix n Hlt) Hf).
    - exact (Hbinf Ht). }
  apply Hproper, Hclosed. eapply MP; apply Id.
  - exact Hneg.
  - apply density_conjoin; [apply density_conjoin; assumption | exact HF].
Qed.

(** * Classifying proper prime theories

    Realisation gives inclusion in a point theory. Since each formula
    disjoined with its negation denotes the whole space, primeness gives
    the converse inclusion. Separation above ensures the point is unique. *)

Theorem density_classify :
  prime D -> ~ D ⊥ -> (forall A, (forall x, density_eval A x) -> D A) ->
  exists x, forall A, D A <-> density_point_theory x A.
Proof.
  intros Hprime Hproper Htop.
  destruct (density_realize Hproper Htop) as [x Hx].
  exists x. intro A. split; [apply Hx |].
  intro HA. assert (Hdec : D (A ∨ (¬ A))).
  { apply Htop. intros y. apply classic. }
  destruct (Hprime _ _ Hdec) as [H | Hneg]; [exact H |].
  exfalso. exact (Hx (¬ A) Hneg HA).
Qed.
End TheoryClassification.
