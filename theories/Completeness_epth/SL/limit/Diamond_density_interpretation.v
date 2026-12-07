From Stdlib Require Import Ensembles Logic.Classical_Prop Logic.ProofIrrelevance
  Arith.Cantor Arith.PeanoNat Lia Lists.List.
From Syntax Require Import im_syntax Scott_Lemmon_syntax.
From GHC Require Import CKH_export extra_properties.
From Algebra.CK_algebras Require Import ck_algebra.
From Algebra.Algebraic_completeness Require Import algebra_soundness
  degree_completeness.
From Complepth.SL.limit Require Export Diamond_density_algebra.

(** * The CK-algebra of clopens

    Order the clopens by inclusion and equip them with the propositional
    and modal operations on the density space. This makes the algebraic
    soundness theorem available for reasoning about formulas at its points. *)

Definition density_element := { P : density_set | density_clopen P }.

Lemma density_element_ext (P Q : density_element) :
  (forall x, proj1_sig P x <-> proj1_sig Q x) -> P = Q.
Proof.
  destruct P as [P HP], Q as [Q HQ]. cbn. intro H.
  assert (E : P = Q).
  { apply Extensionality_Ensembles. split; intros x Hx; apply H, Hx. }
  subst Q. f_equal. apply proof_irrelevance.
Qed.

Definition density_ck_algebra : ck_algebra.
Proof.
  refine {| alg_carrier := density_element;
            alg_le := fun P Q => density_subset (proj1_sig P) (proj1_sig Q);
            alg_top := exist _ _ density_clopen_top;
            alg_bot := exist _ _ density_clopen_bottom;
            alg_meet := fun P Q => exist _ _
              (density_clopen_intersection _ _ (proj2_sig P) (proj2_sig Q));
            alg_join := fun P Q => exist _ _
              (density_clopen_union _ _ (proj2_sig P) (proj2_sig Q));
            alg_imp := fun P Q => exist _ _
              (density_clopen_implication _ _ (proj2_sig P) (proj2_sig Q));
            alg_box := fun P => exist _ _ (density_box_clopen (proj1_sig P));
            alg_diamond := fun P => exist _ _
              (density_diamond_clopen _ (proj2_sig P)) |}.
  - firstorder.
  - firstorder.
  - intros P Q HP HQ. apply density_element_ext. firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - firstorder.
  - apply density_element_ext. cbn. unfold density_box. firstorder.
  - intros P Q. apply density_element_ext. cbn. unfold density_box. firstorder.
  - intros P Q. apply density_diamond_monotone. firstorder.
  - intros P Q x [Hall Hdia]. revert Hdia. apply density_diamond_monotone.
    intros y Hy. split; [apply Hall | exact Hy].
Defined.

(** * Coding the two convergent sequences

    A clopen is determined by its value at the root and an eventually
    constant sequence of bits on each arm. Nested Cantor pairs record
    the bits below a common cutoff and the value on the remaining tail,
    including its limit. *)

Fixpoint density_read_arm (bound code n : nat) : Prop :=
  match bound with
  | 0 => code <> 0
  | S b =>
      match n with
      | 0 => fst (of_nat code) <> 0
      | S k => density_read_arm b (snd (of_nat code)) k
      end
  end.

Lemma density_arm_tail bound code n : bound <= n ->
  (density_read_arm bound code n <-> density_read_arm bound code bound).
Proof.
  revert code n. induction bound as [|b IH]; intros code n H.
  - reflexivity.
  - destruct n as [|n]; [lia |]. cbn. apply IH. lia.
Qed.

Lemma density_encode_arm bound (P : nat -> Prop) :
  (forall n, bound <= n -> (P n <-> P bound)) ->
  exists code, forall n, density_read_arm bound code n <-> P n.
Proof.
  revert P. induction bound as [|b IH]; intros P Htail.
  - destruct (classic (P 0)).
    + exists 1. intro n. rewrite (Htail n (Nat.le_0_l n)). cbn. intuition discriminate.
    + exists 0. intro n. rewrite (Htail n (Nat.le_0_l n)). cbn. tauto.
  - destruct (IH (fun n => P (S n))) as [tail Hbits].
    { intros n Hn. apply Htail. lia. }
    destruct (classic (P 0)) as [Hz | Hz].
    + exists (to_nat (1,tail)). intros [|n]; cbn [density_read_arm];
        rewrite cancel_of_to; cbn [fst snd]; [intuition discriminate | apply Hbits].
    + exists (to_nat (0,tail)). intros [|n]; cbn [density_read_arm];
        rewrite cancel_of_to; cbn [fst snd]; [tauto | apply Hbits].
Qed.

Definition density_decode (bound root left right : nat) (x : density_point) : Prop :=
  match x with
  | density_root => root <> 0
  | density_a n => density_read_arm bound left n
  | density_ainf => density_read_arm bound left bound
  | density_b n => density_read_arm bound right n
  | density_binf => density_read_arm bound right bound
  end.

Lemma density_decode_clopen bound root left right :
  density_clopen (density_decode bound root left right).
Proof. exists bound. intros n Hn. split; apply density_arm_tail, Hn. Qed.

(** * A valuation that names every clopen

    Reserve atom zero for the density formula. The remaining atoms
    decode the root value and the two sequences, so every clopen is
    the denotation of an atom under this single algebraic valuation. *)

Definition density_atom (n : nat) : density_element :=
  match n with
  | 0 => exist _ _ density_clopen_bottom
  | S code =>
      let '(bound, rest) := of_nat code in
      let '(root, arms) := of_nat rest in
      let '(a, b) := of_nat arms in
      exist _ _ (density_decode_clopen bound root a b)
  end.

Definition density_eval (A : form) : density_set :=
  proj1_sig (alg_eval density_ck_algebra density_atom A).

Lemma density_eval_clopen A : density_clopen (density_eval A).
Proof. exact (proj2_sig (alg_eval density_ck_algebra density_atom A)). Qed.

Lemma density_atom_name_exists P : density_clopen P ->
  exists n : nat, forall x, density_eval (# (S n)) x <-> P x.
Proof.
  intros [bound Htail].
  destruct (density_encode_arm bound (fun n => P (density_a n))) as [left Hl].
  { intros n Hn. transitivity (P density_ainf).
    - apply (proj1 (Htail n Hn)).
    - symmetry. apply (proj1 (Htail bound (Nat.le_refl bound))). }
  destruct (density_encode_arm bound (fun n => P (density_b n))) as [right Hr].
  { intros n Hn. transitivity (P density_binf).
    - apply (proj2 (Htail n Hn)).
    - symmetry. apply (proj2 (Htail bound (Nat.le_refl bound))). }
  assert (Hroot : exists r : nat, r <> 0 <-> P density_root).
  { destruct (classic (P density_root)); [exists 1 | exists 0]; intuition discriminate. }
  destruct Hroot as [root Hroot].
  exists (to_nat (bound, to_nat (root, to_nat (left, right)))).
  unfold density_eval. cbn [alg_eval density_atom]. rewrite !cancel_of_to.
  cbn [proj1_sig]. intros [|n| |n|]; cbn [density_decode].
  - exact Hroot.
  - apply Hl.
  - rewrite Hl. apply (proj1 (Htail bound (Nat.le_refl bound))).
  - apply Hr.
  - rewrite Hr. apply (proj2 (Htail bound (Nat.le_refl bound))).
Qed.

Corollary density_name_exists P : density_clopen P ->
  exists A : form, forall x, density_eval A x <-> P x.
Proof.
  intro HP. destruct (density_atom_name_exists P HP) as [n Hn].
  exists (# (S n)). exact Hn.
Qed.

(** * Point theories for CK extended by density

    The theory of a point consists of the formulas whose denotations
    contain it. The algebra validates the density scheme, so soundness
    gives deductive closure for the extended calculus. Primeness follows
    from the interpretation of disjunction as union. *)

Definition density_schemes := Singleton form (Scott_Lemmon_density (# 0)).
Definition density_axioms := epth_schema_axioms density_schemes.
Definition density_point_theory (x : density_point) (A : form) := density_eval A x.

Lemma density_algebra_validates : ck_algebra_class density_schemes density_ck_algebra.
Proof.
  intros A HA V. inversion HA; subst. apply density_element_ext.
  intros x. split; [intros _; exact I |]. intros _.
  exact (density_clopen_validates_density (proj1_sig (V 0)) x (proj2_sig (V 0))).
Qed.

Lemma density_point_closed x : closed density_axioms (density_point_theory x).
Proof.
  intros A Hprv.
  destruct (algebra_degree_soundness_finite density_schemes _ _ Hprv)
    as [premises [Hin Hsound]].
  pose (degree := alg_premise_meet density_ck_algebra density_atom premises).
  assert (Hx : proj1_sig degree x).
  { unfold degree. clear degree Hsound. induction premises as [|B rest IH]; cbn [alg_premise_meet].
    - exact I.
    - split.
      + apply Hin. left. reflexivity.
      + apply IH. intros C HC. apply Hin. right. exact HC. }
  exact (Hsound density_ck_algebra density_algebra_validates density_atom degree
    (alg_premise_meet_below density_ck_algebra density_atom premises) x Hx).
Qed.

Lemma density_point_prime x : prime (density_point_theory x).
Proof. intros A B H. exact H. Qed.
