(** * Equational classes and preservation under HSP

    This file proves the preservation direction of Birkhoff's theorem
    for CK-algebras. Equations pass to homomorphic images, subalgebras
    and products. Since equations and CK formulas can express each
    other's validity, the same closure properties hold for classes
    defined by formulas. *)

From Stdlib Require Import Arith.PeanoNat Lia Logic.FunctionalExtensionality.
From Syntax Require Import im_syntax.
From Algebra.CK_algebras Require Import ck_algebra algebra_products.

(** ** Expressing equations as formulas

    Formulas serve as algebraic terms, with variables indexed by [nat]
    and top defined by [⊥ → ⊥]. An equation requires equal values under
    every valuation. The conjunction of the two implications expresses
    the two inequalities between those values. Conversely, validity of
    [φ] is the equation asserting that [φ] always takes the top value. *)

Definition alg_equation_valid (A : ck_algebra) (φ ψ : form) : Prop :=
  forall V, alg_eval A V φ = alg_eval A V ψ.

Definition equation_formula (φ ψ : form) : form :=
  (φ → ψ) ∧ (ψ → φ).

Definition equational_class (E : form -> form -> Prop) (A : ck_algebra) : Prop :=
  forall φ ψ, E φ ψ -> alg_equation_valid A φ ψ.

Definition formula_axiomatic_class (Lambda : form -> Prop) (A : ck_algebra) : Prop :=
  forall φ, Lambda φ -> alg_valid A φ.

Lemma alg_imp_top_iff {A : ck_algebra} (a b : alg_carrier A) :
  alg_imp a b = alg_top <-> alg_le a b.
Proof.
  split.
  - intro H. pose proof (alg_imp_elim a b) as Hab.
    rewrite H, alg_meet_comm, alg_meet_top in Hab. exact Hab.
  - intro H. apply alg_le_antisym; [apply alg_le_top |].
    apply (proj1 (alg_imp_adjoint _ _ _)).
    rewrite alg_meet_comm, alg_meet_top. exact H.
Qed.

Lemma alg_meet_top_iff {A : ck_algebra} (a b : alg_carrier A) :
  alg_meet a b = alg_top <-> a = alg_top /\ b = alg_top.
Proof.
  split.
  - intro H. split; apply alg_le_antisym; try apply alg_le_top.
    + rewrite <- H. apply alg_meet_le_l.
    + rewrite <- H. apply alg_meet_le_r.
  - intros [-> ->]. apply alg_meet_top.
Qed.

Lemma alg_eval_top (A : ck_algebra) (V : nat -> alg_carrier A) :
  alg_eval A V ⊤ = alg_top.
Proof. apply alg_imp_top_iff, alg_le_refl. Qed.

Theorem equation_valid_iff_formula (A : ck_algebra) (φ ψ : form) :
  alg_equation_valid A φ ψ <-> alg_valid A (equation_formula φ ψ).
Proof.
  unfold alg_equation_valid, alg_valid, equation_formula. split.
  - intros H V. cbn. apply alg_meet_top_iff. split;
      apply alg_imp_top_iff; rewrite (H V); apply alg_le_refl.
  - intros H V. specialize (H V). cbn in H.
    apply alg_meet_top_iff in H. destruct H as [Hforward Hbackward].
    apply alg_imp_top_iff in Hforward. apply alg_imp_top_iff in Hbackward.
    apply alg_le_antisym; assumption.
Qed.

Theorem formula_valid_iff_equation (A : ck_algebra) (φ : form) :
  alg_valid A φ <-> alg_equation_valid A φ ⊤.
Proof.
  unfold alg_valid, alg_equation_valid. split; intros H V.
  - rewrite alg_eval_top. apply H.
  - rewrite <- alg_eval_top with (V := V). apply H.
Qed.

Definition formula_equations (Lambda : form -> Prop) (φ ψ : form) : Prop :=
  Lambda φ /\ ψ = ⊤.

Definition equation_axioms (E : form -> form -> Prop) (χ : form) : Prop :=
  exists φ ψ, E φ ψ /\ χ = equation_formula φ ψ.

Theorem formula_class_equational (Lambda : form -> Prop) (A : ck_algebra) :
  formula_axiomatic_class Lambda A <-> equational_class (formula_equations Lambda) A.
Proof.
  split.
  - intros H φ ψ [Hφ ->]. apply formula_valid_iff_equation, H, Hφ.
  - intros H φ Hφ. apply formula_valid_iff_equation, H. split; auto.
Qed.

Theorem equation_class_axiomatic (E : form -> form -> Prop) (A : ck_algebra) :
  equational_class E A <-> formula_axiomatic_class (equation_axioms E) A.
Proof.
  split.
  - intros H χ [φ [ψ [Heq ->]]]. apply equation_valid_iff_formula, H, Heq.
  - intros H φ ψ Heq. apply equation_valid_iff_formula, H.
    exists φ, ψ. split; auto.
Qed.

(** ** Preservation under the three algebra constructions

    An embedding reflects equality of term values. A surjection lets us
    lift a target valuation on the finitely many variables of the equation.
    In a product, equality can be checked in each coordinate. *)

Definition alg_hom_injective {A B} (h : alg_hom A B) : Prop :=
  forall x y, hom_map h x = hom_map h y -> x = y.

Definition alg_hom_surjective {A B} (h : alg_hom A B) : Prop :=
  forall y, exists x, hom_map h x = y.

Theorem subalgebra_equation_validity {A B} (h : alg_hom A B)
    (Hinj : alg_hom_injective h) (φ ψ : form) :
  alg_equation_valid B φ ψ -> alg_equation_valid A φ ψ.
Proof.
  intros H V. apply Hinj. rewrite !alg_hom_eval. apply H.
Qed.

Theorem homomorphic_image_equation_validity {A B} (h : alg_hom A B)
    (Hsurj : alg_hom_surjective h) (φ ψ : form) :
  alg_equation_valid A φ ψ -> alg_equation_valid B φ ψ.
Proof.
  intros H V.
  destruct (hom_finite_valuation_lift h Hsurj V
    (Nat.max (term_variable_bound φ) (term_variable_bound ψ))) as [U HU].
  pose proof (f_equal (hom_map h) (H U)) as Heq.
  rewrite !alg_hom_eval in Heq.
  rewrite (alg_eval_bounded_extensional B (fun p => hom_map h (U p)) V φ)
    in Heq by (intros p Hp; apply HU; lia).
  rewrite (alg_eval_bounded_extensional B (fun p => hom_map h (U p)) V ψ)
    in Heq by (intros p Hp; apply HU; lia).
  exact Heq.
Qed.

Theorem product_equation_validity {I : Type} (A : I -> ck_algebra)
    (φ ψ : form) :
  (forall i, alg_equation_valid (A i) φ ψ) ->
  alg_equation_valid (product_algebra A) φ ψ.
Proof.
  intros H V. apply functional_extensionality_dep. intro i.
  rewrite !product_eval. apply H.
Qed.

Theorem subalgebra_validity {A B} (h : alg_hom A B)
    (Hinj : alg_hom_injective h) (φ : form) :
  alg_valid B φ -> alg_valid A φ.
Proof.
  rewrite !formula_valid_iff_equation.
  apply (subalgebra_equation_validity h Hinj).
Qed.

Theorem homomorphic_image_validity {A B} (h : alg_hom A B)
    (Hsurj : alg_hom_surjective h) (φ : form) :
  alg_valid A φ -> alg_valid B φ.
Proof.
  rewrite !formula_valid_iff_equation.
  apply (homomorphic_image_equation_validity h Hsurj).
Qed.

(** ** HSP closure and a single HSP representation

    [hsp_closure K] is the least class containing [K] and closed under
    homomorphic images, embedded subalgebras and arbitrary products,
    including the empty product. Induction on its construction extends
    the three preservation results to every algebra in the closure. *)

Inductive hsp_closure (K : ck_algebra -> Prop) : ck_algebra -> Prop :=
| hsp_base : forall A, K A -> hsp_closure K A
| hsp_image : forall A B (h : alg_hom A B),
    alg_hom_surjective h -> hsp_closure K A -> hsp_closure K B
| hsp_subalgebra : forall A B (h : alg_hom A B),
    alg_hom_injective h -> hsp_closure K B -> hsp_closure K A
| hsp_product : forall (I : Type) (A : I -> ck_algebra),
    (forall i, hsp_closure K (A i)) -> hsp_closure K (product_algebra A).

(** A single H(S(P(K))) representation supplies a product of members of
    [K], a subalgebra embedded in that product, and a surjection from the
    subalgebra onto [A]. Such a representation immediately gives closure
    membership. The family of factors may have repetitions or be empty. *)

Definition hsp_representation (K : ck_algebra -> Prop) (A : ck_algebra) : Prop :=
  exists (I : Type) (B : I -> ck_algebra) (S : ck_algebra),
    (forall i, K (B i)) /\
    exists (e : alg_hom S (product_algebra B)) (q : alg_hom S A),
      alg_hom_injective e /\ alg_hom_surjective q.

Lemma hsp_representation_in_closure (K : ck_algebra -> Prop) (A : ck_algebra) :
  hsp_representation K A -> hsp_closure K A.
Proof.
  intros [I [B [S [HB [e [q [He Hq]]]]]]].
  eapply hsp_image; [exact Hq |]. eapply hsp_subalgebra; [exact He |].
  apply hsp_product. intro i. apply hsp_base, HB.
Qed.

Theorem hsp_equation_validity (K : ck_algebra -> Prop) (φ ψ : form) :
  (forall A, K A -> alg_equation_valid A φ ψ) ->
  forall A, hsp_closure K A -> alg_equation_valid A φ ψ.
Proof.
  intros H A HA. induction HA.
  - apply H, H0.
  - eapply homomorphic_image_equation_validity; eassumption.
  - eapply subalgebra_equation_validity; eassumption.
  - apply product_equation_validity. exact H1.
Qed.

Theorem hsp_formula_validity (K : ck_algebra -> Prop) (φ : form) :
  (forall A, K A -> alg_valid A φ) ->
  forall A, hsp_closure K A -> alg_valid A φ.
Proof.
  intro H. setoid_rewrite formula_valid_iff_equation.
  apply hsp_equation_validity. intros A HA. apply formula_valid_iff_equation, H, HA.
Qed.

Theorem equational_class_hsp_closed (E : form -> form -> Prop) (A : ck_algebra) :
  hsp_closure (equational_class E) A -> equational_class E A.
Proof.
  intros HA φ ψ Heq. eapply hsp_equation_validity; [|exact HA].
  intros B HB. apply HB, Heq.
Qed.

Theorem formula_class_hsp_closed (Lambda : form -> Prop) (A : ck_algebra) :
  hsp_closure (formula_axiomatic_class Lambda) A -> formula_axiomatic_class Lambda A.
Proof.
  intros HA φ Hφ. eapply hsp_formula_validity; [|exact HA].
  intros B HB. apply HB, Hφ.
Qed.

Print Assumptions equation_valid_iff_formula.
Print Assumptions formula_class_equational.
Print Assumptions equation_class_axiomatic.
Print Assumptions homomorphic_image_equation_validity.
Print Assumptions hsp_equation_validity.
Print Assumptions formula_class_hsp_closed.
