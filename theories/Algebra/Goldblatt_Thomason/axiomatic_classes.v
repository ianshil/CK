(** * Closure properties of axiomatic frame classes

    A class defined by validity of formulas inherits each construction
    that preserves validity. We apply this observation to the theorems
    of a schema extension of CK to obtain the three closure conditions
    in [axiomatic_frame_class_closure].

    Definition 2.23 and Proposition 2.24 are from Section 2.3 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Syntax Require Import im_syntax.
From GHC Require Import CKH.
From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import frame_morphisms.
From Algebra.Frame_constructions Require Import generated_subframes frame_coproducts.
From Algebra.Algebraic_completeness Require Import canonical_general.

Definition validates_formulas (Phi : form -> Prop) (F : frame) : Prop :=
  forall φ, Phi φ -> fvalid F φ.

(** Definition 2.23, with axioms interpreted as schemas exactly as in
    the completeness development.  The class validates every theorem
    of CK extended by all substitution instances of [Lambda]. *)

Definition logic_frame_class (Lambda : form -> Prop) : frame -> Prop :=
  validates_formulas
    (fun φ => extCKH_prv (schema_axioms Lambda) (fun _ => False) φ).

Definition axiomatic_frame_class (C : frame -> Prop) : Prop :=
  exists Lambda, forall F, C F <-> logic_frame_class Lambda F.

(** ** Closure under frame constructions

    For a coproduct, validity in every component gives validity in the
    coproduct. For a generated subframe one restricts to the included
    worlds. For a surjective bounded morphism, truth transfers to the
    image. Each argument can be applied separately to every formula
    defining the class. *)

Definition closed_under_coproducts (C : frame -> Prop) : Prop :=
  forall (I : Type) (F : I -> frame),
    (forall i, C (F i)) -> C (coproduct_frame F).

Definition closed_under_generated_subframes (C : frame -> Prop) : Prop :=
  forall (F : frame) (U : @nodes F -> Prop) (HU : generated_subset F U),
    C F -> C (generated_subframe F U HU).

Definition closed_under_bounded_morphic_images (C : frame -> Prop) : Prop :=
  forall (F G : frame) (f : bounded_morphism F G),
    bm_surjective f -> C F -> C G.

Theorem formula_class_coproducts (Phi : form -> Prop) :
  closed_under_coproducts (validates_formulas Phi).
Proof.
  intros I F HF φ Hφ. apply (proj2 (coproduct_validity F φ)).
  intro i. apply (HF i φ Hφ).
Qed.

Theorem formula_class_generated_subframes (Phi : form -> Prop) :
  closed_under_generated_subframes (validates_formulas Phi).
Proof.
  intros F U HU HF φ Hφ. apply generated_subframe_validity.
  exact (HF φ Hφ).
Qed.

Theorem formula_class_bounded_morphic_images (Phi : form -> Prop) :
  closed_under_bounded_morphic_images (validates_formulas Phi).
Proof.
  intros F G f Hsurj HF φ Hφ.
  apply (bm_surjective_preserves_validity f Hsurj φ).
  exact (HF φ Hφ).
Qed.

(** ** Applying the closure properties to a logic

    For Proposition 2.24 the defining family consists of all theorems of
    CK extended by the given schemas. The preservation argument applies
    to arbitrary schemas, independently of relational completeness. *)

Theorem axiomatic_frame_class_closure (C : frame -> Prop) :
  axiomatic_frame_class C ->
  closed_under_coproducts C /\
  closed_under_generated_subframes C /\
  closed_under_bounded_morphic_images C.
Proof.
  intros [Lambda HC]. split.
  - intros I F HF. apply (proj2 (HC _)).
    apply formula_class_coproducts. intro i. apply (proj1 (HC _)), HF.
  - split.
    + intros F U HU HF. apply (proj2 (HC _)).
      apply formula_class_generated_subframes. apply (proj1 (HC _)), HF.
    + intros F G f Hsurj HF. apply (proj2 (HC _)).
      apply (formula_class_bounded_morphic_images _ F G f Hsurj).
      apply (proj1 (HC _)), HF.
Qed.

Print Assumptions axiomatic_frame_class_closure.
