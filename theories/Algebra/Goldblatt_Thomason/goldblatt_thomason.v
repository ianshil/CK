(** * The Goldblatt–Thomason conditions for CK-frames

    [goldblatt_thomason_forward] gives four necessary conditions on an
    axiomatic frame class. The second part proves the homomorphic-image
    step towards the converse. The subalgebra step needed to complete
    that direction remains open in this development. The paper's
    characterisation is Theorem 5.6 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra.
From Algebra.General_frames Require Import general_frames frame_morphisms.
From Algebra.Frame_constructions Require Import generated_subframes.
From Algebra.Birkhoff Require Import equational_classes.
From Algebra.Representation Require Import algebra_segments segment_surjections.
From Algebra.Goldblatt_Thomason Require Import axiomatic_classes segment_extension.

(** ** Necessary conditions for axiomatizability

    Reflection passes membership from the segment extension back to the
    original frame. The validity reflection theorem gives this property
    first for classes defined by formulas and then for axiomatic classes. *)

Definition reflects_segment_extensions (C : frame -> Prop) : Prop :=
  forall F, C (segment_extension F) -> C F.

Theorem formula_class_reflects_segment_extensions (Phi : form -> Prop) :
  reflects_segment_extensions (validates_formulas Phi).
Proof.
  intros F HF φ Hφ. apply segment_extension_reflects_validity.
  exact (HF φ Hφ).
Qed.

Theorem axiomatic_frame_class_reflects_segment_extensions
    (C : frame -> Prop) :
  axiomatic_frame_class C -> reflects_segment_extensions C.
Proof.
  intros [Lambda HC] F HF. apply (proj2 (HC F)).
  apply formula_class_reflects_segment_extensions.
  apply (proj1 (HC (segment_extension F))). exact HF.
Qed.

(** For the forward direction of Theorem 5.6, combine reflection with
    closure under coproducts, generated subframes and bounded morphic
    images. Axiomatizability alone supplies all four properties. *)

Theorem goldblatt_thomason_forward (C : frame -> Prop) :
  axiomatic_frame_class C ->
  reflects_segment_extensions C /\
  closed_under_coproducts C /\
  closed_under_generated_subframes C /\
  closed_under_bounded_morphic_images C.
Proof.
  intro HC. split.
  - apply axiomatic_frame_class_reflects_segment_extensions. exact HC.
  - apply axiomatic_frame_class_closure. exact HC.
Qed.

(** ** The homomorphic-image step of the converse

    Given a surjection from [A] onto [B], take the generated subframe
    of the segment frame of [A] corresponding to [B]. A surjective
    bounded morphism from this subframe onto the segment frame of [B]
    then transfers membership in the class. *)

Theorem segment_homomorphic_image_class (C : frame -> Prop)
    (Hgen : closed_under_generated_subframes C)
    (Himage : closed_under_bounded_morphic_images C)
    {A B : ck_algebra} (h : alg_hom A B) (Hsur : alg_hom_surjective h) :
  C (segment_frame A) -> C (segment_frame B).
Proof.
  intro HA.
  apply (Himage _ _ (surjective_segment_from_range h Hsur)
    (surjective_segment_from_range_surjective h Hsur)).
  apply Hgen. exact HA.
Qed.

(** Applied to the surjective map S -> F+ supplied by Birkhoff, this
    completes the final H step once membership of the S-segment frame
    has been established.  The preceding S step is still unresolved. *)

Theorem goldblatt_thomason_homomorphic_image_step (C : frame -> Prop)
    (Hgen : closed_under_generated_subframes C)
    (Himage : closed_under_bounded_morphic_images C)
    (Hreflect : reflects_segment_extensions C)
    (A : ck_algebra) (F : frame) (h : alg_hom A (complex_algebra F))
    (Hsur : alg_hom_surjective h) :
  C (segment_frame A) -> C F.
Proof.
  intro HA. apply Hreflect.
  exact (segment_homomorphic_image_class C Hgen Himage h Hsur HA).
Qed.

Print Assumptions formula_class_reflects_segment_extensions.
Print Assumptions axiomatic_frame_class_reflects_segment_extensions.
Print Assumptions goldblatt_thomason_forward.
Print Assumptions segment_homomorphic_image_class.
Print Assumptions goldblatt_thomason_homomorphic_image_step.
