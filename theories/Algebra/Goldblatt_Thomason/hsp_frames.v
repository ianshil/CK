(** * Axiomatic frame classes through their complex algebras

    Birkhoff's theorem expresses satisfaction of equations by an HSP
    representation. Here the algebras are complex algebras of frames,
    so those equations can be read as modal formulas. The main result,
    [axiomatic_frame_class_hsp], characterises axiomatic classes in
    terms of these algebraic representations. This is Lemma 5.5 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Syntax Require Import im_syntax.
From GHC Require Import CKH.
From Kripke Require Import kripke_sem.
From Soundness Require Import general_soundness.
From Algebra.CK_algebras Require Import ck_algebra.
From Algebra.General_frames Require Import general_frames.
From Algebra.Birkhoff Require Import equational_classes birkhoff.
From Algebra.Algebraic_completeness Require Import canonical_general.
From Algebra.Goldblatt_Thomason Require Import axiomatic_classes.

Definition complex_algebra_class (K : frame -> Prop) (A : ck_algebra) : Prop :=
  exists F, K F /\ A = complex_algebra F.

Definition frame_theory (K : frame -> Prop) (φ : form) : Prop :=
  forall F, K F -> fvalid F φ.

(** ** From axiom schemas to formula validity

    Definition 2.23 takes all frames validating every theorem of a given
    schema extension. Frame validity is closed under substitution, and soundness
    passes validity of the schemas to all derived theorems. Conversely,
    each axiom is itself a theorem of the extension. *)

Theorem frame_formula_class_iff_logic_class (Lambda : form -> Prop) (F : frame) :
  validates_formulas Lambda F <-> logic_frame_class Lambda F.
Proof.
  split.
  - intros HF φ Hprv M HM w. subst F.
    assert (Hax : forall G, validates_formulas Lambda G ->
      forall ax, schema_axioms Lambda ax -> fvalid G ax).
    { intros G HG ax [ψ [sigma [Hψ ->]]].
      apply frame_valid_substitution, HG, Hψ. }
    apply (Soundness (schema_axioms Lambda) (validates_formulas Lambda)
      Hax _ _ Hprv M HF w).
    intros ψ Hfalse. contradiction.
  - intros HF φ Hφ. apply HF. apply Ax. right.
    apply schema_axioms_contains. exact Hφ.
Qed.

(** ** Applying Birkhoff to the common theory of a frame class

    If the complex algebra of [F] has an HSP representation over the
    complex algebras of [K], preservation gives every formula common to
    [K]. Conversely, translate each common equation into a formula and
    use Birkhoff to obtain the product, embedding and surjection. Both
    arguments pass between a frame and its complex algebra by validity. *)

Theorem complex_algebra_hsp_theory (K : frame -> Prop) (F : frame) :
  hsp_representation (complex_algebra_class K) (complex_algebra F) <->
  validates_formulas (frame_theory K) F.
Proof.
  split.
  - intros Hrep φ Hφ. apply (proj1 (complex_algebra_validity F φ)).
    eapply (hsp_formula_validity (complex_algebra_class K)).
    + intros A [G [HG ->]]. apply (proj2 (complex_algebra_validity G φ)).
      apply Hφ, HG.
    + apply hsp_representation_in_closure. exact Hrep.
  - intro HF. apply birkhoff_representation.
    intros φ ψ Heq.
    apply (proj2 (equation_valid_iff_formula (complex_algebra F) φ ψ)).
    apply (proj2 (complex_algebra_validity F (equation_formula φ ψ))).
    apply HF. intros G HG.
    apply (proj1 (complex_algebra_validity G (equation_formula φ ψ))).
    apply (proj1 (equation_valid_iff_formula (complex_algebra G) φ ψ)).
    intro V. apply Heq. exists G. split; [exact HG |reflexivity].
Qed.

(** For an axiomatic class [K], a frame belongs to [K] exactly when it
    validates the common theory of [K]. Combining this observation with
    the preceding equivalence gives Lemma 5.5. In the reverse direction
    the common theory itself supplies the defining schemas. *)

Theorem axiomatic_frame_class_hsp (K : frame -> Prop) :
  axiomatic_frame_class K <->
  forall F, K F <->
    hsp_representation (complex_algebra_class K) (complex_algebra F).
Proof.
  split.
  - intros [Lambda HK] F. rewrite complex_algebra_hsp_theory. split.
    + intros HF φ Hφ. apply Hφ, HF.
    + intro HF. apply (proj2 (HK F)). intros φ Hφ.
      apply HF. intros G HG. apply (proj1 (HK G) HG φ Hφ).
  - intro HK. exists (frame_theory K). intro F.
    rewrite <- frame_formula_class_iff_logic_class.
    rewrite <- complex_algebra_hsp_theory. apply HK.
Qed.

Print Assumptions frame_formula_class_iff_logic_class.
Print Assumptions complex_algebra_hsp_theory.
Print Assumptions axiomatic_frame_class_hsp.
