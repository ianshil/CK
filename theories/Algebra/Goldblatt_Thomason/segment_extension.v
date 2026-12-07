(** * Segment extensions of CK-frames

    Starting from a frame [F], take its complex algebra and then the
    segment frame of that algebra. Each counterexample on [F] lifts to a
    counterexample on this extension. Consequently validity on the
    extension implies validity on [F], the reflection property used in
    the Goldblatt–Thomason argument. The evaluation map and the three
    assertions of Lemma 5.3 are from Section 5 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra prime_filters.
From Algebra.General_frames Require Import general_frames.
From Algebra.Representation Require Import algebra_segments general_representation.

(** ** The extension and its lifted valuations

    The construction starts with the full general frame on an arbitrary
    CK-frame. A valuation gives elements of its complex algebra, which
    become admissible sets of segments under [theta_admissible]. *)

Definition segment_extension (F : frame) : frame :=
  segment_frame (complex_algebra F).

(** The evaluation map η̄ of Lemma 5.3(2) sends [x] to a segment whose
    head is the filter of admissible sets containing [x]. Its tail consists
    of the evaluation filters of the modal successors of [x]. The truth
    lemma below concerns the valuation lifted from the original model. *)

Definition segment_extension_point (F : frame) (x : @nodes F) :
    @nodes (segment_extension F) :=
  evaluation_segment (full_general_frame F) x.

Definition segment_extension_model (M : model) : model :=
  general_model (fun p =>
    @theta_admissible (complex_algebra (@fra M)) (model_general_valuation M p)).

(** ** Truth sets in the original model

    Persistence makes the truth set of [φ] upward closed, and explosion
    puts the exploding world in it. It is thus an element of the complex
    algebra, where it agrees with the algebraic evaluation of [φ]. *)

Definition model_truth_set (M : model) (φ : form) :
    alg_carrier (complex_algebra (@fra M)).
Proof.
  refine (exist _ (fun x => forces M x φ) _). split.
  - intros x y Hxy Hx. exact (Persistence φ M x Hx y Hxy).
  - apply Expl.
Defined.

Lemma model_truth_set_eval (M : model) (φ : form) :
  model_truth_set M φ =
  alg_eval (complex_algebra (@fra M)) (model_general_valuation M) φ.
Proof.
  apply admissible_set_ext. intro x.
  change (forces M x φ <->
    aset_holds (alg_eval (complex_algebra (@fra M))
      (model_general_valuation M) φ) x).
  rewrite general_algebra_truth.
  revert x. induction φ; intro x; cbn [forces]; try reflexivity.
  - rewrite IHφ1, IHφ2. reflexivity.
  - rewrite IHφ1, IHφ2. reflexivity.
  - setoid_rewrite IHφ1. setoid_rewrite IHφ2. reflexivity.
  - setoid_rewrite IHφ. reflexivity.
  - setoid_rewrite IHφ. reflexivity.
Qed.

(** ** Truth in the extension and reflection of validity

    Lemma 5.3(1) describes truth at every segment as membership of the
    original truth set in its head filter. At the segment associated to
    a world [x], its head tests membership at [x] itself. This recovers
    truth in the original model and transfers any failure of validity. *)

Theorem segment_extension_truth (M : model) (φ : form)
    (s : @nodes (segment_extension (@fra M))) :
  forces (segment_extension_model M) s φ <->
  pf_holds (seg_head s) (model_truth_set M φ).
Proof.
  unfold segment_extension_model. rewrite theta_truth, model_truth_set_eval.
  reflexivity.
Qed.

(** Lemma 5.3(2): the evaluation map preserves and reflects truth for
    the lifted valuation. *)

Theorem segment_extension_point_truth (M : model) (x : @nodes (@fra M))
    (φ : form) :
  forces M x φ <->
  forces (segment_extension_model M) (segment_extension_point (@fra M) x) φ.
Proof.
  rewrite segment_extension_truth. reflexivity.
Qed.

(** Lemma 5.3(3): validity on the segment extension, under all valuations,
    implies validity on the original frame. *)

Theorem segment_extension_reflects_validity (F : frame) (φ : form) :
  fvalid (segment_extension F) φ -> fvalid F φ.
Proof.
  intros Hvalid M Hframe x. subst F.
  apply (proj2 (segment_extension_point_truth M x φ)).
  exact (Hvalid (segment_extension_model M) eq_refl
    (segment_extension_point (@fra M) x)).
Qed.

Print Assumptions segment_extension_truth.
Print Assumptions segment_extension_point_truth.
Print Assumptions segment_extension_reflects_validity.
