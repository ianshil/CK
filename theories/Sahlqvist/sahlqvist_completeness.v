From Stdlib Require Import Ensembles Classical_Prop.
From Syntax Require Import im_syntax.
From GHC Require Import CKH.
From Kripke Require Import kripke_sem.
From Soundness Require Import general_soundness.
From Algebra.General_frames Require Import general_frames pruning.
From Algebra.Representation Require Import algebra_segments segment_descriptive.
From Algebra.Algebraic_completeness Require Import canonical_general.
From Sahlqvist_prelims Require Import sahlqvist_syntax sahlqvist_frame_classes.
From Sahlqvist Require Import sahlqvist_persistence.

(** * The pruned canonical frame

    Fix a set of axiom schemes [Lambda] and prune its canonical segment
    general frame. If the schemes are Sahlqvist, persistence through
    pruning makes each of them valid on the resulting Kripke frame. *)

Definition canonical_pruned_frame (Lambda : form -> Prop) : frame :=
  prune_frame (canonical_segment_general Lambda).

Theorem canonical_pruned_validates (Lambda : form -> Prop) :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  modal_axiom_frames Lambda (canonical_pruned_frame Lambda).
Proof.
  intros Hsahl φ Hφ.
  apply (sahlqvist_pruning_persistence (canonical_segment_general Lambda)
    (canonical_segment_descriptive Lambda) φ).
  - exact (Hsahl φ Hφ).
  - apply canonical_segment_validates. exact Hφ.
Qed.

(** * Countermodels for underivable consequences

    Every failed consequence of the same extension has a countermodel on
    this one frame. We transfer the valuation and world witnessing failure
    through pruning, and use correspondence to show that the frame meets
    the first-order conditions for [Lambda]. *)

Theorem sahlqvist_first_order_countermodel (Lambda : form -> Prop) :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  forall Gamma φ,
  ~ extCKH_prv (schema_axioms Lambda) Gamma φ ->
  exists (M : model),
    @fra M = canonical_pruned_frame Lambda /\
    first_order_axiom_frames Lambda (@fra M) /\
    exists w, (forall ψ, Gamma ψ -> forces M w ψ) /\ ~ forces M w φ.
Proof.
  intros Hsahl Gamma φ Hnot.
  destruct (canonical_segment_countermodel Lambda Gamma φ Hnot)
    as [V [x [HGamma Hφ]]].
  destruct (prune_model_transfer (canonical_segment_general Lambda)
    (algebra_segment_descriptive (canonical_algebra Lambda)) V x)
    as [U [y Htruth]].
  exists (general_model U). split; [reflexivity |]. split.
  - apply (proj2 (sahlqvist_frame_classes Lambda Hsahl _)).
    apply canonical_pruned_validates. exact Hsahl.
  - exists y. split.
    + intros ψ Hψ. apply (proj2 (Htruth ψ)). apply HGamma. exact Hψ.
    + intro H. apply Hφ. apply (proj1 (Htruth φ)). exact H.
Qed.

(** * Soundness and strong completeness

    The countermodel gives strong completeness for arbitrary premise sets.
    For soundness, frame validity of the schemes extends to their
    substitution instances. Taking the empty premise set gives the final
    completeness corollary. *)

Theorem sahlqvist_strong_completeness (Lambda : form -> Prop) :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  forall Gamma φ,
  loc_conseq (first_order_axiom_frames Lambda) Gamma φ ->
  extCKH_prv (schema_axioms Lambda) Gamma φ.
Proof.
  intros Hsahl Gamma φ Hconsequence. apply NNPP. intro Hnot.
  destruct (sahlqvist_first_order_countermodel Lambda Hsahl Gamma φ Hnot)
    as [M [_ [HF [w [HGamma Hφ]]]]].
  apply Hφ. exact (Hconsequence M HF w HGamma).
Qed.

Theorem sahlqvist_soundness (Lambda : form -> Prop) :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  forall Gamma φ,
  extCKH_prv (schema_axioms Lambda) Gamma φ ->
  loc_conseq (first_order_axiom_frames Lambda) Gamma φ.
Proof.
  intro Hsahl.
  apply (Soundness (schema_axioms Lambda) (first_order_axiom_frames Lambda)).
  intros F HF φ [ax [sigma [Hax ->]]].
  apply frame_valid_substitution.
  apply (proj1 (sahlqvist_frame_classes Lambda Hsahl F) HF ax Hax).
Qed.

Theorem sahlqvist_soundness_and_completeness (Lambda : form -> Prop) :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  forall Gamma φ,
  extCKH_prv (schema_axioms Lambda) Gamma φ <->
  loc_conseq (first_order_axiom_frames Lambda) Gamma φ.
Proof.
  intros Hsahl Gamma φ. split.
  - apply sahlqvist_soundness. exact Hsahl.
  - apply sahlqvist_strong_completeness. exact Hsahl.
Qed.

Corollary sahlqvist_completeness (Lambda : form -> Prop) :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  forall φ,
  (forall F, first_order_axiom_frames Lambda F -> fvalid F φ) ->
  extCKH_prv (schema_axioms Lambda) (Empty_set form) φ.
Proof.
  intros Hsahl φ Hvalid.
  apply sahlqvist_strong_completeness; [exact Hsahl |].
  intros M HF w _. exact (Hvalid (@fra M) HF M eq_refl w).
Qed.
