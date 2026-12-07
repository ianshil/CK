From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH.
From Kripke Require Import kripke_sem.
From Soundness Require Import general_soundness.
From Sahlqvist_prelims Require Import sahlqvist_syntax
  sahlqvist_frame_classes sahlqvist_compiler first_order.
From Complepth Require Import general_epth_completeness epth_canonicity.
From Sahlqvist_epth Require Import sahlqvist_canonicity.

(** * A canonical countermodel for each failed consequence

    For a fixed set of Sahlqvist schemes, the EP-theory canonical frame
    satisfies their first-order correspondents. Every failed consequence
    has a counterexample on that same frame. *)

Definition sahlqvist_canonical_frame Lambda : frame :=
  CF (epth_schema_axioms Lambda).

Lemma sahlqvist_canonical_first_order Lambda :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  first_order_axiom_frames Lambda (sahlqvist_canonical_frame Lambda).
Proof.
  intro H. apply (proj2 (sahlqvist_frame_classes Lambda H _)).
  apply canonical_sahlqvist_validates, H.
Qed.

Theorem sahlqvist_first_order_countermodel Lambda :
  (forall φ, Lambda φ -> sahlqvist φ) -> forall Gamma φ,
  ~ extCKH_prv (epth_schema_axioms Lambda) Gamma φ ->
  exists M : model,
    @fra M = sahlqvist_canonical_frame Lambda /\
    first_order_axiom_frames Lambda (@fra M) /\
    exists w, (forall ψ, Gamma ψ -> forces M w ψ) /\ ~ forces M w φ.
Proof.
  intros Hsahl Gamma φ Hnot.
  destruct (canonical_countermodel (epth_schema_axioms Lambda) Gamma φ Hnot)
    as [w [HGamma Hφ]].
  exists (CM (epth_schema_axioms Lambda)). split; [reflexivity |]. split.
  - apply sahlqvist_canonical_first_order, Hsahl.
  - exists w. split; assumption.
Qed.

(** * Strong completeness for the first-order frame class

    Canonical membership gives completeness for arbitrary premise sets.
    For soundness, correspondence ensures that every frame in the class
    validates each axiom scheme. *)

Theorem sahlqvist_strong_completeness Lambda :
  (forall φ, Lambda φ -> sahlqvist φ) -> forall Gamma φ,
  loc_conseq (first_order_axiom_frames Lambda) Gamma φ ->
  extCKH_prv (epth_schema_axioms Lambda) Gamma φ.
Proof.
  intro H. apply Strong_Completeness.
  apply sahlqvist_canonical_first_order, H.
Qed.

Theorem sahlqvist_soundness Lambda :
  (forall φ, Lambda φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms Lambda) Gamma φ ->
  loc_conseq (first_order_axiom_frames Lambda) Gamma φ.
Proof.
  intros H Gamma φ HD M HF w Hw.
  apply (canonicity_Soundness Lambda Gamma φ HD M); [|exact Hw].
  apply (proj1 (sahlqvist_frame_classes Lambda H _)), HF.
Qed.

Theorem sahlqvist_soundness_and_completeness Lambda :
  (forall φ, Lambda φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms Lambda) Gamma φ <->
  loc_conseq (first_order_axiom_frames Lambda) Gamma φ.
Proof.
  intros H Gamma φ. split.
  - apply sahlqvist_soundness, H.
  - apply sahlqvist_strong_completeness, H.
Qed.

(** * Adding Sahlqvist schemes to a jointly canonical base

    The combined frame class validates the base schemes and satisfies the
    first-order correspondents of the added schemes. Joint canonicity puts
    the canonical frame of the union in this class. *)

Definition sahlqvist_extension_frames Base Extra (F : frame) : Prop :=
  epth_axiom_frames Base F /\ first_order_axiom_frames Extra F.

Lemma sahlqvist_extension_frame_classes Base Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall F,
  sahlqvist_extension_frames Base Extra F <->
  epth_axiom_frames (Union _ Base Extra) F.
Proof.
  intros H F. split.
  - intros [HB HE] φ Hφ. inversion Hφ; subst.
    + apply HB, H0.
    + apply (proj1 (sahlqvist_frame_classes Extra H F) HE), H0.
  - intro Hvalid. split.
    + intros φ Hφ. apply Hvalid. left. exact Hφ.
    + apply (proj2 (sahlqvist_frame_classes Extra H F)).
      intros φ Hφ. apply Hvalid. right. exact Hφ.
Qed.

Theorem sahlqvist_extensions_strong_completeness Base Extra :
  canonical_family Base ->
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  loc_conseq (sahlqvist_extension_frames Base Extra) Gamma φ ->
  extCKH_prv (epth_schema_axioms (Union _ Base Extra)) Gamma φ.
Proof.
  intros HB HE Gamma φ Hconseq.
  apply (canonicity_family_Strong_Completeness (Union _ Base Extra)).
  - apply canonical_family_union; [exact HB |].
    apply sahlqvist_family_canonical, HE.
  - intros M HM w Hw. apply (Hconseq M); [|exact Hw].
    apply (proj2 (sahlqvist_extension_frame_classes Base Extra HE _)), HM.
Qed.

Theorem sahlqvist_extensions_soundness_and_completeness Base Extra :
  canonical_family Base ->
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ Base Extra)) Gamma φ <->
  loc_conseq (sahlqvist_extension_frames Base Extra) Gamma φ.
Proof.
  intros HB HE Gamma φ. split.
  - intros HD M HM w Hw.
    apply (canonicity_Soundness (Union _ Base Extra) Gamma φ HD M); [|exact Hw].
    apply (proj1 (sahlqvist_extension_frame_classes Base Extra HE _)), HM.
  - apply sahlqvist_extensions_strong_completeness; assumption.
Qed.

(** * Bases given by sufficient frame conditions

    A base can also be specified by an explicit frame condition. For
    completeness, the canonical frame of every extension containing the base
    must satisfy that condition. For soundness, the condition must imply
    validity of the base axioms. *)

Definition sahlqvist_condition_frames (BaseF : frame -> Prop)
    Extra (F : frame) : Prop := BaseF F /\ first_order_axiom_frames Extra F.

Lemma sahlqvist_extra_first_order Base Extra :
  (forall φ, Extra φ -> sahlqvist φ) ->
  first_order_axiom_frames Extra (CF (epth_schema_axioms (Union _ Base Extra))).
Proof.
  intro HE. apply (proj2 (sahlqvist_frame_classes Extra HE _)).
  intros φ Hφ. apply (sahlqvist_canonical φ (HE φ Hφ)).
  right. exact Hφ.
Qed.

Theorem sahlqvist_condition_strong_completeness Base Extra BaseF :
  (forall Lambda, Included _ Base Lambda ->
    BaseF (CF (epth_schema_axioms Lambda))) ->
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  loc_conseq (sahlqvist_condition_frames BaseF Extra) Gamma φ ->
  extCKH_prv (epth_schema_axioms (Union _ Base Extra)) Gamma φ.
Proof.
  intros HB HE. apply Strong_Completeness. split.
  - apply HB. intros φ Hφ. left. exact Hφ.
  - apply sahlqvist_extra_first_order, HE.
Qed.

Theorem sahlqvist_condition_soundness_and_completeness Base Extra BaseF :
  (forall F, BaseF F -> epth_axiom_frames Base F) ->
  (forall Lambda, Included _ Base Lambda ->
    BaseF (CF (epth_schema_axioms Lambda))) ->
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ Base Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames BaseF Extra) Gamma φ.
Proof.
  intros Hsound HB HE Gamma φ. split.
  - intros HD M [HF Hextra] w Hw.
    apply (canonicity_Soundness (Union _ Base Extra) Gamma φ HD M); [|exact Hw].
    intros ax Hax. inversion Hax; subst.
    + apply (Hsound _ HF), H.
    + apply (proj1 (sahlqvist_frame_classes Extra HE _) Hextra), H.
  - apply sahlqvist_condition_strong_completeness; assumption.
Qed.
