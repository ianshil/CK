From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Ndb_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Ndb

    The canonical frame satisfies [Ndb_frame]. It also satisfies the stronger
    condition that whenever a world can reach the exploding world by a modal
    edge, all its modal successors are exploding. This condition and backward
    confluence define [CKNdb_epth_frames]. *)

Definition CKNdb_axioms : form -> Prop := fun x => Ndb = x.

Definition CKNdb_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ suff_Ndb_frame F.

Lemma CF_CKNdb : Ndb_frame (CF CKNdb_axioms).
Proof.
  apply (CF_Ndb CKNdb_axioms). unfold CKNdb_axioms. eauto.
Qed.

Lemma CF_CKNdb_epth : CKNdb_epth_frames (CF CKNdb_axioms).
Proof.
  unfold CKNdb_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_suff_Ndb CKNdb_axioms). unfold CKNdb_axioms. eauto.
Qed.

Lemma CKNdb_epth_frames_correspond F : CKNdb_epth_frames F -> Ndb_frame F.
Proof.
  intros [Hback HNdb].
  apply suff_impl_Ndb, HNdb.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [Ndb_frame] and [CKNdb_epth_frames] contain the canonical frame,
    so the general strong completeness theorem applies to each. Soundness
    on the correspondence class restricts to the sufficient class. Thus
    local consequence in either class coincides with derivability from the
    same context. *)

Theorem CKNdb_Strong_Completeness : forall Γ φ,
  loc_conseq Ndb_frame Γ φ -> CKNdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKNdb_axioms Ndb_frame CF_CKNdb Γ φ H).
Qed.

Theorem CKNdb_Sound_Complete : forall Γ φ,
  CKNdbH_prv Γ φ <-> loc_conseq Ndb_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKNdb_Soundness | apply CKNdb_Strong_Completeness].
Qed.

Theorem suff_CKNdb_Strong_Completeness : forall Γ φ,
  loc_conseq CKNdb_epth_frames Γ φ -> CKNdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKNdb_axioms CKNdb_epth_frames CF_CKNdb_epth Γ φ H).
Qed.

Theorem suff_CKNdb_Sound_Complete : forall Γ φ,
  CKNdbH_prv Γ φ <-> loc_conseq CKNdb_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKNdb_Soundness Γ φ Hprv M (CKNdb_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKNdb_Strong_Completeness.
Qed.
