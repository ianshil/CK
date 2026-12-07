From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Cd_Ndb_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Cd and Ndb

    The canonical frame combines the cluster condition for [Cd] with
    [suff_Ndb_frame]. The latter says that any world with a modal edge to the
    exploding world has only exploding modal successors. With backward
    confluence these conditions give the sufficient frame class. *)

Definition CKCdNdb_axioms : form -> Prop := 
  fun x => (exists A B, Cd A B = x) \/ Ndb = x.

Definition CKCdNdb_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ cluster_Cd_frame F /\ suff_Ndb_frame F.

Lemma CF_CKCdNdb : CdNdb_frame (CF CKCdNdb_axioms).
Proof.
  repeat split.
  - apply (CF_Cd CKCdNdb_axioms). intros A B. unfold CKCdNdb_axioms. eauto.
  - apply (CF_Ndb CKCdNdb_axioms). unfold CKCdNdb_axioms. eauto.
Qed.

Lemma CF_CKCdNdb_epth : CKCdNdb_epth_frames (CF CKCdNdb_axioms).
Proof.
  unfold CKCdNdb_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_cluster_Cd CKCdNdb_axioms). intros A B. unfold CKCdNdb_axioms. eauto.
  - apply (CF_suff_Ndb CKCdNdb_axioms). unfold CKCdNdb_axioms. eauto.
Qed.

Lemma CKCdNdb_epth_frames_correspond F : CKCdNdb_epth_frames F -> CdNdb_frame F.
Proof.
  intros [Hback [HCd HNdb]].
  repeat split.
  - apply suff_impl_Cd, cluster_Cd_is_suff, HCd.
  - apply suff_impl_Ndb, HNdb.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [CdNdb_frame] and [CKCdNdb_epth_frames] contain the canonical
    frame, so the general strong completeness theorem applies to each.
    Soundness on the correspondence class restricts to the sufficient
    class. Thus local consequence in either class coincides with
    derivability from the same context. *)

Theorem CKCdNdb_Strong_Completeness : forall Γ φ,
  loc_conseq CdNdb_frame Γ φ -> CKCdNdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCdNdb_axioms CdNdb_frame CF_CKCdNdb Γ φ H).
Qed.

Theorem CKCdNdb_Sound_Complete : forall Γ φ,
  CKCdNdbH_prv Γ φ <-> loc_conseq CdNdb_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKCdNdb_Soundness | apply CKCdNdb_Strong_Completeness].
Qed.

Theorem suff_CKCdNdb_Strong_Completeness : forall Γ φ,
  loc_conseq CKCdNdb_epth_frames Γ φ -> CKCdNdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCdNdb_axioms CKCdNdb_epth_frames CF_CKCdNdb_epth Γ φ H).
Qed.

Theorem suff_CKCdNdb_Sound_Complete : forall Γ φ,
  CKCdNdbH_prv Γ φ <-> loc_conseq CKCdNdb_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKCdNdb_Soundness Γ φ Hprv M (CKCdNdb_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKCdNdb_Strong_Completeness.
Qed.
