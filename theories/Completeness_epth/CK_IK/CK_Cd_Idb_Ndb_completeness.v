From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Cd_Idb_Ndb_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Cd, Idb and Ndb

    In the canonical frame, [Cd] gives the cluster condition and [Idb]
    gives the stability condition. By [Ndb], any world with a modal edge to
    the exploding world has only exploding modal successors. With backward
    confluence these properties imply [CdIdbNdb_frame]. *)

Definition CKCdIdbNdb_axioms : form -> Prop := 
  fun x => (exists A B, Cd A B = x \/ Idb A B = x) \/ Ndb = x.

Definition CKCdIdbNdb_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ cluster_Cd_frame F /\ stable_Idb_frame F /\ suff_Ndb_frame F.

Lemma CF_CKCdIdbNdb : CdIdbNdb_frame (CF CKCdIdbNdb_axioms).
Proof.
  repeat split.
  - apply (CF_Cd CKCdIdbNdb_axioms). intros A B. unfold CKCdIdbNdb_axioms. eauto.
  - apply (CF_Idb CKCdIdbNdb_axioms). intros A B. unfold CKCdIdbNdb_axioms. eauto.
  - apply (CF_Ndb CKCdIdbNdb_axioms). unfold CKCdIdbNdb_axioms. eauto.
Qed.

Lemma CF_CKCdIdbNdb_epth : CKCdIdbNdb_epth_frames (CF CKCdIdbNdb_axioms).
Proof.
  unfold CKCdIdbNdb_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_cluster_Cd CKCdIdbNdb_axioms). intros A B. unfold CKCdIdbNdb_axioms. eauto.
  - apply (CF_stable_Idb CKCdIdbNdb_axioms). intros A B. unfold CKCdIdbNdb_axioms. eauto.
  - apply (CF_suff_Ndb CKCdIdbNdb_axioms). unfold CKCdIdbNdb_axioms. eauto.
Qed.

Lemma CKCdIdbNdb_epth_frames_correspond F : CKCdIdbNdb_epth_frames F -> CdIdbNdb_frame F.
Proof.
  intros [Hback [HCd [HIdb HNdb]]].
  repeat split.
  - apply suff_impl_Cd, cluster_Cd_is_suff, HCd.
  - apply suff_impl_Idb. apply stable_Idb_is_suff; assumption.
  - apply suff_impl_Ndb, HNdb.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [CdIdbNdb_frame] and [CKCdIdbNdb_epth_frames] contain the
    canonical frame, so the general strong completeness theorem applies to
    each. Soundness on the correspondence class restricts to the sufficient
    class. Thus local consequence in either class coincides with
    derivability from the same context. *)

Theorem CKCdIdbNdb_Strong_Completeness : forall Γ φ,
  loc_conseq CdIdbNdb_frame Γ φ -> CKCdIdbNdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCdIdbNdb_axioms CdIdbNdb_frame CF_CKCdIdbNdb Γ φ H).
Qed.

Theorem CKCdIdbNdb_Sound_Complete : forall Γ φ,
  CKCdIdbNdbH_prv Γ φ <-> loc_conseq CdIdbNdb_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKCdIdbNdb_Soundness | apply CKCdIdbNdb_Strong_Completeness].
Qed.

Theorem suff_CKCdIdbNdb_Strong_Completeness : forall Γ φ,
  loc_conseq CKCdIdbNdb_epth_frames Γ φ -> CKCdIdbNdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCdIdbNdb_axioms CKCdIdbNdb_epth_frames CF_CKCdIdbNdb_epth Γ φ H).
Qed.

Theorem suff_CKCdIdbNdb_Sound_Complete : forall Γ φ,
  CKCdIdbNdbH_prv Γ φ <-> loc_conseq CKCdIdbNdb_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKCdIdbNdb_Soundness Γ φ Hprv M (CKCdIdbNdb_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKCdIdbNdb_Strong_Completeness.
Qed.
