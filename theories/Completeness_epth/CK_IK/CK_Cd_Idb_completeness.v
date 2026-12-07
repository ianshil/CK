From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Cd_Idb_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Cd and Idb

    The canonical frame combines the cluster condition for [Cd] with the
    stability condition for [Idb]. These conditions and backward confluence
    suffice for the joint correspondence condition [CdIdb_frame]. *)

Definition CKCdIdb_axioms : form -> Prop := fun x => exists A B, Cd A B = x \/ Idb A B = x.

Definition CKCdIdb_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ cluster_Cd_frame F /\ stable_Idb_frame F.

Lemma CF_CKCdIdb : CdIdb_frame (CF CKCdIdb_axioms).
Proof.
  repeat split.
  - apply (CF_Cd CKCdIdb_axioms). intros A B. unfold CKCdIdb_axioms. eauto.
  - apply (CF_Idb CKCdIdb_axioms). intros A B. unfold CKCdIdb_axioms. eauto.
Qed.

Lemma CF_CKCdIdb_epth : CKCdIdb_epth_frames (CF CKCdIdb_axioms).
Proof.
  unfold CKCdIdb_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_cluster_Cd CKCdIdb_axioms). intros A B. unfold CKCdIdb_axioms. eauto.
  - apply (CF_stable_Idb CKCdIdb_axioms). intros A B. unfold CKCdIdb_axioms. eauto.
Qed.

Lemma CKCdIdb_epth_frames_correspond F : CKCdIdb_epth_frames F -> CdIdb_frame F.
Proof.
  intros [Hback [HCd HIdb]].
  repeat split.
  - apply suff_impl_Cd, cluster_Cd_is_suff, HCd.
  - apply suff_impl_Idb. apply stable_Idb_is_suff; assumption.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [CdIdb_frame] and [CKCdIdb_epth_frames] contain the canonical
    frame, so the general strong completeness theorem applies to each.
    Soundness on the correspondence class restricts to the sufficient
    class. Thus local consequence in either class coincides with
    derivability from the same context. *)

Theorem CKCdIdb_Strong_Completeness : forall Γ φ,
  loc_conseq CdIdb_frame Γ φ -> CKCdIdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCdIdb_axioms CdIdb_frame CF_CKCdIdb Γ φ H).
Qed.

Theorem CKCdIdb_Sound_Complete : forall Γ φ,
  CKCdIdbH_prv Γ φ <-> loc_conseq CdIdb_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKCdIdb_Soundness | apply CKCdIdb_Strong_Completeness].
Qed.

Theorem suff_CKCdIdb_Strong_Completeness : forall Γ φ,
  loc_conseq CKCdIdb_epth_frames Γ φ -> CKCdIdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCdIdb_axioms CKCdIdb_epth_frames CF_CKCdIdb_epth Γ φ H).
Qed.

Theorem suff_CKCdIdb_Sound_Complete : forall Γ φ,
  CKCdIdbH_prv Γ φ <-> loc_conseq CKCdIdb_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKCdIdb_Soundness Γ φ Hprv M (CKCdIdb_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKCdIdb_Strong_Completeness.
Qed.
