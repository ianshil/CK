From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Idb_Nd_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Idb and Nd

    The canonical frame satisfies the stability condition for [Idb]. By
    [Nd], any world with a modal edge to the exploding world is itself
    exploding. Together with backward confluence these properties imply
    [IdbNd_frame]. *)

Definition CKIdbNd_axioms : form -> Prop := 
  fun x => (exists A B, Idb A B = x) \/ Nd = x.

Definition CKIdbNd_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ stable_Idb_frame F /\ suff_Nd_frame F.

Lemma CF_CKIdbNd : IdbNd_frame (CF CKIdbNd_axioms).
Proof.
  repeat split.
  - apply (CF_Idb CKIdbNd_axioms). intros A B. unfold CKIdbNd_axioms. eauto.
  - apply (CF_Nd CKIdbNd_axioms). unfold CKIdbNd_axioms. eauto.
Qed.

Lemma CF_CKIdbNd_epth : CKIdbNd_epth_frames (CF CKIdbNd_axioms).
Proof.
  unfold CKIdbNd_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_stable_Idb CKIdbNd_axioms). intros A B. unfold CKIdbNd_axioms. eauto.
  - apply (CF_suff_Nd CKIdbNd_axioms). unfold CKIdbNd_axioms. eauto.
Qed.

Lemma CKIdbNd_epth_frames_correspond F : CKIdbNd_epth_frames F -> IdbNd_frame F.
Proof.
  intros [Hback [HIdb HNd]].
  repeat split.
  - apply suff_impl_Idb. apply stable_Idb_is_suff; assumption.
  - apply suff_impl_Nd, HNd.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [IdbNd_frame] and [CKIdbNd_epth_frames] contain the canonical
    frame, so the general strong completeness theorem applies to each.
    Soundness on the correspondence class restricts to the sufficient
    class. Thus local consequence in either class coincides with
    derivability from the same context. *)

Theorem CKIdbNd_Strong_Completeness : forall Γ φ,
  loc_conseq IdbNd_frame Γ φ -> CKIdbNdH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKIdbNd_axioms IdbNd_frame CF_CKIdbNd Γ φ H).
Qed.

Theorem CKIdbNd_Sound_Complete : forall Γ φ,
  CKIdbNdH_prv Γ φ <-> loc_conseq IdbNd_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKIdbNd_Soundness | apply CKIdbNd_Strong_Completeness].
Qed.

Theorem suff_CKIdbNd_Strong_Completeness : forall Γ φ,
  loc_conseq CKIdbNd_epth_frames Γ φ -> CKIdbNdH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKIdbNd_axioms CKIdbNd_epth_frames CF_CKIdbNd_epth Γ φ H).
Qed.

Theorem suff_CKIdbNd_Sound_Complete : forall Γ φ,
  CKIdbNdH_prv Γ φ <-> loc_conseq CKIdbNd_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKIdbNd_Soundness Γ φ Hprv M (CKIdbNd_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKIdbNd_Strong_Completeness.
Qed.
