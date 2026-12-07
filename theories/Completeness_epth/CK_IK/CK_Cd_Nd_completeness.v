From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Cd_Nd_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Cd and Nd

    The canonical frame combines the cluster condition for [Cd] with
    [suff_Nd_frame], which says that a world with a modal edge to the
    exploding world must itself be exploding. With backward confluence these
    conditions give the sufficient frame class. *)

Definition CKCdNd_axioms : form -> Prop := fun x => (exists A B, Cd A B = x) \/ Nd = x.

Definition CKCdNd_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ cluster_Cd_frame F /\ suff_Nd_frame F.

Lemma CF_CKCdNd : CdNd_frame (CF CKCdNd_axioms).
Proof.
  repeat split.
  - apply (CF_Cd CKCdNd_axioms). intros A B. unfold CKCdNd_axioms. eauto.
  - apply (CF_Nd CKCdNd_axioms). unfold CKCdNd_axioms. eauto.
Qed.

Lemma CF_CKCdNd_epth : CKCdNd_epth_frames (CF CKCdNd_axioms).
Proof.
  unfold CKCdNd_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_cluster_Cd CKCdNd_axioms). intros A B. unfold CKCdNd_axioms. eauto.
  - apply (CF_suff_Nd CKCdNd_axioms). unfold CKCdNd_axioms. eauto.
Qed.

Lemma CKCdNd_epth_frames_correspond F : CKCdNd_epth_frames F -> CdNd_frame F.
Proof.
  intros [Hback [HCd HNd]].
  repeat split.
  - apply suff_impl_Cd, cluster_Cd_is_suff, HCd.
  - apply suff_impl_Nd, HNd.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [CdNd_frame] and [CKCdNd_epth_frames] contain the canonical frame,
    so the general strong completeness theorem applies to each. Soundness
    on the correspondence class restricts to the sufficient class. Thus
    local consequence in either class coincides with derivability from the
    same context. *)

Theorem CKCdNd_Strong_Completeness : forall Γ φ,
  loc_conseq CdNd_frame Γ φ -> CKCdNdH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCdNd_axioms CdNd_frame CF_CKCdNd Γ φ H).
Qed.

Theorem CKCdNd_Sound_Complete : forall Γ φ,
  CKCdNdH_prv Γ φ <-> loc_conseq CdNd_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKCdNd_Soundness | apply CKCdNd_Strong_Completeness].
Qed.

Theorem suff_CKCdNd_Strong_Completeness : forall Γ φ,
  loc_conseq CKCdNd_epth_frames Γ φ -> CKCdNdH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCdNd_axioms CKCdNd_epth_frames CF_CKCdNd_epth Γ φ H).
Qed.

Theorem suff_CKCdNd_Sound_Complete : forall Γ φ,
  CKCdNdH_prv Γ φ <-> loc_conseq CKCdNd_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKCdNd_Soundness Γ φ Hprv M (CKCdNd_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKCdNd_Strong_Completeness.
Qed.
