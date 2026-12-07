From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Cd_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Cd

    The [Cd] schema distributes diamond over disjunction. In the ep-theory
    frame it gives [cluster_Cd_frame], which implies [Cd_frame]. The
    sufficient class also requires backward confluence. *)

Definition CKCd_axioms : form -> Prop := fun x => exists A B, Cd A B = x.

Definition CKCd_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ cluster_Cd_frame F.

Lemma CF_CKCd : Cd_frame (CF CKCd_axioms).
Proof.
  apply (CF_Cd CKCd_axioms). intros A B. unfold CKCd_axioms. eauto.
Qed.

Lemma CF_CKCd_epth : CKCd_epth_frames (CF CKCd_axioms).
Proof.
  unfold CKCd_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_cluster_Cd CKCd_axioms). intros A B. unfold CKCd_axioms. eauto.
Qed.

Lemma CKCd_epth_frames_correspond F : CKCd_epth_frames F -> Cd_frame F.
Proof.
  intros [Hback HCd].
  apply suff_impl_Cd, cluster_Cd_is_suff, HCd.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [Cd_frame] and [CKCd_epth_frames] contain the canonical frame, so
    the general strong completeness theorem applies to each. Soundness on
    the correspondence class restricts to the sufficient class. Thus local
    consequence in either class coincides with derivability from the same
    context. *)

Theorem CKCd_Strong_Completeness : forall Γ φ,
  loc_conseq Cd_frame Γ φ -> CKCdH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCd_axioms Cd_frame CF_CKCd Γ φ H).
Qed.

Theorem CKCd_Sound_Complete : forall Γ φ,
  CKCdH_prv Γ φ <-> loc_conseq Cd_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKCd_Soundness | apply CKCd_Strong_Completeness].
Qed.

Theorem suff_CKCd_Strong_Completeness : forall Γ φ,
  loc_conseq CKCd_epth_frames Γ φ -> CKCdH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKCd_axioms CKCd_epth_frames CF_CKCd_epth Γ φ H).
Qed.

Theorem suff_CKCd_Sound_Complete : forall Γ φ,
  CKCdH_prv Γ φ <-> loc_conseq CKCd_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKCd_Soundness Γ φ Hprv M (CKCd_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKCd_Strong_Completeness.
Qed.
