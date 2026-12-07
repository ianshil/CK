From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import IK_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for IK

    IK extends CK by [Cd], [Idb] and [Nd]. Its backward-confluent ep-theory
    frame satisfies the cluster condition for [Cd] and the stability
    condition for [Idb]. By [Nd], every modal predecessor of the exploding
    world is itself exploding. *)

Definition IK_axioms : form -> Prop := 
  fun x => (exists A B, Cd A B = x \/ Idb A B = x) \/ Nd = x.

Definition IK_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ cluster_Cd_frame F /\ stable_Idb_frame F /\ suff_Nd_frame F.

Lemma CF_IK : CdIdbNb_frame (CF IK_axioms).
Proof.
  repeat split.
  - apply (CF_Cd IK_axioms). intros A B. unfold IK_axioms. eauto.
  - apply (CF_Idb IK_axioms). intros A B. unfold IK_axioms. eauto.
  - apply (CF_Nd IK_axioms). unfold IK_axioms. eauto.
Qed.

Lemma CF_IK_epth : IK_epth_frames (CF IK_axioms).
Proof.
  unfold IK_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_cluster_Cd IK_axioms). intros A B. unfold IK_axioms. eauto.
  - apply (CF_stable_Idb IK_axioms). intros A B. unfold IK_axioms. eauto.
  - apply (CF_suff_Nd IK_axioms). unfold IK_axioms. eauto.
Qed.

Lemma IK_epth_frames_correspond F : IK_epth_frames F -> CdIdbNb_frame F.
Proof.
  intros [Hback [HCd [HIdb HNd]]].
  repeat split.
  - apply suff_impl_Cd, cluster_Cd_is_suff, HCd.
  - apply suff_impl_Idb. apply stable_Idb_is_suff; assumption.
  - apply suff_impl_Nd, HNd.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [CdIdbNb_frame] and [IK_epth_frames] contain the canonical frame,
    so the general strong completeness theorem applies to each. Soundness
    on the correspondence class restricts to the sufficient class. Thus
    local consequence in either class coincides with derivability from the
    same context. *)

Theorem IK_Strong_Completeness : forall Γ φ,
  loc_conseq CdIdbNb_frame Γ φ -> IKH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness IK_axioms CdIdbNb_frame CF_IK Γ φ H).
Qed.

Theorem IK_Sound_Complete : forall Γ φ,
  IKH_prv Γ φ <-> loc_conseq CdIdbNb_frame Γ φ.
Proof.
  intros Γ φ. split; [apply IK_Soundness | apply IK_Strong_Completeness].
Qed.

Theorem suff_IK_Strong_Completeness : forall Γ φ,
  loc_conseq IK_epth_frames Γ φ -> IKH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness IK_axioms IK_epth_frames CF_IK_epth Γ φ H).
Qed.

Theorem suff_IK_Sound_Complete : forall Γ φ,
  IKH_prv Γ φ <-> loc_conseq IK_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (IK_Soundness Γ φ Hprv M (IK_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_IK_Strong_Completeness.
Qed.
