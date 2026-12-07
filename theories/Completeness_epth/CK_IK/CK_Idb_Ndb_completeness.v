From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Idb_Ndb_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Idb and Ndb

    The canonical frame combines the stability condition for [Idb] with
    [suff_Ndb_frame]. A world with a modal edge to the exploding world can
    then have only exploding modal successors. These properties and
    backward confluence imply [IdbNdb_frame]. *)

Definition CKIdbNdb_axioms : form -> Prop := 
  fun x => (exists A B, Idb A B = x) \/ Ndb = x.

Definition CKIdbNdb_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ suff_Ndb_frame F /\ stable_Idb_frame F.

Lemma CF_CKIdbNdb : IdbNdb_frame (CF CKIdbNdb_axioms).
Proof.
  repeat split.
  - apply (CF_Ndb CKIdbNdb_axioms). unfold CKIdbNdb_axioms. eauto.
  - apply (CF_Idb CKIdbNdb_axioms). intros A B. unfold CKIdbNdb_axioms. eauto.
Qed.

Lemma CF_CKIdbNdb_epth : CKIdbNdb_epth_frames (CF CKIdbNdb_axioms).
Proof.
  unfold CKIdbNdb_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_suff_Ndb CKIdbNdb_axioms). unfold CKIdbNdb_axioms. eauto.
  - apply (CF_stable_Idb CKIdbNdb_axioms). intros A B. unfold CKIdbNdb_axioms. eauto.
Qed.

Lemma CKIdbNdb_epth_frames_correspond F : CKIdbNdb_epth_frames F -> IdbNdb_frame F.
Proof.
  intros [Hback [HNdb HIdb]].
  repeat split.
  - apply suff_impl_Ndb, HNdb.
  - apply suff_impl_Idb. apply stable_Idb_is_suff; assumption.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [IdbNdb_frame] and [CKIdbNdb_epth_frames] contain the canonical
    frame, so the general strong completeness theorem applies to each.
    Soundness on the correspondence class restricts to the sufficient
    class. Thus local consequence in either class coincides with
    derivability from the same context. *)

Theorem CKIdbNdb_Strong_Completeness : forall Γ φ,
  loc_conseq IdbNdb_frame Γ φ -> CKIdbNdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKIdbNdb_axioms IdbNdb_frame CF_CKIdbNdb Γ φ H).
Qed.

Theorem CKIdbNdb_Sound_Complete : forall Γ φ,
  CKIdbNdbH_prv Γ φ <-> loc_conseq IdbNdb_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKIdbNdb_Soundness | apply CKIdbNdb_Strong_Completeness].
Qed.

Theorem suff_CKIdbNdb_Strong_Completeness : forall Γ φ,
  loc_conseq CKIdbNdb_epth_frames Γ φ -> CKIdbNdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKIdbNdb_axioms CKIdbNdb_epth_frames CF_CKIdbNdb_epth Γ φ H).
Qed.

Theorem suff_CKIdbNdb_Sound_Complete : forall Γ φ,
  CKIdbNdbH_prv Γ φ <-> loc_conseq CKIdbNdb_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKIdbNdb_Soundness Γ φ Hprv M (CKIdbNdb_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKIdbNdb_Strong_Completeness.
Qed.
