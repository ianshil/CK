From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_Idb_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK with Idb

    The [Idb] schema gives [stable_Idb_frame] on the canonical frame.
    Together with backward confluence, this condition implies the
    correspondence condition [Idb_frame]. *)

Definition CKIdb_axioms : form -> Prop := fun x => exists A B, Idb A B = x.

Definition CKIdb_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ stable_Idb_frame F.

Lemma CF_CKIdb : Idb_frame (CF CKIdb_axioms).
Proof.
  apply (CF_Idb CKIdb_axioms). intros A B. unfold CKIdb_axioms. eauto.
Qed.

Lemma CF_CKIdb_epth : CKIdb_epth_frames (CF CKIdb_axioms).
Proof.
  unfold CKIdb_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_stable_Idb CKIdb_axioms). intros A B. unfold CKIdb_axioms. eauto.
Qed.

Lemma CKIdb_epth_frames_correspond F : CKIdb_epth_frames F -> Idb_frame F.
Proof.
  intros [Hback HIdb].
  apply suff_impl_Idb. apply stable_Idb_is_suff; assumption.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [Idb_frame] and [CKIdb_epth_frames] contain the canonical frame,
    so the general strong completeness theorem applies to each. Soundness
    on the correspondence class restricts to the sufficient class. Thus
    local consequence in either class coincides with derivability from the
    same context. *)

Theorem CKIdb_Strong_Completeness : forall Γ φ,
  loc_conseq Idb_frame Γ φ -> CKIdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKIdb_axioms Idb_frame CF_CKIdb Γ φ H).
Qed.

Theorem CKIdb_Sound_Complete : forall Γ φ,
  CKIdbH_prv Γ φ <-> loc_conseq Idb_frame Γ φ.
Proof.
  intros Γ φ. split; [apply CKIdb_Soundness | apply CKIdb_Strong_Completeness].
Qed.

Theorem suff_CKIdb_Strong_Completeness : forall Γ φ,
  loc_conseq CKIdb_epth_frames Γ φ -> CKIdbH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CKIdb_axioms CKIdb_epth_frames CF_CKIdb_epth Γ φ H).
Qed.

Theorem suff_CKIdb_Sound_Complete : forall Γ φ,
  CKIdbH_prv Γ φ <-> loc_conseq CKIdb_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CKIdb_Soundness Γ φ Hprv M (CKIdb_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CKIdb_Strong_Completeness.
Qed.
