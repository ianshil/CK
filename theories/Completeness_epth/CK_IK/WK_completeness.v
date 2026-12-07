From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import WK_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for WK

    WK adds [Nd] to CK. In the canonical frame, any modal predecessor of
    the exploding world is itself exploding. This gives [Nd_frame] and,
    together with backward confluence, the sufficient class
    [WK_epth_frames]. *)

Definition WK_axioms : form -> Prop := fun x => Nd = x.

Definition WK_epth_frames (F : frame) : Prop :=
  backward_confluent F /\ suff_Nd_frame F.

Lemma CF_WK : Nd_frame (CF WK_axioms).
Proof.
  apply (CF_Nd WK_axioms). unfold WK_axioms. eauto.
Qed.

Lemma CF_WK_epth : WK_epth_frames (CF WK_axioms).
Proof.
  unfold WK_epth_frames.
  repeat split.
  - apply CF_backward_confluent.
  - apply (CF_suff_Nd WK_axioms). unfold WK_axioms. eauto.
Qed.

Lemma WK_epth_frames_correspond F : WK_epth_frames F -> Nd_frame F.
Proof.
  intros [Hback HNd].
  apply suff_impl_Nd, HNd.
Qed.

(** * Soundness and strong completeness for the two frame classes

    Both [Nd_frame] and [WK_epth_frames] contain the canonical frame, so
    the general strong completeness theorem applies to each. Soundness on
    the correspondence class restricts to the sufficient class. Thus local
    consequence in either class coincides with derivability from the same
    context. *)

Theorem WK_Strong_Completeness : forall Γ φ,
  loc_conseq Nd_frame Γ φ -> WKH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness WK_axioms Nd_frame CF_WK Γ φ H).
Qed.

Theorem WK_Sound_Complete : forall Γ φ,
  WKH_prv Γ φ <-> loc_conseq Nd_frame Γ φ.
Proof.
  intros Γ φ. split; [apply WK_Soundness | apply WK_Strong_Completeness].
Qed.

Theorem suff_WK_Strong_Completeness : forall Γ φ,
  loc_conseq WK_epth_frames Γ φ -> WKH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness WK_axioms WK_epth_frames CF_WK_epth Γ φ H).
Qed.

Theorem suff_WK_Sound_Complete : forall Γ φ,
  WKH_prv Γ φ <-> loc_conseq WK_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (WK_Soundness Γ φ Hprv M (WK_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_WK_Strong_Completeness.
Qed.
