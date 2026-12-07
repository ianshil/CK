From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_soundness.
From Complepth Require Import general_epth_completeness common_epth_conditions.

(** * The canonical frame for CK

    With no additional axioms, the correspondence class consists of all
    frames. The ep-theory construction also gives backward confluence, so the
    canonical frame belongs to the smaller class [CK_epth_frames]. *)

Definition CK_axioms : form -> Prop := fun _ => False.

Definition CK_epth_frames (F : frame) : Prop :=
  backward_confluent F.

Lemma CF_CK : (fun _ => True) (CF CK_axioms).
Proof.
  exact I.
Qed.

Lemma CF_CK_epth : CK_epth_frames (CF CK_axioms).
Proof.
  unfold CK_epth_frames.
  apply CF_backward_confluent.
Qed.

Lemma CK_epth_frames_correspond F : CK_epth_frames F -> (fun _ => True) F.
Proof.
  intros _. exact I.
Qed.

(** * Soundness and strong completeness for the two frame classes

    The general completeness theorem applies first to all frames and then to
    backward-confluent frames, since both classes contain the canonical
    frame. CK soundness gives the converse implication for arbitrary contexts
    in both classes. *)

Theorem CK_Strong_Completeness : forall Γ φ,
  loc_conseq (fun _ => True) Γ φ -> CKH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CK_axioms (fun _ => True) CF_CK Γ φ H).
Qed.

Theorem CK_Sound_Complete : forall Γ φ,
  CKH_prv Γ φ <-> loc_conseq (fun _ => True) Γ φ.
Proof.
  intros Γ φ. split; [apply CK_Soundness | apply CK_Strong_Completeness].
Qed.

Theorem suff_CK_Strong_Completeness : forall Γ φ,
  loc_conseq CK_epth_frames Γ φ -> CKH_prv Γ φ.
Proof.
  intros Γ φ H.
  exact (Strong_Completeness CK_axioms CK_epth_frames CF_CK_epth Γ φ H).
Qed.

Theorem suff_CK_Sound_Complete : forall Γ φ,
  CKH_prv Γ φ <-> loc_conseq CK_epth_frames Γ φ.
Proof.
  intros Γ φ. split.
  - intros Hprv M HM w Hw.
    exact (CK_Soundness Γ φ Hprv M (CK_epth_frames_correspond (@fra M) HM) w Hw).
  - apply suff_CK_Strong_Completeness.
Qed.
