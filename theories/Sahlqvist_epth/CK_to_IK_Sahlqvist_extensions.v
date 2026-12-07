(** Sahlqvist extensions of the logics between CK and IK and their
    weak-normality variants. Each instance uses the sufficient frame
    conditions for the base logic together with the first-order
    correspondents of the added Sahlqvist schemes. *)

From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
From Soundness Require Import CK_soundness WK_soundness CK_Cd_soundness
  CK_Idb_soundness CK_Cd_Nd_soundness CK_Idb_Nd_soundness CK_Cd_Idb_soundness
  IK_soundness CK_Ndb_soundness CK_Cd_Ndb_soundness CK_Idb_Ndb_soundness
  CK_Cd_Idb_Ndb_soundness.
From Sahlqvist_prelims Require Import sahlqvist_syntax.
From Complepth Require Import general_epth_completeness common_epth_conditions
  epth_canonicity CK_completeness WK_completeness CK_Cd_completeness CK_Idb_completeness 
  CK_Cd_Nd_completeness CK_Idb_Nd_completeness CK_Cd_Idb_completeness IK_completeness 
  CK_Ndb_completeness CK_Cd_Ndb_completeness CK_Idb_Ndb_completeness CK_Cd_Idb_Ndb_completeness.
From Sahlqvist_epth Require Import sahlqvist_completeness.

(** * CK and WK

    Each instance has the same two obligations. The canonical frame of
    every extension containing the base must satisfy its frame conditions,
    and frames satisfying those conditions must validate its base axioms.
    Backward confluence gives the condition for CK. WK adds [Nd]. *)

Lemma CK_sahlqvist_canonical_base Lambda :
  Included _ CK_axioms Lambda -> CK_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CK_epth_frames.
  apply CF_backward_confluent.
Qed.

Lemma CK_sufficient_axioms_valid F :
  CK_epth_frames F -> epth_axiom_frames CK_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CK_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CK_Soundness (Empty_set form) φ HD M
    (CK_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CK_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CK_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CK_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CK_sufficient_axioms_valid.
  - apply CK_sahlqvist_canonical_base.
Qed.

Lemma WK_sahlqvist_canonical_base Lambda :
  Included _ WK_axioms Lambda -> WK_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold WK_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  apply (CF_suff_Nd (epth_schema_axioms Lambda)).
  apply epth_schema_axioms_contains, Hinc. unfold WK_axioms, In. eauto.
Qed.

Lemma WK_sufficient_axioms_valid F :
  WK_epth_frames F -> epth_axiom_frames WK_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv WK_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (WK_Soundness (Empty_set form) φ HD M
    (WK_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem WK_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ WK_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames WK_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply WK_sufficient_axioms_valid.
  - apply WK_sahlqvist_canonical_base.
Qed.

(** * Adding Cd or Idb to CK

    For [Cd] we use [cluster_Cd_frame], and for [Idb] we use
    [stable_Idb_frame]. In each case the canonical frame satisfies the
    condition as soon as the surrounding logic contains the base axiom. *)

Lemma CKCd_sahlqvist_canonical_base Lambda :
  Included _ CKCd_axioms Lambda -> CKCd_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKCd_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  apply (CF_cluster_Cd (epth_schema_axioms Lambda)).
  intros φ ψ.
  apply epth_schema_axioms_contains, Hinc. unfold CKCd_axioms, In. eauto.
Qed.

Lemma CKCd_sufficient_axioms_valid F :
  CKCd_epth_frames F -> epth_axiom_frames CKCd_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKCd_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKCd_Soundness (Empty_set form) φ HD M
    (CKCd_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKCd_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKCd_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKCd_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKCd_sufficient_axioms_valid.
  - apply CKCd_sahlqvist_canonical_base.
Qed.

Lemma CKIdb_sahlqvist_canonical_base Lambda :
  Included _ CKIdb_axioms Lambda -> CKIdb_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKIdb_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  apply (CF_stable_Idb (epth_schema_axioms Lambda)).
  intros φ ψ.
  apply epth_schema_axioms_contains, Hinc. unfold CKIdb_axioms, In. eauto.
Qed.

Lemma CKIdb_sufficient_axioms_valid F :
  CKIdb_epth_frames F -> epth_axiom_frames CKIdb_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKIdb_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKIdb_Soundness (Empty_set form) φ HD M
    (CKIdb_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKIdb_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKIdb_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKIdb_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKIdb_sufficient_axioms_valid.
  - apply CKIdb_sahlqvist_canonical_base.
Qed.

(** * Adding Cd or Idb in the presence of Nd

    For [Nd], the axiom [◊ ⊥ → ⊥], the extra condition says that only
    the exploding world can reach the exploding world by a modal step. *)

Lemma CKCdNd_sahlqvist_canonical_base Lambda :
  Included _ CKCdNd_axioms Lambda -> CKCdNd_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKCdNd_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  split.
  {
    apply (CF_cluster_Cd (epth_schema_axioms Lambda)).
    intros φ ψ.
    apply epth_schema_axioms_contains, Hinc. unfold CKCdNd_axioms, In. eauto.
  }
  apply (CF_suff_Nd (epth_schema_axioms Lambda)).
  apply epth_schema_axioms_contains, Hinc. unfold CKCdNd_axioms, In. eauto.
Qed.

Lemma CKCdNd_sufficient_axioms_valid F :
  CKCdNd_epth_frames F -> epth_axiom_frames CKCdNd_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKCdNd_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKCdNd_Soundness (Empty_set form) φ HD M
    (CKCdNd_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKCdNd_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKCdNd_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKCdNd_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKCdNd_sufficient_axioms_valid.
  - apply CKCdNd_sahlqvist_canonical_base.
Qed.

Lemma CKIdbNd_sahlqvist_canonical_base Lambda :
  Included _ CKIdbNd_axioms Lambda -> CKIdbNd_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKIdbNd_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  split.
  {
    apply (CF_stable_Idb (epth_schema_axioms Lambda)).
    intros φ ψ.
    apply epth_schema_axioms_contains, Hinc. unfold CKIdbNd_axioms, In. eauto.
  }
  apply (CF_suff_Nd (epth_schema_axioms Lambda)).
  apply epth_schema_axioms_contains, Hinc. unfold CKIdbNd_axioms, In. eauto.
Qed.

Lemma CKIdbNd_sufficient_axioms_valid F :
  CKIdbNd_epth_frames F -> epth_axiom_frames CKIdbNd_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKIdbNd_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKIdbNd_Soundness (Empty_set form) φ HD M
    (CKIdbNd_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKIdbNd_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKIdbNd_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKIdbNd_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKIdbNd_sufficient_axioms_valid.
  - apply CKIdbNd_sahlqvist_canonical_base.
Qed.

(** * Combining Cd and Idb

    We first impose both frame conditions together. Adding [Nd] as well
    yields the instance for IK. *)

Lemma CKCdIdb_sahlqvist_canonical_base Lambda :
  Included _ CKCdIdb_axioms Lambda -> CKCdIdb_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKCdIdb_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  split.
  {
    apply (CF_cluster_Cd (epth_schema_axioms Lambda)).
    intros φ ψ.
    apply epth_schema_axioms_contains, Hinc. unfold CKCdIdb_axioms, In. eauto.
  }
  apply (CF_stable_Idb (epth_schema_axioms Lambda)).
  intros φ ψ.
  apply epth_schema_axioms_contains, Hinc. unfold CKCdIdb_axioms, In. eauto.
Qed.

Lemma CKCdIdb_sufficient_axioms_valid F :
  CKCdIdb_epth_frames F -> epth_axiom_frames CKCdIdb_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKCdIdb_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKCdIdb_Soundness (Empty_set form) φ HD M
    (CKCdIdb_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKCdIdb_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKCdIdb_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKCdIdb_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKCdIdb_sufficient_axioms_valid.
  - apply CKCdIdb_sahlqvist_canonical_base.
Qed.

Lemma IK_sahlqvist_canonical_base Lambda :
  Included _ IK_axioms Lambda -> IK_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold IK_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  split.
  {
    apply (CF_cluster_Cd (epth_schema_axioms Lambda)).
    intros φ ψ.
    apply epth_schema_axioms_contains, Hinc. unfold IK_axioms, In. eauto.
  }
  split.
  {
    apply (CF_stable_Idb (epth_schema_axioms Lambda)).
    intros φ ψ.
    apply epth_schema_axioms_contains, Hinc. unfold IK_axioms, In. eauto.
  }
  apply (CF_suff_Nd (epth_schema_axioms Lambda)).
  apply epth_schema_axioms_contains, Hinc. unfold IK_axioms, In. eauto.
Qed.

Lemma IK_sufficient_axioms_valid F :
  IK_epth_frames F -> epth_axiom_frames IK_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv IK_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (IK_Soundness (Empty_set form) φ HD M
    (IK_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem IK_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ IK_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames IK_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply IK_sufficient_axioms_valid.
  - apply IK_sahlqvist_canonical_base.
Qed.

(** * The four bases with Ndb

    For the weaker axiom [Ndb], [◊ ⊥ → □ ⊥], a world that has the
    exploding world as a modal successor must have it as its only modal
    successor. We add this condition to CK alone, to each of its [Cd]
    and [Idb] extensions, and to the extension containing both. *)

Lemma CKNdb_sahlqvist_canonical_base Lambda :
  Included _ CKNdb_axioms Lambda -> CKNdb_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKNdb_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  apply (CF_suff_Ndb (epth_schema_axioms Lambda)).
  apply epth_schema_axioms_contains, Hinc. unfold CKNdb_axioms, In. eauto.
Qed.

Lemma CKNdb_sufficient_axioms_valid F :
  CKNdb_epth_frames F -> epth_axiom_frames CKNdb_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKNdb_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKNdb_Soundness (Empty_set form) φ HD M
    (CKNdb_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKNdb_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKNdb_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKNdb_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKNdb_sufficient_axioms_valid.
  - apply CKNdb_sahlqvist_canonical_base.
Qed.

Lemma CKCdNdb_sahlqvist_canonical_base Lambda :
  Included _ CKCdNdb_axioms Lambda -> CKCdNdb_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKCdNdb_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  split.
  {
    apply (CF_cluster_Cd (epth_schema_axioms Lambda)).
    intros φ ψ.
    apply epth_schema_axioms_contains, Hinc. unfold CKCdNdb_axioms, In. eauto.
  }
  apply (CF_suff_Ndb (epth_schema_axioms Lambda)).
  apply epth_schema_axioms_contains, Hinc. unfold CKCdNdb_axioms, In. eauto.
Qed.

Lemma CKCdNdb_sufficient_axioms_valid F :
  CKCdNdb_epth_frames F -> epth_axiom_frames CKCdNdb_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKCdNdb_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKCdNdb_Soundness (Empty_set form) φ HD M
    (CKCdNdb_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKCdNdb_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKCdNdb_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKCdNdb_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKCdNdb_sufficient_axioms_valid.
  - apply CKCdNdb_sahlqvist_canonical_base.
Qed.

Lemma CKIdbNdb_sahlqvist_canonical_base Lambda :
  Included _ CKIdbNdb_axioms Lambda -> CKIdbNdb_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKIdbNdb_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  split.
  {
    apply (CF_suff_Ndb (epth_schema_axioms Lambda)).
    apply epth_schema_axioms_contains, Hinc. unfold CKIdbNdb_axioms, In. eauto.
  }
  apply (CF_stable_Idb (epth_schema_axioms Lambda)).
  intros φ ψ.
  apply epth_schema_axioms_contains, Hinc. unfold CKIdbNdb_axioms, In. eauto.
Qed.

Lemma CKIdbNdb_sufficient_axioms_valid F :
  CKIdbNdb_epth_frames F -> epth_axiom_frames CKIdbNdb_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKIdbNdb_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKIdbNdb_Soundness (Empty_set form) φ HD M
    (CKIdbNdb_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKIdbNdb_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKIdbNdb_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKIdbNdb_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKIdbNdb_sufficient_axioms_valid.
  - apply CKIdbNdb_sahlqvist_canonical_base.
Qed.

Lemma CKCdIdbNdb_sahlqvist_canonical_base Lambda :
  Included _ CKCdIdbNdb_axioms Lambda -> CKCdIdbNdb_epth_frames (CF (epth_schema_axioms Lambda)).
Proof.
  intro Hinc. unfold CKCdIdbNdb_epth_frames.
  split.
  {
    apply CF_backward_confluent.
  }
  split.
  {
    apply (CF_cluster_Cd (epth_schema_axioms Lambda)).
    intros φ ψ.
    apply epth_schema_axioms_contains, Hinc. unfold CKCdIdbNdb_axioms, In. eauto.
  }
  split.
  {
    apply (CF_stable_Idb (epth_schema_axioms Lambda)).
    intros φ ψ.
    apply epth_schema_axioms_contains, Hinc. unfold CKCdIdbNdb_axioms, In. eauto.
  }
  apply (CF_suff_Ndb (epth_schema_axioms Lambda)).
  apply epth_schema_axioms_contains, Hinc. unfold CKCdIdbNdb_axioms, In. eauto.
Qed.

Lemma CKCdIdbNdb_sufficient_axioms_valid F :
  CKCdIdbNdb_epth_frames F -> epth_axiom_frames CKCdIdbNdb_axioms F.
Proof.
  intros HF φ Hφ M HM w. subst F.
  assert (HD : extCKH_prv CKCdIdbNdb_axioms (Empty_set form) φ).
  { apply Ax. right. exact Hφ. }
  apply (CKCdIdbNdb_Soundness (Empty_set form) φ HD M
    (CKCdIdbNdb_epth_frames_correspond (@fra M) HF) w).
  intros ψ Hψ. inversion Hψ.
Qed.

Theorem CKCdIdbNdb_sahlqvist_Sound_Complete Extra :
  (forall φ, Extra φ -> sahlqvist φ) -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ CKCdIdbNdb_axioms Extra)) Gamma φ <->
  loc_conseq (sahlqvist_condition_frames CKCdIdbNdb_epth_frames Extra) Gamma φ.
Proof.
  apply sahlqvist_condition_soundness_and_completeness.
  - apply CKCdIdbNdb_sufficient_axioms_valid.
  - apply CKCdIdbNdb_sahlqvist_canonical_base.
Qed.

