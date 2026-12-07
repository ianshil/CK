From Stdlib Require Import Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From GHC Require Export extra_properties.
From Kripke Require Import kripke_sem.
From Soundness Require Import general_soundness.
From Complepth Require Import general_epth_completeness.

(** * Substitution and frame validity

    On a fixed frame, interpret each atom by the formula assigned to it
    by a substitution. Forcing in the resulting model agrees with forcing
    the substituted formula in the original model. Hence a frame that
    validates a formula also validates every instance of it. *)

Definition epth_model_substitution (M : model) (sigma : nat -> form) : model.
Proof.
  refine {| fra := @fra M; val := fun w p => forces M w (sigma p) |}.
  - intros u v Huv p Hp. eapply Persistence; eassumption.
  - intro p. apply Expl.
Defined.

Lemma epth_forcing_substitution M sigma φ w :
  forces (epth_model_substitution M sigma) w φ <-> forces M w (subst sigma φ).
Proof.
  revert w. induction φ; intro w.
  - reflexivity.
  - reflexivity.
  - cbn [forces subst]. rewrite IHφ1, IHφ2. reflexivity.
  - cbn [forces subst]. rewrite IHφ1, IHφ2. reflexivity.
  - cbn [forces subst]. split; intros H v Hwv Hv.
    + apply (proj1 (IHφ2 v)), (H v Hwv), (proj2 (IHφ1 v)), Hv.
    + apply (proj2 (IHφ2 v)), (H v Hwv), (proj1 (IHφ1 v)), Hv.
  - cbn [forces subst]. split; intros H v Hwv u Hvu.
    + apply (proj1 (IHφ u)), (H v Hwv u Hvu).
    + apply (proj2 (IHφ u)), (H v Hwv u Hvu).
  - cbn [forces subst]. split; intros H v Hwv;
      destruct (H v Hwv) as [u [Hvu Hu]]; exists u; split;
      [exact Hvu | |exact Hvu |].
    + apply (proj1 (IHφ u)), Hu.
    + apply (proj2 (IHφ u)), Hu.
Qed.

Lemma epth_frame_valid_substitution F φ sigma :
  fvalid F φ -> fvalid F (subst sigma φ).
Proof.
  intros H M HM w. apply (proj1 (epth_forcing_substitution M sigma φ w)).
  exact (H (epth_model_substitution M sigma) HM w).
Qed.

(** * Canonical schemes and jointly canonical families

    A scheme is canonical if it is valid on the EP-theory canonical frame
    for every collection of schemes containing it. In [canonical_over] the
    collection must also contain a specified base. In [canonical_set] each
    member must be canonical on its own. *)

Definition canonical (φ : form) : Prop :=
  forall Lambda, Lambda φ -> fvalid (CF (epth_schema_axioms Lambda)) φ.

Definition canonical_over (Base : form -> Prop) (φ : form) : Prop :=
  forall Lambda, Included _ Base Lambda -> Lambda φ ->
    fvalid (CF (epth_schema_axioms Lambda)) φ.

Definition canonical_set (Lambda : form -> Prop) : Prop :=
  forall φ, Lambda φ -> canonical φ.

(* For joint canonicity, each axiom may use the other members of its family. *)

Definition canonical_family (Base : form -> Prop) : Prop :=
  forall Lambda, Included _ Base Lambda -> forall φ, Base φ ->
    fvalid (CF (epth_schema_axioms Lambda)) φ.

Definition epth_axiom_frames (Lambda : form -> Prop) (F : frame) : Prop :=
  forall φ, Lambda φ -> fvalid F φ.

(** * Proving canonicity from substitution instances

    To prove a scheme canonical, it suffices to establish validity on
    [CF AdAx] whenever [AdAx] includes all its instances. For a unary
    scheme we can work directly with [extend_with_scheme]. The family
    version makes the instances of all members available together. *)

Lemma canonical_from_instances φ :
  (forall AdAx, (forall sigma, AdAx (subst sigma φ)) -> fvalid (CF AdAx) φ) ->
  canonical φ.
Proof.
  intros H Lambda Hφ. apply H. intro sigma.
  exists φ, sigma. split; [exact Hφ | reflexivity].
Qed.

Lemma canonical_from_scheme_extension (scheme : form -> form) :
  (forall A, subst (fun _ => A) (scheme (# 0)) = scheme A) ->
  (forall AdAx, fvalid (CF (extend_with_scheme AdAx scheme)) (scheme (# 0))) ->
  canonical (scheme (# 0)).
Proof.
  intros Hsubst Hvalid. apply canonical_from_instances. intros AdAx Hinst.
  specialize (Hvalid AdAx). rewrite extend_with_scheme_absorbed in Hvalid.
  - exact Hvalid.
  - intro A. rewrite <- Hsubst. apply Hinst.
Qed.

Lemma canonical_relative Base φ : canonical φ -> canonical_over Base φ.
Proof. intros H Lambda HBase Hφ. apply H, Hφ. Qed.

Lemma canonical_family_from_instances Base :
  (forall AdAx,
    (forall φ, Base φ -> forall sigma, AdAx (subst sigma φ)) ->
    forall φ, Base φ -> fvalid (CF AdAx) φ) ->
  canonical_family Base.
Proof.
  intros H Lambda Hinc φ Hφ. apply H; [|exact Hφ].
  intros ψ Hψ sigma. exists ψ, sigma.
  split; [apply Hinc, Hψ | reflexivity].
Qed.

(** * Unions and validity on the canonical frame

    Individual canonicity implies joint canonicity. Both properties are
    closed under unions, since any collection containing a union contains
    both of its parts. Taking the collection to be the schemes themselves
    gives validity on their own canonical frame. *)

Lemma canonical_set_family Base :
  canonical_set Base -> canonical_family Base.
Proof.
  intros H Lambda Hinc φ Hφ. apply (H φ Hφ), Hinc, Hφ.
Qed.

Lemma canonical_set_union Lambda Delta :
  canonical_set Lambda -> canonical_set Delta ->
  canonical_set (Union _ Lambda Delta).
Proof.
  intros HL HD φ Hφ. inversion Hφ; [apply HL | apply HD]; assumption.
Qed.

Lemma canonical_frame_validates Lambda :
  canonical_set Lambda -> epth_axiom_frames Lambda (CF (epth_schema_axioms Lambda)).
Proof. intros H φ Hφ. exact (H φ Hφ Lambda Hφ). Qed.

Lemma canonical_family_union Base Extra :
  canonical_family Base -> canonical_family Extra ->
  canonical_family (Union _ Base Extra).
Proof.
  intros HB HE Lambda Hinc φ Hφ. inversion Hφ as [A HA | A HA]; subst A.
  - apply (HB Lambda); [|exact HA]. intros ψ Hψ. apply Hinc. left. exact Hψ.
  - apply (HE Lambda); [|exact HA]. intros ψ Hψ. apply Hinc. right. exact Hψ.
Qed.

Lemma canonical_family_frame_validates Lambda :
  canonical_family Lambda -> epth_axiom_frames Lambda (CF (epth_schema_axioms Lambda)).
Proof.
  intros H φ Hφ. apply (H Lambda); [intros A HA; exact HA | exact Hφ].
Qed.

(** * Soundness and strong completeness for canonical schemes

    The frame class consists of the frames validating the schemes in
    [Lambda]. Canonicity puts the EP-theory frame in this class, so the
    general strong completeness theorem applies. Soundness follows from
    validity under substitution for any collection of schemes. *)

Theorem canonicity_Strong_Completeness Lambda :
  canonical_set Lambda -> forall Gamma φ,
  loc_conseq (epth_axiom_frames Lambda) Gamma φ ->
  extCKH_prv (epth_schema_axioms Lambda) Gamma φ.
Proof.
  intros H Gamma φ Hconseq.
  exact (Strong_Completeness (epth_schema_axioms Lambda)
    (epth_axiom_frames Lambda) (canonical_frame_validates Lambda H)
    Gamma φ Hconseq).
Qed.

Theorem canonicity_Soundness Lambda : forall Gamma φ,
  extCKH_prv (epth_schema_axioms Lambda) Gamma φ ->
  loc_conseq (epth_axiom_frames Lambda) Gamma φ.
Proof.
  apply Soundness. intros F HF A [φ [sigma [Hφ ->]]].
  apply epth_frame_valid_substitution, HF, Hφ.
Qed.

Theorem canonicity_Sound_Complete Lambda :
  canonical_set Lambda -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms Lambda) Gamma φ <->
  loc_conseq (epth_axiom_frames Lambda) Gamma φ.
Proof.
  intros H Gamma φ. split.
  - apply canonicity_Soundness.
  - apply canonicity_Strong_Completeness, H.
Qed.

Corollary canonicity_union_Sound_Complete Lambda Delta :
  canonical_set Lambda -> canonical_set Delta -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ Lambda Delta)) Gamma φ <->
  loc_conseq (epth_axiom_frames (Union _ Lambda Delta)) Gamma φ.
Proof.
  intros HL HD. apply canonicity_Sound_Complete, canonical_set_union; assumption.
Qed.

(** * Strong completeness for jointly canonical families

    Joint canonicity also puts the EP-theory frame in the required class.
    This gives strong completeness even when the proof of canonical validity
    for one scheme uses other members of the family. The final corollary
    applies this argument to the union of two such families. *)

Theorem canonicity_family_Strong_Completeness Lambda :
  canonical_family Lambda -> forall Gamma φ,
  loc_conseq (epth_axiom_frames Lambda) Gamma φ ->
  extCKH_prv (epth_schema_axioms Lambda) Gamma φ.
Proof.
  intros H Gamma φ Hconseq.
  exact (Strong_Completeness (epth_schema_axioms Lambda)
    (epth_axiom_frames Lambda) (canonical_family_frame_validates Lambda H)
    Gamma φ Hconseq).
Qed.

Theorem canonicity_family_Sound_Complete Lambda :
  canonical_family Lambda -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms Lambda) Gamma φ <->
  loc_conseq (epth_axiom_frames Lambda) Gamma φ.
Proof.
  intros H Gamma φ. split.
  - apply canonicity_Soundness.
  - apply canonicity_family_Strong_Completeness, H.
Qed.

Corollary canonicity_family_union_Sound_Complete Lambda Delta :
  canonical_family Lambda -> canonical_family Delta -> forall Gamma φ,
  extCKH_prv (epth_schema_axioms (Union _ Lambda Delta)) Gamma φ <->
  loc_conseq (epth_axiom_frames (Union _ Lambda Delta)) Gamma φ.
Proof.
  intros HL HD. apply canonicity_family_Sound_Complete,
    canonical_family_union; assumption.
Qed.
