From Syntax Require Import im_syntax.
From GHC Require Import CKH.
From Kripke Require Import kripke_sem.
From Algebra.Algebraic_completeness Require Import canonical_general.
From Sahlqvist_prelims Require Import sahlqvist_syntax sahlqvist_frame_classes.
From Sahlqvist Require Import sahlqvist_examples sahlqvist_completeness.

(** * CK extended by seriality

    We apply Sahlqvist completeness to the scheme [□ p → ◊ p]. Its
    correspondent identifies the frame class in the general theorem
    with the serial frames, where every world has a modal successor. *)

Definition seriality_schema : form := □ # 0 → ◊ # 0.

Definition seriality_extension : form -> Prop :=
  schema_axioms (fun φ => φ = seriality_schema).

Definition serial_frames (F : frame) : Prop :=
  forall w : @nodes F, exists z, @mreachable F w z.

Lemma seriality_schema_sahlqvist : sahlqvist seriality_schema.
Proof.
  exists (AntAtom 1 0), (◊ # 0). split; [reflexivity |].
  apply PosDiam, PosVar.
Qed.

Theorem seriality_extension_complete (Gamma : form -> Prop) (φ : form) :
  extCKH_prv seriality_extension Gamma φ <->
  loc_conseq serial_frames Gamma φ.
Proof.
  unfold seriality_extension.
  rewrite (sahlqvist_soundness_and_completeness
    (fun ψ => ψ = seriality_schema)
    (fun ψ H => eq_ind_r sahlqvist seriality_schema_sahlqvist H)).
  apply consequence_same_frames. intro F.
  rewrite (sahlqvist_frame_classes (fun ψ => ψ = seriality_schema)
    (fun ψ H => eq_ind_r sahlqvist seriality_schema_sahlqvist H)).
  split.
  - intro H. exact (proj1 (seriality_correspondence F 0)
      (H seriality_schema eq_refl)).
  - intros H ψ ->. apply (proj2 (seriality_correspondence F 0)). exact H.
Qed.

(** * CK extended by the box T axiom

    For [□ p → p], the same argument gives completeness for a different
    frame class. Each world is either the exploding world or admits a
    path back to itself consisting of an intuitionistic step, a modal
    step and a final intuitionistic step. *)

Definition box_T_schema : form := □ # 0 → # 0.

Definition box_T_frames (F : frame) : Prop :=
  forall w : @nodes F, w = @expl F \/
    exists y z, @ireachable F w y /\ @mreachable F y z /\ @ireachable F z w.

Lemma box_T_schema_sahlqvist : sahlqvist box_T_schema.
Proof.
  exists (AntAtom 1 0), (# 0). split; [reflexivity | apply PosVar].
Qed.

Theorem box_T_extension_complete (Gamma : form -> Prop) (φ : form) :
  extCKH_prv (schema_axioms (fun ψ => ψ = box_T_schema)) Gamma φ <->
  loc_conseq box_T_frames Gamma φ.
Proof.
  rewrite (sahlqvist_soundness_and_completeness
    (fun ψ => ψ = box_T_schema)
    (fun ψ H => eq_ind_r sahlqvist box_T_schema_sahlqvist H)).
  apply consequence_same_frames. intro F.
  rewrite (sahlqvist_frame_classes (fun ψ => ψ = box_T_schema)
    (fun ψ H => eq_ind_r sahlqvist box_T_schema_sahlqvist H)).
  split.
  - intro H. exact (proj1 (box_T_correspondence F 0)
      (H box_T_schema eq_refl)).
  - intros H ψ ->. apply (proj2 (box_T_correspondence F 0)). exact H.
Qed.
