From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import sahlqvist_syntax first_order sahlqvist_compiler.

(** * The frame class defined by a set of Sahlqvist axioms

    The correspondence theorem extends from one axiom to a family
    [Lambda]. We show that validating every axiom and satisfying every
    compiled correspondent define the same class of frames whenever all
    members of [Lambda] are CK-Sahlqvist formulas. *)

Definition modal_axiom_frames (Lambda : form -> Prop) (F : frame) : Prop :=
  forall φ, Lambda φ -> fvalid F φ.

(* The class is expressed using the actual output of the verified
   compiler, so no additional choice of correspondents is needed. *)

Definition first_order_axiom_frames (Lambda : form -> Prop) (F : frame) : Prop :=
  forall φ α, Lambda φ -> compile_correspondent φ = Some α ->
    frame_satisfies F α.

Theorem sahlqvist_frame_classes (Lambda : form -> Prop) :
  (forall φ, Lambda φ -> sahlqvist φ) ->
  forall F, first_order_axiom_frames Lambda F <-> modal_axiom_frames Lambda F.
Proof.
  intros Hsahl F. split.
  - intros Hfo φ Hφ.
    destruct (compile_correspondent_complete φ (Hsahl φ Hφ)) as [α Hcompile].
    apply (proj1 (compile_correspondent_frame_correct φ α Hcompile F)).
    exact (Hfo φ α Hφ Hcompile).
  - intros Hmodal φ α Hφ Hcompile.
    apply (proj2 (compile_correspondent_frame_correct φ α Hcompile F)).
    exact (Hmodal φ Hφ).
Qed.

(** * Transferring local consequence

    Completeness can now be stated using either description of the
    frame class. The general reason is that classes containing exactly
    the same frames induce the same local consequence relation. *)

Lemma consequence_same_frames (C D : frame -> Prop)
    (Gamma : form -> Prop) (φ : form) :
  (forall F, C F <-> D F) ->
  (loc_conseq C Gamma φ <-> loc_conseq D Gamma φ).
Proof.
  intros Hclasses. split; intros H M HM w Hw.
  - apply (H M); [apply (proj2 (Hclasses _)); exact HM | exact Hw].
  - apply (H M); [apply (proj1 (Hclasses _)); exact HM | exact Hw].
Qed.
