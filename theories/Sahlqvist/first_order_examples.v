From Stdlib Require Import List.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import
  sahlqvist_syntax sahlqvist_semantics minimum_valuation
  first_order first_order_minimum first_order_correspondence sahlqvist_compiler.
From Sahlqvist Require Import sahlqvist_examples.

Import ListNotations.

(** * Computing the correspondents of box T and seriality

    We evaluate the first-order formulas returned by [correspondent] for
    [□ p → p] and [□ p → ◊ p]. In each case the generated formula defines
    the frame condition obtained from the minimum valuation. *)

Definition generated_box_T (p : nat) : fo_formula :=
  correspondent (AntAtom 1 p) (# p).

Theorem generated_box_T_correct (F : frame) (p : nat) :
  frame_satisfies F (generated_box_T p) <->
  forall w : @nodes F, w = @expl F \/
    exists y z, @ireachable F w y /\ @mreachable F y z /\ @ireachable F z w.
Proof.
  unfold generated_box_T, frame_satisfies.
  rewrite (correspondent_correct F (AntAtom 1 p) (# p) (PosVar p)).
  apply box_T_correspondence.
Qed.

Definition generated_seriality (p : nat) : fo_formula :=
  correspondent (AntAtom 1 p) (◊ # p).

Example seriality_compiler_output (p : nat) :
  compile_correspondent (□ # p → ◊ # p) =
    Some (generated_seriality p).
Proof.
  exact (compile_correspondent_parsed (AntAtom 1 p) (◊ # p)
    (PosDiam _ (PosVar p))).
Qed.

Theorem generated_seriality_correct (F : frame) (p : nat) :
  frame_satisfies F (generated_seriality p) <->
  forall w : @nodes F, exists z, @mreachable F w z.
Proof.
  unfold generated_seriality, frame_satisfies.
  rewrite (correspondent_correct F (AntAtom 1 p)
    (◊ # p) (PosDiam _ (PosVar p))).
  apply seriality_correspondence.
Qed.

(** * Disjunctive and empty antecedents

    The two branches of [(p ∨ q) → p] give separate obligations. On the
    second branch the least valuation makes [p] true only at the exploding
    world, so the generated condition requires every world to be exploding. *)

Definition branching_antecedent : antecedent :=
  AntOr (AntAtom 0 0) (AntAtom 0 1).

Definition generated_branching : fo_formula :=
  correspondent branching_antecedent (# 0).

Theorem generated_branching_correct (F : frame) :
  frame_satisfies F generated_branching <->
  forall w : @nodes F, w = @expl F.
Proof.
  unfold generated_branching, frame_satisfies, correspondent.
  cbn [branching_antecedent antecedent_dnf branch_correspondents
    minimum_translation minimum_atom minimum_paths path_formula
    fo_eval term_eval fo_push].
  split.
  - intros H w. destruct (H w) as [_ [[He | Hfalse] _]].
    + exact He.
    + contradiction.
  - intros H w. split.
    + left. apply H.
    + split; [left; apply H | exact I].
Qed.

Corollary branching_validity (F : frame) :
  fvalid F (# 0 ∨ # 1 → # 0) <->
  forall w : @nodes F, w = @expl F.
Proof.
  rewrite <- generated_branching_correct.
  unfold generated_branching, frame_satisfies.
  symmetry.
  exact (correspondent_correct F branching_antecedent (# 0)
    (PosVar 0) (fun _ _ => False) (fun _ => @expl F)).
Qed.

(** An empty DNF contributes the empty conjunction, even if the discarded
    consequent contains modal operators. *)

Example bottom_correspondent_computes (ψ : form) :
  correspondent AntBot ψ = FOAll FOTrue.
Proof.
  reflexivity.
Qed.

(** * A consequent with nested modalities

    In [p → □ ◊ p], translating the two modalities introduces four world
    quantifiers. The minimum valuation for [p] is still determined at the
    original world. The resulting condition requires the final witness to
    be exploding or to lie above that original world. *)

Definition generated_box_diamond : fo_formula :=
  correspondent (AntAtom 0 0) (□ ◊ # 0).

Theorem generated_box_diamond_correct (F : frame) :
  frame_satisfies F generated_box_diamond <->
  forall x y : @nodes F, @ireachable F x y ->
    forall z, @mreachable F y z ->
      forall u, @ireachable F z u ->
        exists v, @mreachable F u v /\ (v = @expl F \/ @ireachable F x v).
Proof.
  unfold generated_box_diamond, frame_satisfies, correspondent.
  cbn [antecedent_dnf branch_correspondents minimum_translation
    minimum_atom minimum_paths path_formula term_shift
    fo_eval term_eval fo_push].
  split.
  - intros H x y Hxy z Hyz u Hzu.
    destruct (proj1 (H x) y Hxy z Hyz u Hzu)
      as [v [Huv [He | [Hxv | Hfalse]]]].
    + exists v. split; [exact Huv | left; exact He].
    + exists v. split; [exact Huv | right; exact Hxv].
    + contradiction.
  - intros H x. split.
    + intros y Hxy z Hyz u Hzu.
      destruct (H x y Hxy z Hyz u Hzu) as [v [Huv [He | Hxv]]].
      * exists v. split; [exact Huv | left; exact He].
      * exists v. split; [exact Huv | right; left; exact Hxv].
    + exact I.
Qed.
