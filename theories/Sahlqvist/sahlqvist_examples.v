From Stdlib Require Import List.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import
  sahlqvist_syntax sahlqvist_semantics minimum_valuation.

Import ListNotations.

(** * The minimum valuation for one boxed atom

    These examples derive frame conditions directly from minimum
    valuations. For a branch consisting of one boxed atom, its letter
    holds at the exploding world and at the endpoints of the corresponding
    box paths. *)

Lemma minimum_single_atom (F : frame) (w z : @nodes F) (n p : nat) :
  vholds (minimum_valuation F w [(n, p)]) z p <->
  z = @expl F \/ box_path F n w z.
Proof.
  change (minimum_holds F w [(n, p)] z p <->
    z = @expl F \/ box_path F n w z).
  unfold minimum_holds. split.
  - intros [He | [k [[Hpair | Hfalse] Hpath]]].
    + left. exact He.
    + inversion Hpair. right. exact Hpath.
    + contradiction.
  - intros [He | Hpath].
    + left. exact He.
    + right. exists n. split; [left; reflexivity | exact Hpath].
Qed.

(** * Bottom and top as antecedents

    The normal form of [⊥] has no branches, so the minimum-valuation test
    has no cases to check. The normal form of [⊤] has one empty branch,
    whose least valuation makes each letter true only at the exploding
    world. *)

Example bottom_antecedent_valid (F : frame) (ψ : form) :
  positive ψ -> fvalid F (⊥ → ψ).
Proof.
  intro Hpositive.
  apply (proj2 (sahlqvist_fvalid_minimum F AntBot ψ Hpositive)).
  intros w b Hb. inversion Hb.
Qed.

Example top_antecedent_minimum (F : frame) (ψ : form) :
  positive ψ ->
  (fvalid F (⊤ → ψ) <->
    forall w, forces (vmodel (minimum_valuation F w [])) w ψ).
Proof.
  intro Hpositive.
  change (fvalid F (antecedent_form AntTop → ψ) <->
    forall w, forces (vmodel (minimum_valuation F w [])) w ψ).
  rewrite (sahlqvist_fvalid_minimum F AntTop ψ Hpositive).
  cbn [antecedent_dnf]. split.
  - intros H w. apply H. left. reflexivity.
  - intros H w b [Hb | Hb]; [subst b; apply H | contradiction].
Qed.

(** * Correspondents of box T and seriality

    Both schemes have antecedent [□ p]. For [□ p → p], testing the
    consequent requires each non-exploding world to have a box path of
    length one back to itself. For [□ p → ◊ p], it requires every world
    to have a modal successor. *)

Theorem box_T_correspondence (F : frame) (p : nat) :
  fvalid F (□ # p → # p) <->
  forall w : @nodes F, w = @expl F \/
    exists y z, @ireachable F w y /\ @mreachable F y z /\ @ireachable F z w.
Proof.
  change (fvalid F (iter_box 1 (# p) → # p) <->
    forall w : @nodes F, w = @expl F \/
      exists y z, @ireachable F w y /\ @mreachable F y z /\ @ireachable F z w).
  rewrite (boxed_atom_fvalid_minimum F 1 p (# p) (PosVar p)).
  split; intros H w.
  - exact (proj1 (minimum_single_atom F w w 1 p) (H w)).
  - exact (proj2 (minimum_single_atom F w w 1 p) (H w)).
Qed.

Theorem seriality_correspondence (F : frame) (p : nat) :
  fvalid F (□ # p → ◊ # p) <->
  forall w : @nodes F, exists z, @mreachable F w z.
Proof.
  change (fvalid F (iter_box 1 (# p) → ◊ # p) <->
    forall w : @nodes F, exists z, @mreachable F w z).
  rewrite (boxed_atom_fvalid_minimum F 1 p (◊ # p) (PosDiam _ (PosVar p))).
  split.
  - intros H w. destruct (H w w (@ireach_refl F w)) as [z [Hwz _]].
    exists z. exact Hwz.
  - intros H w y Hwy. destruct (H y) as [z Hyz].
    exists z. split; [exact Hyz |].
    apply (proj2 (minimum_single_atom F w z 1 p)).
    right. exists y, z. split; [exact Hwy |].
    split; [exact Hyz | apply ireach_refl].
Qed.
