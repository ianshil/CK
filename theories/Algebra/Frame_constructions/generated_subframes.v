(** * Generated subframes

    The inclusion of an induced subframe is a bounded morphism exactly
    when its worlds form a generated subset. This characterisation gives
    two consequences for frame classes. Bounded morphisms have generated
    images, and validity passes to generated subframes.

    Lemmas 2.21 and 2.22 are from Section 2.3 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Stdlib Require Import Logic.PropExtensionality.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import frame_morphisms.

(** ** Restricting a frame to a subset of worlds

    A generated subset contains explosion and includes every intuitionistic
    and modal successor of each of its members. The construction works for
    an arbitrary intuitionistic preorder. *)

Definition generated_subset (F : frame) (U : @nodes F -> Prop) : Prop :=
  U (@expl F) /\
  (forall x y, U x -> @ireachable F x y -> U y) /\
  (forall x y, U x -> @mreachable F x y -> U y).

Lemma subframe_node_ext {F : frame} {U : @nodes F -> Prop}
    (x y : {z : @nodes F | U z}) :
  proj1_sig x = proj1_sig y -> x = y.
Proof.
  destruct x as [x Hx], y as [y Hy]; cbn. intro H; subst y.
  f_equal. apply PropExtensionality.proof_irrelevance.
Qed.

(** Restricting the relations to any subset containing explosion gives
    an induced frame.  Its inclusion is bounded precisely when the subset
    is generated, as proved below. *)

Definition induced_subframe (F : frame) (U : @nodes F -> Prop)
    (He : U (@expl F)) : frame.
Proof.
  refine {| nodes := {x : @nodes F | U x};
    expl := exist _ (@expl F) He;
    ireachable := fun x y => @ireachable F (proj1_sig x) (proj1_sig y);
    mreachable := fun x y => @mreachable F (proj1_sig x) (proj1_sig y) |}.
  - intro x. apply ireach_refl.
  - intros x y z Hxy Hyz. eapply ireach_tran; eassumption.
  - intros x Hx. apply subframe_node_ext. apply ireach_expl. exact Hx.
  - intro x. split.
    + intro Hx. apply subframe_node_ext. apply mreach_expl. exact Hx.
    + intro Hx. subst x. apply mreach_expl. reflexivity.
Defined.

Definition generated_subframe (F : frame) (U : @nodes F -> Prop)
    (HU : generated_subset F U) : frame :=
  induced_subframe F U (proj1 HU).

(** ** The inclusion as a bounded morphism

    The forth clauses follow from the restricted relations. For the two
    back clauses, closure of the subset puts each ambient successor in the
    subframe. The inclusion then lifts the step to this same world. *)

Definition generated_inclusion (F : frame) (U : @nodes F -> Prop)
    (HU : generated_subset F U) :
    bounded_morphism (generated_subframe F U HU) F.
Proof.
  refine (@Build_bounded_morphism (generated_subframe F U HU) F
    (@proj1_sig _ U) _ _ _ _ _).
  - intro x. split.
    + intro Hx. apply subframe_node_ext. exact Hx.
    + intro Hx. subst x. reflexivity.
  - intros x y Hxy. exact Hxy.
  - intros x z Hxz.
    exists (exist U z ((proj1 (proj2 HU)) (proj1_sig x) z (proj2_sig x) Hxz)).
    split; [exact Hxz | reflexivity].
  - intros x y Hxy. exact Hxy.
  - intros x z Hxz.
    exists (exist U z ((proj2 (proj2 HU)) (proj1_sig x) z (proj2_sig x) Hxz)).
    split; [exact Hxz | reflexivity].
Defined.

Theorem generated_inclusion_injective (F : frame) (U : @nodes F -> Prop)
    (HU : generated_subset F U) : bm_injective (generated_inclusion F U HU).
Proof.
  intros x y Hxy. apply subframe_node_ext. exact Hxy.
Qed.

(** Lemma 2.21: for an induced subframe, generation is equivalent to
    its inclusion being an injective bounded morphism. *)

Theorem generated_subset_iff_bounded_inclusion (F : frame)
    (U : @nodes F -> Prop) (He : U (@expl F)) :
  generated_subset F U <->
  exists f : bounded_morphism (induced_subframe F U He) F,
    bm_injective f /\ forall x, bm_map f x = proj1_sig x.
Proof.
  split.
  - intro HU.
    assert (He = proj1 HU) by apply PropExtensionality.proof_irrelevance.
    subst He. exists (generated_inclusion F U HU). split.
    + apply generated_inclusion_injective.
    + intro x. reflexivity.
  - intros [f [Hinj Hmap]]. split; [exact He |]. split.
    + intros x y Hx Hxy.
      destruct (bm_order_back f (exist U x Hx) y) as [z [Hxz Hz]].
      * rewrite Hmap. exact Hxy.
      * rewrite Hmap in Hz. rewrite <- Hz. exact (proj2_sig z).
    + intros x y Hx Hxy.
      destruct (bm_modal_back f (exist U x Hx) y) as [z [Hxz Hz]].
      * rewrite Hmap. exact Hxy.
      * rewrite Hmap in Hz. rewrite <- Hz. exact (proj2_sig z).
Qed.

(** ** Images and validity

    The same back clauses show that the image of any bounded morphism
    contains every successor of every image world. For a generated
    inclusion, injectivity lets us apply reflection of validity along
    bounded embeddings. *)

Theorem bounded_morphism_image_generated {F G : frame}
    (f : bounded_morphism F G) :
  generated_subset G (fun y => exists x, bm_map f x = y).
Proof.
  split.
  - exists (@expl F). apply (proj2 (bm_expl f (@expl F))). reflexivity.
  - split.
    + intros x y [z Hz] Hxy. subst x.
      destruct (bm_order_back f z y Hxy) as [w [Hzw Hw]]. exists w. exact Hw.
    + intros x y [z Hz] Hxy. subst x.
      destruct (bm_modal_back f z y Hxy) as [w [Hzw Hw]]. exists w. exact Hw.
Qed.

(** Lemma 2.22(1) applied to the inclusion of a generated subframe. *)

Theorem generated_subframe_validity (F : frame) (U : @nodes F -> Prop)
    (HU : generated_subset F U) (φ : form) :
  fvalid F φ -> fvalid (generated_subframe F U HU) φ.
Proof.
  apply (bm_injective_reflects_validity (generated_inclusion F U HU)
    (generated_inclusion_injective F U HU)).
Qed.

Print Assumptions generated_subset_iff_bounded_inclusion.
Print Assumptions generated_subframe_validity.
