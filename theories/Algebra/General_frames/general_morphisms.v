(** * Bounded morphisms of general frames

    A general frame restricts the sets available to valuations. Requiring
    their inverse images to be admissible lets a bounded morphism act on the
    admissible-set algebras and pull back valuations. This yields both
    [gbm_algebra_hom] and preservation of validity under surjective maps. *)

From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra.
From Algebra.General_frames Require Import general_frames frame_morphisms.

(** ** Admissibility under inverse image

    The extra field says that if [U] is admissible in the target, its
    inverse image is admissible in the source. This condition is stable
    under composition, since the inverse image of a composite is obtained
    by taking successive inverse images. *)

Record general_bounded_morphism {F G : frame}
    (GF : general_frame F) (GG : general_frame G) := {
  gbm_bounded : bounded_morphism F G;
  gbm_admissible : forall U, admissible GG U ->
    admissible GF (fun x => U (bm_map gbm_bounded x))
}.

Arguments gbm_bounded {F G GF GG} _.
Arguments gbm_admissible {F G GF GG} _ _ _.

Definition gbm_map {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) := bm_map (gbm_bounded f).

Definition gbm_identity {F} (GF : general_frame F) :
    general_bounded_morphism GF GF.
Proof.
  refine {| gbm_bounded := bm_identity F |}.
  intros U HU. exact HU.
Defined.

Definition gbm_compose {F G H}
    {GF : general_frame F} {GG : general_frame G} {GH : general_frame H}
    (g : general_bounded_morphism GG GH)
    (f : general_bounded_morphism GF GG) : general_bounded_morphism GF GH.
Proof.
  refine {| gbm_bounded := bm_compose (gbm_bounded g) (gbm_bounded f) |}.
  intros U HU. exact (gbm_admissible f _ (gbm_admissible g U HU)).
Defined.

Lemma gbm_compose_identity_left {F G}
    {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) x :
  gbm_map (gbm_compose (gbm_identity GG) f) x = gbm_map f x.
Proof. reflexivity. Qed.

Lemma gbm_compose_identity_right {F G}
    {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) x :
  gbm_map (gbm_compose f (gbm_identity GF)) x = gbm_map f x.
Proof. reflexivity. Qed.

Lemma gbm_compose_associative {F G H K}
    {GF : general_frame F} {GG : general_frame G}
    {GH : general_frame H} {GK : general_frame K}
    (h : general_bounded_morphism GH GK)
    (g : general_bounded_morphism GG GH)
    (f : general_bounded_morphism GF GG) x :
  gbm_map (gbm_compose h (gbm_compose g f)) x =
  gbm_map (gbm_compose (gbm_compose h g) f) x.
Proof. reflexivity. Qed.

(** ** Inverse image on the admissible-set algebras

    Membership in the inverse image at [x] is membership in the original
    set at the image of [x]. This gives the lattice operations pointwise.
    Implication also uses the order clauses, and box and diamond use both
    the order and the modal clauses of the bounded morphism. *)

Definition gbm_preimage {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG)
    (U : admissible_set GG) : admissible_set GF :=
  exist _ (fun x => aset_holds U (gbm_map f x))
    (gbm_admissible f _ (aset_admissible U)).

Lemma gbm_preimage_top {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) :
  gbm_preimage f (aset_top GG) = aset_top GF.
Proof. apply admissible_set_ext. intro x. reflexivity. Qed.

Lemma gbm_preimage_bot {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) :
  gbm_preimage f (aset_bot GG) = aset_bot GF.
Proof. apply admissible_set_ext. intro x. apply bm_expl. Qed.

Lemma gbm_preimage_meet {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) (U V : admissible_set GG) :
  gbm_preimage f (aset_meet U V) =
    aset_meet (gbm_preimage f U) (gbm_preimage f V).
Proof. apply admissible_set_ext. intro x. reflexivity. Qed.

Lemma gbm_preimage_join {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) (U V : admissible_set GG) :
  gbm_preimage f (aset_join U V) =
    aset_join (gbm_preimage f U) (gbm_preimage f V).
Proof. apply admissible_set_ext. intro x. reflexivity. Qed.

Lemma gbm_preimage_imp {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) (U V : admissible_set GG) :
  gbm_preimage f (aset_imp U V) =
    aset_imp (gbm_preimage f U) (gbm_preimage f V).
Proof.
  apply admissible_set_ext. intro x.
  change ((forall y, @ireachable G (gbm_map f x) y -> aset_holds U y -> aset_holds V y) <->
    forall y, @ireachable F x y -> aset_holds U (gbm_map f y) -> aset_holds V (gbm_map f y)).
  split.
  - intros H y Hxy Hy. exact (H _ (bm_order_forth (gbm_bounded f) x y Hxy) Hy).
  - intros H z Hxz Hz.
    destruct (bm_order_back (gbm_bounded f) x z Hxz) as [y [Hxy Hy]].
    subst z. exact (H y Hxy Hz).
Qed.

Lemma gbm_preimage_box {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) (U : admissible_set GG) :
  gbm_preimage f (aset_box U) = aset_box (gbm_preimage f U).
Proof.
  apply admissible_set_ext. intro x.
  change ((forall y, @ireachable G (gbm_map f x) y ->
    forall z, @mreachable G y z -> aset_holds U z) <->
    forall y, @ireachable F x y -> forall z, @mreachable F y z -> aset_holds U (gbm_map f z)).
  split.
  - intros H y Hxy z Hyz.
    exact (H _ (bm_order_forth (gbm_bounded f) x y Hxy)
      _ (bm_modal_forth (gbm_bounded f) y z Hyz)).
  - intros H y Hxy z Hyz.
    destruct (bm_order_back (gbm_bounded f) x y Hxy) as [u [Hxu Hu]]. subst y.
    destruct (bm_modal_back (gbm_bounded f) u z Hyz) as [v [Huv Hv]]. subst z.
    exact (H u Hxu v Huv).
Qed.

Lemma gbm_preimage_diamond {F G} {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) (U : admissible_set GG) :
  gbm_preimage f (aset_diamond U) = aset_diamond (gbm_preimage f U).
Proof.
  apply admissible_set_ext. intro x.
  change ((forall y, @ireachable G (gbm_map f x) y ->
    exists z, @mreachable G y z /\ aset_holds U z) <->
    forall y, @ireachable F x y -> exists z, @mreachable F y z /\ aset_holds U (gbm_map f z)).
  split.
  - intros H y Hxy.
    destruct (H _ (bm_order_forth (gbm_bounded f) x y Hxy)) as [z [Hyz Hz]].
    destruct (bm_modal_back (gbm_bounded f) y z Hyz) as [v [Hyv Hv]]. subst z.
    exists v. auto.
  - intros H y Hxy.
    destruct (bm_order_back (gbm_bounded f) x y Hxy) as [u [Hxu Hu]]. subst y.
    destruct (H u Hxu) as [v [Huv Hv]]. exists (gbm_map f v). split.
    + exact (bm_modal_forth (gbm_bounded f) u v Huv).
    + exact Hv.
Qed.

(** The inverse-image construction is Lemma 3.16 of de Groot, Shillito
    and Clouston's {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}.
    Here we follow the formulation in the mechanisation companion
    [CK-Sahlqvist-mechanised.tex] (label [lem:gbm-to-homom]), which
    explicitly requires inverse images of admissible sets to be admissible. *)

Definition gbm_algebra_hom {F G}
    {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) :
    alg_hom (general_algebra GG) (general_algebra GF) :=
  @Build_alg_hom (general_algebra GG) (general_algebra GF)
    (gbm_preimage f) (gbm_preimage_top f) (gbm_preimage_bot f)
    (gbm_preimage_meet f) (gbm_preimage_join f) (gbm_preimage_imp f)
    (gbm_preimage_box f) (gbm_preimage_diamond f).

(** Contravariant functor laws at the underlying-map level. *)

Lemma gbm_preimage_identity {F} (GF : general_frame F) (U : admissible_set GF) :
  gbm_preimage (gbm_identity GF) U = U.
Proof. apply admissible_set_ext. intro x. reflexivity. Qed.

Lemma gbm_preimage_compose {F G H}
    {GF : general_frame F} {GG : general_frame G} {GH : general_frame H}
    (g : general_bounded_morphism GG GH)
    (f : general_bounded_morphism GF GG) (U : admissible_set GH) :
  gbm_preimage (gbm_compose g f) U = gbm_preimage f (gbm_preimage g U).
Proof. apply admissible_set_ext. intro x. reflexivity. Qed.

Theorem gbm_preimage_injective {F G}
    {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) :
  bm_surjective (gbm_bounded f) ->
  forall U V, gbm_preimage f U = gbm_preimage f V -> U = V.
Proof.
  intros Hsurj U V H. apply admissible_set_ext. intro y.
  destruct (Hsurj y) as [x Hxy]. subst y.
  change (aset_holds (gbm_preimage f U) x <-> aset_holds (gbm_preimage f V) x).
  rewrite H. reflexivity.
Qed.

(** ** Pulling back a valuation

    Taking the inverse image of each variable's value produces an
    admissible valuation on the source. The truth theorem for the underlying
    bounded morphism applies. If every target world has a preimage, validity
    on the source thus entails validity on the target. *)

Definition gbm_pullback_valuation {F G}
    {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) (V : general_valuation GG) :
    general_valuation GF := fun p => gbm_preimage f (V p).

Theorem gbm_pullback_truth {F G}
    {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG) (V : general_valuation GG)
    (φ : form) (x : @nodes F) :
  forces (general_model (gbm_pullback_valuation f V)) x φ <->
  forces (general_model V) (gbm_map f x) φ.
Proof.
  apply (@bounded_morphism_truth
    (general_model (gbm_pullback_valuation f V)) (general_model V) (gbm_bounded f)).
  intros y p. reflexivity.
Qed.

Theorem gbm_surjective_preserves_validity {F G}
    {GF : general_frame F} {GG : general_frame G}
    (f : general_bounded_morphism GF GG)
    (Hsurj : bm_surjective (gbm_bounded f)) (φ : form) :
  general_valid GF φ -> general_valid GG φ.
Proof.
  intros H V y. destruct (Hsurj y) as [x Hxy]. subst y.
  apply (proj1 (gbm_pullback_truth f V φ x)).
  exact (H (gbm_pullback_valuation f V) x).
Qed.

(** Unlike full complex algebras, injectivity of the underlying map alone
    does not ensure that every source-admissible set extends to a
    target-admissible set.  No surjectivity assertion for [gbm_preimage]
    is made without such an additional admissibility hypothesis. *)

Print Assumptions gbm_algebra_hom.
Print Assumptions gbm_preimage_identity.
Print Assumptions gbm_preimage_compose.
Print Assumptions gbm_preimage_injective.
Print Assumptions gbm_pullback_truth.
Print Assumptions gbm_surjective_preserves_validity.
