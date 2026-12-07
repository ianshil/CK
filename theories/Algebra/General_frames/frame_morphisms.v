(** * Bounded morphisms of CK-frames

    A bounded morphism relates forcing at a world to forcing at its image.
    This gives two ways to transport frame validity, along a bounded
    embedding and onto a bounded morphic image. Inverse image also gives a
    homomorphism between the complex algebras in the opposite direction.

    All numbered references in this file are to Section 2.3 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra.
From Algebra.General_frames Require Import general_frames.

(** ** Forth and back for both relations

    Definition 2.14 of de Groot, Shillito and Clouston requires a bounded
    morphism to preserve and reflect the exploding world. Each relation
    has a forth clause carrying steps into the target and a back clause
    lifting steps from an image world. *)

Record bounded_morphism (F G : frame) := {
  bm_map : @nodes F -> @nodes G;
  bm_expl : forall x, bm_map x = @expl G <-> x = @expl F;
  bm_order_forth : forall x y,
    @ireachable F x y -> @ireachable G (bm_map x) (bm_map y);
  bm_order_back : forall x z,
    @ireachable G (bm_map x) z ->
    exists y, @ireachable F x y /\ bm_map y = z;
  bm_modal_forth : forall x y,
    @mreachable F x y -> @mreachable G (bm_map x) (bm_map y);
  bm_modal_back : forall x z,
    @mreachable G (bm_map x) z ->
    exists y, @mreachable F x y /\ bm_map y = z
}.

Arguments bm_map {F G} _ _.
Arguments bm_expl {F G} _ _.
Arguments bm_order_forth {F G} _ _ _ _.
Arguments bm_order_back {F G} _ _ _ _.
Arguments bm_modal_forth {F G} _ _ _ _.
Arguments bm_modal_back {F G} _ _ _ _.

Definition bm_injective {F G} (f : bounded_morphism F G) : Prop :=
  forall x y, bm_map f x = bm_map f y -> x = y.
Definition bm_surjective {F G} (f : bounded_morphism F G) : Prop :=
  forall y, exists x, bm_map f x = y.

Lemma bm_expl_forth {F G} (f : bounded_morphism F G) :
  bm_map f (@expl F) = @expl G.
Proof. apply (proj2 (bm_expl f _)). reflexivity. Qed.

Lemma bm_order_reflect {F G} (f : bounded_morphism F G) :
  bm_injective f -> forall x y,
    @ireachable G (bm_map f x) (bm_map f y) -> @ireachable F x y.
Proof.
  intros Hinj x y H. destruct (bm_order_back f x _ H) as [z [Hx Hz]].
  apply Hinj in Hz. subst z. exact Hx.
Qed.

Lemma bm_modal_reflect {F G} (f : bounded_morphism F G) :
  bm_injective f -> forall x y,
    @mreachable G (bm_map f x) (bm_map f y) -> @mreachable F x y.
Proof.
  intros Hinj x y H. destruct (bm_modal_back f x _ H) as [z [Hx Hz]].
  apply Hinj in Hz. subst z. exact Hx.
Qed.

Definition bm_identity (F : frame) : bounded_morphism F F.
Proof.
  refine {| bm_map := fun x => x |}; try (intros; assumption).
  - intro x. reflexivity.
  - intros x z H. exists z. auto.
  - intros x z H. exists z. auto.
Defined.

Definition bm_compose {F G H} (g : bounded_morphism G H)
    (f : bounded_morphism F G) : bounded_morphism F H.
Proof.
  refine {| bm_map := fun x => bm_map g (bm_map f x) |}.
  - intro x. rewrite (bm_expl g), (bm_expl f). reflexivity.
  - intros x y Hxy. apply bm_order_forth, bm_order_forth. exact Hxy.
  - intros x z Hxz.
    destruct (bm_order_back g _ _ Hxz) as [y [Hxy Hy]].
    destruct (bm_order_back f _ _ Hxy) as [u [Hxu Hu]].
    exists u. split; [exact Hxu | now rewrite Hu].
  - intros x y Hxy. apply bm_modal_forth, bm_modal_forth. exact Hxy.
  - intros x z Hxz.
    destruct (bm_modal_back g _ _ Hxz) as [y [Hxy Hy]].
    destruct (bm_modal_back f _ _ Hxy) as [u [Hxu Hu]].
    exists u. split; [exact Hxu | now rewrite Hu].
Defined.

(** ** Truth at a world and its image

    Proposition 2.16 lifts agreement on atoms to agreement on every
    formula. In the modal cases the proof follows an intuitionistic step
    and then a modal step, using the corresponding forth or back clause
    each time. *)

Theorem bounded_morphism_truth {M N : model}
    (f : bounded_morphism (@fra M) (@fra N))
    (Hat : forall x p, @val M x p <-> @val N (bm_map f x) p)
    (φ : form) : forall x,
  forces M x φ <-> forces N (bm_map f x) φ.
Proof.
  induction φ; intro x; cbn [forces].
  - apply Hat.
  - symmetry. apply bm_expl.
  - rewrite IHφ1, IHφ2. reflexivity.
  - rewrite IHφ1, IHφ2. reflexivity.
  - split.
    + intros H z Hxz Hz.
      destruct (bm_order_back f x z Hxz) as [y [Hxy Hy]]. subst z.
      apply (proj1 (IHφ2 y)). apply (H y Hxy).
      apply (proj2 (IHφ1 y)). exact Hz.
    + intros H y Hxy Hy. apply (proj2 (IHφ2 y)).
      apply (H _ (bm_order_forth f x y Hxy)).
      apply (proj1 (IHφ1 y)). exact Hy.
  - split.
    + intros H z Hxz u Hzu.
      destruct (bm_order_back f x z Hxz) as [y [Hxy Hy]]. subst z.
      destruct (bm_modal_back f y u Hzu) as [v [Hyv Hv]]. subst u.
      apply (proj1 (IHφ v)). exact (H y Hxy v Hyv).
    + intros H y Hxy z Hyz. apply (proj2 (IHφ z)).
      exact (H _ (bm_order_forth f x y Hxy) _ (bm_modal_forth f y z Hyz)).
  - split.
    + intros H z Hxz.
      destruct (bm_order_back f x z Hxz) as [y [Hxy Hy]]. subst z.
      destruct (H y Hxy) as [v [Hyv Hv]]. exists (bm_map f v). split.
      * exact (bm_modal_forth f y v Hyv).
      * apply (proj1 (IHφ v)). exact Hv.
    + intros H y Hxy.
      destruct (H _ (bm_order_forth f x y Hxy)) as [v [Hyv Hv]].
      destruct (bm_modal_back f y v Hyv) as [z [Hyz Hz]]. subst v.
      exists z. split; [exact Hyz |]. apply (proj2 (IHφ z)). exact Hv.
Qed.

(** ** Transporting valuations and validity

    Pulling a target valuation back along the map gives matching atomic
    truth immediately. For an injective map we can also start with a source
    valuation and extend it to the target using direct images. *)

Definition bm_pullback_model {F} (N : model)
    (f : bounded_morphism F (@fra N)) : model.
Proof.
  refine {| fra := F; val := fun x p => @val N (bm_map f x) p |}.
  - intros x y Hxy p Hx. exact (@persist N _ _ (bm_order_forth f x y Hxy) p Hx).
  - intro p. rewrite bm_expl_forth. apply val_expl.
Defined.

Lemma bm_pullback_truth {F} (N : model)
    (f : bounded_morphism F (@fra N)) (φ : form) (x : @nodes F) :
  forces (bm_pullback_model N f) x φ <-> forces N (bm_map f x) φ.
Proof. apply (@bounded_morphism_truth (bm_pullback_model N f) N f).
  intros y p. reflexivity. Qed.

(** Direct images of upsets are upsets because of order-back.  This
    explicitly supplies the valuations needed for embeddings, without
    any simultaneous choice of preimages. *)

Definition bm_pushforward_model {G} (M : model)
    (f : bounded_morphism (@fra M) G) : model.
Proof.
  refine {| fra := G;
    val := fun y p => exists x, @val M x p /\ bm_map f x = y |}.
  - intros y z Hyz p [x [Hx Hxy]]. subst y.
    destruct (bm_order_back f x z Hyz) as [u [Hxu Hu]].
    exists u. split; [exact (@persist M x u Hxu p Hx) | exact Hu].
  - intro p. exists (@expl (@fra M)). split.
    + apply val_expl.
    + apply bm_expl_forth.
Defined.

Lemma bm_pushforward_truth {G} (M : model)
    (f : bounded_morphism (@fra M) G) (Hinj : bm_injective f)
    (φ : form) (x : @nodes (@fra M)) :
  forces M x φ <-> forces (bm_pushforward_model M f) (bm_map f x) φ.
Proof.
  apply (@bounded_morphism_truth M (bm_pushforward_model M f) f).
  intros y p. cbn. split.
  - intro Hy. exists y. auto.
  - intros [z [Hz Hzy]]. apply Hinj in Hzy. now subst z.
Qed.

(** Lemma 2.22: validity reflects along embeddings and passes to bounded
    morphic images.  These semantic proofs use no extensionality or choice. *)

Theorem bm_injective_reflects_validity {F G} (f : bounded_morphism F G)
    (Hinj : bm_injective f) (φ : form) :
  fvalid G φ -> fvalid F φ.
Proof.
  intros H M HM x. subst F.
  apply (proj2 (bm_pushforward_truth M f Hinj φ x)).
  exact (H (bm_pushforward_model M f) eq_refl (bm_map f x)).
Qed.

Theorem bm_surjective_preserves_validity {F G} (f : bounded_morphism F G)
    (Hsurj : bm_surjective f) (φ : form) :
  fvalid F φ -> fvalid G φ.
Proof.
  intros H N HN y. subst G. destruct (Hsurj y) as [x Hxy]. subst y.
  apply (proj1 (bm_pullback_truth N f φ x)).
  exact (H (bm_pullback_model N f) eq_refl x).
Qed.

(** ** The homomorphism between complex algebras

    Inverse image sends an upset containing explosion in the target to one
    in the source. It commutes with all CK operations by the same forth and
    back reasoning as the truth lemma. These properties give the algebra
    homomorphism of Lemma 2.15. *)

Definition bm_preimage {F G} (f : bounded_morphism F G)
    (U : alg_carrier (complex_algebra G)) : alg_carrier (complex_algebra F).
Proof.
  refine (exist _ (fun x => aset_holds U (bm_map f x)) _). split.
  - intros x y Hxy Hx.
    exact (proj1 (aset_admissible U) _ _ (bm_order_forth f x y Hxy) Hx).
  - rewrite bm_expl_forth. exact (proj2 (aset_admissible U)).
Defined.

Lemma bm_preimage_top {F G} (f : bounded_morphism F G) :
  bm_preimage f alg_top = alg_top.
Proof. apply admissible_set_ext. intro x. reflexivity. Qed.

Lemma bm_preimage_bot {F G} (f : bounded_morphism F G) :
  bm_preimage f alg_bot = alg_bot.
Proof. apply admissible_set_ext. intro x. apply bm_expl. Qed.

Lemma bm_preimage_meet {F G} (f : bounded_morphism F G) (U V : alg_carrier (complex_algebra G)) :
  bm_preimage f (alg_meet U V) = alg_meet (bm_preimage f U) (bm_preimage f V).
Proof. apply admissible_set_ext. intro x. reflexivity. Qed.

Lemma bm_preimage_join {F G} (f : bounded_morphism F G) (U V : alg_carrier (complex_algebra G)) :
  bm_preimage f (alg_join U V) = alg_join (bm_preimage f U) (bm_preimage f V).
Proof. apply admissible_set_ext. intro x. reflexivity. Qed.

Lemma bm_preimage_imp {F G} (f : bounded_morphism F G) (U V : alg_carrier (complex_algebra G)) :
  bm_preimage f (alg_imp U V) = alg_imp (bm_preimage f U) (bm_preimage f V).
Proof.
  apply admissible_set_ext. intro x.
  change ((forall y, @ireachable G (bm_map f x) y -> aset_holds U y -> aset_holds V y) <->
    forall y, @ireachable F x y -> aset_holds U (bm_map f y) -> aset_holds V (bm_map f y)).
  split.
  - intros H y Hxy Hy. exact (H _ (bm_order_forth f x y Hxy) Hy).
  - intros H z Hxz Hz. destruct (bm_order_back f x z Hxz) as [y [Hxy Hy]].
    subst z. exact (H y Hxy Hz).
Qed.

Lemma bm_preimage_box {F G} (f : bounded_morphism F G) (U : alg_carrier (complex_algebra G)) :
  bm_preimage f (alg_box U) = alg_box (bm_preimage f U).
Proof.
  apply admissible_set_ext. intro x.
  change ((forall y, @ireachable G (bm_map f x) y -> forall z, @mreachable G y z -> aset_holds U z) <->
    forall y, @ireachable F x y -> forall z, @mreachable F y z -> aset_holds U (bm_map f z)).
  split.
  - intros H y Hxy z Hyz.
    exact (H _ (bm_order_forth f x y Hxy) _ (bm_modal_forth f y z Hyz)).
  - intros H y Hxy z Hyz.
    destruct (bm_order_back f x y Hxy) as [u [Hxu Hu]]. subst y.
    destruct (bm_modal_back f u z Hyz) as [v [Huv Hv]]. subst z.
    exact (H u Hxu v Huv).
Qed.

Lemma bm_preimage_diamond {F G} (f : bounded_morphism F G) (U : alg_carrier (complex_algebra G)) :
  bm_preimage f (alg_diamond U) = alg_diamond (bm_preimage f U).
Proof.
  apply admissible_set_ext. intro x.
  change ((forall y, @ireachable G (bm_map f x) y -> exists z, @mreachable G y z /\ aset_holds U z) <->
    forall y, @ireachable F x y -> exists z, @mreachable F y z /\ aset_holds U (bm_map f z)).
  split.
  - intros H y Hxy.
    destruct (H _ (bm_order_forth f x y Hxy)) as [z [Hyz Hz]].
    destruct (bm_modal_back f y z Hyz) as [v [Hyv Hv]]. subst z.
    exists v. auto.
  - intros H y Hxy.
    destruct (bm_order_back f x y Hxy) as [u [Hxu Hu]]. subst y.
    destruct (H u Hxu) as [v [Huv Hv]]. exists (bm_map f v). split.
    + exact (bm_modal_forth f u v Huv).
    + exact Hv.
Qed.

Definition bm_complex_hom {F G} (f : bounded_morphism F G) :
    alg_hom (complex_algebra G) (complex_algebra F) :=
  {| hom_map := bm_preimage f;
     hom_top := bm_preimage_top f;
     hom_bot := bm_preimage_bot f;
     hom_meet := bm_preimage_meet f;
     hom_join := bm_preimage_join f;
     hom_imp := bm_preimage_imp f;
     hom_box := bm_preimage_box f;
     hom_diamond := bm_preimage_diamond f |}.

(** Direct image supplies a preimage for each source upset when [f] is
    injective. Conversely, surjectivity of [f] lets us test equality of
    target upsets at preimages of their worlds. *)

Definition bm_image {F G} (f : bounded_morphism F G)
    (U : alg_carrier (complex_algebra F)) : alg_carrier (complex_algebra G).
Proof.
  refine (exist _ (fun y => exists x, aset_holds U x /\ bm_map f x = y) _). split.
  - intros y z Hyz [x [Hx Hxy]]. subst y.
    destruct (bm_order_back f x z Hyz) as [u [Hxu Hu]]. exists u. split.
    + exact (proj1 (aset_admissible U) _ _ Hxu Hx).
    + exact Hu.
  - exists (@expl F). split; [exact (proj2 (aset_admissible U)) | apply bm_expl_forth].
Defined.

Theorem bm_preimage_surjective {F G} (f : bounded_morphism F G) :
  bm_injective f -> forall U, exists V, bm_preimage f V = U.
Proof.
  intros Hinj U. exists (bm_image f U). apply admissible_set_ext. intro x.
  change ((exists y, aset_holds U y /\ bm_map f y = bm_map f x) <-> aset_holds U x).
  split.
  - intros [y [Hy Hyx]]. apply Hinj in Hyx. now subst y.
  - intro Hx. exists x. auto.
Qed.

Theorem bm_preimage_injective {F G} (f : bounded_morphism F G) :
  bm_surjective f -> forall U V, bm_preimage f U = bm_preimage f V -> U = V.
Proof.
  intros Hsurj U V H. apply admissible_set_ext. intro y.
  destruct (Hsurj y) as [x Hxy]. subst y.
  change (aset_holds (bm_preimage f U) x <-> aset_holds (bm_preimage f V) x).
  rewrite H. reflexivity.
Qed.

Print Assumptions bounded_morphism_truth.
Print Assumptions bm_injective_reflects_validity.
Print Assumptions bm_surjective_preserves_validity.
Print Assumptions bm_complex_hom.
Print Assumptions bm_preimage_surjective.
Print Assumptions bm_preimage_injective.
