(** * The complex algebra of a coproduct

    Restricting a set of worlds to each component identifies the complex
    algebra of a coproduct of frames with the product of their complex
    algebras. To reconstruct a set on the coproduct, we glue the component
    sets at their common exploding world. This is Lemma 2.19 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Stdlib Require Import Logic.FunctionalExtensionality.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra algebra_products.
From Algebra.General_frames Require Import general_frames frame_morphisms.
From Algebra.Frame_constructions Require Import frame_coproducts.

(** ** Restriction and gluing

    Each component inclusion is bounded, so inverse image along it is
    a homomorphism. Taking these maps as coordinates gives a homomorphism
    into the product algebra. *)

Definition coproduct_complex_hom {I : Type} (F : I -> frame) :
    alg_hom (complex_algebra (coproduct_frame F))
      (product_algebra (fun i => complex_algebra (F i))) :=
  product_hom (fun i => bm_complex_hom (coproduct_inclusion F i)).

(** To glue a family of component upsets, take the images of their points
    and include explosion explicitly. This works even for an empty family.
    Restriction recovers each component upset since they all contain their
    respective exploding worlds. *)

Definition coproduct_join_pred {I : Type} (F : I -> frame)
    (U : forall i, alg_carrier (complex_algebra (F i)))
    (z : @nodes (coproduct_frame F)) : Prop :=
  z = @expl (coproduct_frame F) \/
  exists i x, coproduct_point F i x = z /\ aset_holds (U i) x.

Definition coproduct_join_set {I : Type} (F : I -> frame)
    (U : forall i, alg_carrier (complex_algebra (F i))) :
    alg_carrier (complex_algebra (coproduct_frame F)).
Proof.
  refine (exist _ (coproduct_join_pred F U) _). split.
  - intros z w Hzw [Hz | [i [x [Hx HU]]]].
    + subst z. left. exact (@ireach_expl (coproduct_frame F) w Hzw).
    + subst z.
      destruct (bm_order_back (coproduct_inclusion F i) x w Hzw)
        as [y [Hxy Hy]].
      right. exists i, y. split; [exact Hy |].
      exact (adm_up (full_general_frame (F i)) _ (aset_admissible (U i))
        x y Hxy HU).
  - left. reflexivity.
Defined.

Lemma coproduct_join_set_at_point {I : Type} (F : I -> frame)
    (U : forall i, alg_carrier (complex_algebra (F i))) (i : I)
    (x : @nodes (F i)) :
  aset_holds (coproduct_join_set F U) (coproduct_point F i x) <->
  aset_holds (U i) x.
Proof.
  apply (coproduct_glue_at_point F (fun j => aset_holds (U j))). intro j.
  exact (adm_expl (full_general_frame (F j)) _ (aset_admissible (U j))).
Qed.

(** ** The restriction map is an isomorphism

    Component restrictions determine membership at every nonexploding
    world, while all admissible sets contain explosion. This proves
    injectivity. The glued upset supplies a preimage of each tuple,
    proving surjectivity. *)

Lemma coproduct_complex_hom_injective {I : Type} (F : I -> frame)
    (U V : alg_carrier (complex_algebra (coproduct_frame F))) :
  hom_map (coproduct_complex_hom F) U = hom_map (coproduct_complex_hom F) V ->
  U = V.
Proof.
  intro H. apply admissible_set_ext. intro z.
  destruct (coproduct_world_cases F z) as [Hz | [i [x Hz]]].
  - subst z. split; intros _;
      apply (adm_expl (full_general_frame (coproduct_frame F)));
      apply aset_admissible.
  - subst z. pose proof (f_equal (fun f => f i) H) as Hi.
    change (bm_preimage (coproduct_inclusion F i) U =
      bm_preimage (coproduct_inclusion F i) V) in Hi.
    change (aset_holds (bm_preimage (coproduct_inclusion F i) U) x <->
      aset_holds (bm_preimage (coproduct_inclusion F i) V) x).
    rewrite Hi. reflexivity.
Qed.

Lemma coproduct_complex_hom_surjective {I : Type} (F : I -> frame)
    (U : alg_carrier (product_algebra (fun i => complex_algebra (F i)))) :
  exists V, hom_map (coproduct_complex_hom F) V = U.
Proof.
  exists (coproduct_join_set F U). apply functional_extensionality_dep.
  intro i. apply admissible_set_ext. intro x.
  apply coproduct_join_set_at_point.
Qed.

Theorem coproduct_complex_isomorphism {I : Type} (F : I -> frame) :
  alg_isomorphism (complex_algebra (coproduct_frame F))
    (product_algebra (fun i => complex_algebra (F i))).
Proof.
  refine {| iso_hom := coproduct_complex_hom F;
    iso_injective := coproduct_complex_hom_injective F;
    iso_surjective := coproduct_complex_hom_surjective F |}.
Defined.

Print Assumptions coproduct_complex_isomorphism.
