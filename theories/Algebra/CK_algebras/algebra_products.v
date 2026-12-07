(** * Products of CK-algebras

    An element of a product takes an index to an element of the corresponding
    algebra. Projections let us evaluate formulas one coordinate at a time.
    In particular, a formula valid in every factor is valid in the product. *)

From Stdlib Require Import Logic.FunctionalExtensionality.
From Syntax Require Import im_syntax.
From Algebra.CK_algebras Require Import ck_algebra.

(** ** Pointwise operations

    Order, implication and both modalities are defined in each factor.
    Functional extensionality turns equality at every index into equality
    of product elements. For an empty index type this gives the
    one-element CK-algebra. *)

Definition product_algebra {I : Type} (A : I -> ck_algebra) : ck_algebra.
Proof.
  refine {| alg_carrier := forall i, alg_carrier (A i);
    alg_le := fun x y => forall i, alg_le (x i) (y i);
    alg_top := fun i => @alg_top (A i);
    alg_bot := fun i => @alg_bot (A i);
    alg_meet := fun x y i => alg_meet (x i) (y i);
    alg_join := fun x y i => alg_join (x i) (y i);
    alg_imp := fun x y i => alg_imp (x i) (y i);
    alg_box := fun x i => alg_box (x i);
    alg_diamond := fun x i => alg_diamond (x i) |}.
  - intros x i. apply alg_le_refl.
  - intros x y z Hxy Hyz i. eapply alg_le_trans; [apply Hxy | apply Hyz].
  - intros x y Hxy Hyx. apply functional_extensionality_dep. intro i.
    apply alg_le_antisym; auto.
  - intros x i. apply alg_bot_le.
  - intros x i. apply alg_le_top.
  - intros x y i. apply alg_meet_le_l.
  - intros x y i. apply alg_meet_le_r.
  - intros x y z Hxy Hxz i. apply alg_le_meet; auto.
  - intros x y i. apply alg_le_join_l.
  - intros x y i. apply alg_le_join_r.
  - intros x y z Hxz Hyz i. apply alg_join_le; auto.
  - intros x y z. split; intros H i; apply alg_imp_adjoint; apply H.
  - apply functional_extensionality_dep. intro i. apply alg_box_top.
  - intros x y. apply functional_extensionality_dep. intro i. apply alg_box_meet.
  - intros x y i. apply alg_diamond_join_l.
  - intros x y i. apply alg_box_diamond.
Defined.

(** ** The universal property

    Given maps from [B] to all the factors, collect their values into a
    single map to the product. Composing with projection recovers each
    component, and those components determine the map at every input. *)

Definition product_projection {I : Type} (A : I -> ck_algebra) (i : I) :
    alg_hom (product_algebra A) (A i).
Proof.
  refine {| hom_map := fun x : alg_carrier (product_algebra A) => x i |};
    reflexivity.
Defined.

Definition product_hom {I : Type} {B : ck_algebra} {A : I -> ck_algebra}
    (h : forall i, alg_hom B (A i)) : alg_hom B (product_algebra A).
Proof.
  refine (@Build_alg_hom B (product_algebra A)
    (fun x i => hom_map (h i) x) _ _ _ _ _ _ _).
  - apply functional_extensionality_dep. intro i. apply hom_top.
  - apply functional_extensionality_dep. intro i. apply hom_bot.
  - intros x y. apply functional_extensionality_dep. intro i. apply hom_meet.
  - intros x y. apply functional_extensionality_dep. intro i. apply hom_join.
  - intros x y. apply functional_extensionality_dep. intro i. apply hom_imp.
  - intro x. apply functional_extensionality_dep. intro i. apply hom_box.
  - intro x. apply functional_extensionality_dep. intro i. apply hom_diamond.
Defined.

Lemma product_hom_projection {I : Type} {B : ck_algebra}
    {A : I -> ck_algebra} (h : forall i, alg_hom B (A i))
    (x : alg_carrier B) (i : I) :
  hom_map (product_projection A i) (hom_map (product_hom h) x) = hom_map (h i) x.
Proof. reflexivity. Qed.

Lemma product_hom_unique {I : Type} {B : ck_algebra}
    {A : I -> ck_algebra} (h : forall i, alg_hom B (A i))
    (k : alg_hom B (product_algebra A)) :
  (forall x i, hom_map (product_projection A i) (hom_map k x) = hom_map (h i) x) ->
  forall x, hom_map k x = hom_map (product_hom h) x.
Proof. intros H x. apply functional_extensionality_dep. intro i. apply H. Qed.

(** ** Validity in the product

    Projecting a valuation gives a valuation in one factor. If every factor
    validates the formula, its product value has top in every coordinate. *)

Lemma product_eval {I : Type} (A : I -> ck_algebra)
    (V : nat -> alg_carrier (product_algebra A)) (φ : form) (i : I) :
  alg_eval (product_algebra A) V φ i =
  alg_eval (A i) (fun p => V p i) φ.
Proof. exact (alg_hom_eval (product_projection A i) V φ). Qed.

Theorem product_validity {I : Type} (A : I -> ck_algebra) (φ : form) :
  (forall i, alg_valid (A i) φ) -> alg_valid (product_algebra A) φ.
Proof.
  intros H V. apply functional_extensionality_dep. intro i.
  rewrite product_eval. apply H.
Qed.

Print Assumptions product_algebra.
Print Assumptions product_hom.
Print Assumptions product_validity.
