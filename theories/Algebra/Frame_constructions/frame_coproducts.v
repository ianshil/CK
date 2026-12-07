(** * Coproducts of CK-frames

    The disjoint union of a family of CK-frames identifies all its
    exploding worlds. Each component embeds by a bounded morphism.
    The resulting frame validates a formula exactly when every component
    validates it, including when the family is empty. This validity
    equivalence is Lemma 2.18 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Stdlib Require Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import frame_morphisms.

(** ** A common exploding world

    We represent a nonexploding world by the singleton predicate on its
    tagged point and explosion by the empty predicate. Every component's
    exploding point then has the same representation. This construction
    works without choosing representatives or deciding equality of worlds. *)

Definition coproduct_raw {I : Type} (F : I -> frame) :=
  {i : I & @nodes (F i)}.

Definition coproduct_point_set {I : Type} (F : I -> frame) (i : I)
    (x : @nodes (F i)) : coproduct_raw F -> Prop :=
  fun q => q = existT _ i x /\ x <> @expl (F i).

Definition coproduct_node {I : Type} (F : I -> frame) :=
  {S : coproduct_raw F -> Prop |
    S = (fun _ => False) \/ exists i x, S = coproduct_point_set F i x}.

Definition coproduct_expl {I : Type} (F : I -> frame) : coproduct_node F :=
  exist _ (fun _ => False) (or_introl eq_refl).
  
Definition coproduct_point {I : Type} (F : I -> frame) (i : I)
    (x : @nodes (F i)) : coproduct_node F :=
  exist _ (coproduct_point_set F i x)
    (or_intror (ex_intro _ i (ex_intro _ x eq_refl))).

Lemma coproduct_node_ext {I : Type} (F : I -> frame) (u v : coproduct_node F) :
  (forall q, proj1_sig u q <-> proj1_sig v q) -> u = v.
Proof.
  destruct u as [U HU], v as [V HV]; cbn. intro H.
  assert (U = V) as ->.
  { apply functional_extensionality. intro q.
    apply propositional_extensionality. apply H. }
  f_equal. apply proof_irrelevance.
Qed.

Lemma coproduct_point_expl {I : Type} (F : I -> frame) (i : I) :
  coproduct_point F i (@expl (F i)) = coproduct_expl F.
Proof.
  apply coproduct_node_ext. cbn. unfold coproduct_point_set. intuition.
Qed.

Lemma coproduct_point_eq_expl {I : Type} (F : I -> frame) (i : I)
    (x : @nodes (F i)) :
  coproduct_point F i x = coproduct_expl F <-> x = @expl (F i).
Proof.
  split; [|intro H; subst x; apply coproduct_point_expl].
  intro H. destruct (classic (x = @expl (F i))) as [Hx|Hx]; auto.
  exfalso. pose proof (f_equal (fun w => proj1_sig w (existT _ i x)) H) as E.
  cbn in E. unfold coproduct_point_set in E. rewrite <- E. auto.
Qed.

(** Distinct components can meet only at the common exploding world. *)

Lemma coproduct_point_overlap {I : Type} (F : I -> frame) (i j : I)
    (x : @nodes (F i)) (y : @nodes (F j)) :
  coproduct_point F i x = coproduct_point F j y ->
  (x = @expl (F i) /\ y = @expl (F j)) \/
  existT (fun i => @nodes (F i)) i x = existT _ j y.
Proof.
  intro H. destruct (classic (x = @expl (F i))) as [Hx|Hx].
  - left. split; auto. apply coproduct_point_eq_expl.
    rewrite <- H, Hx. apply coproduct_point_expl.
  - right. pose proof (f_equal (fun w => proj1_sig w (existT _ i x)) H) as E.
    cbn in E. unfold coproduct_point_set in E.
    assert (existT (fun i => @nodes (F i)) i x = existT _ i x /\ x <> @expl (F i)) as K by auto.
    exact (proj1 (eq_ind _ (fun P => P) K _ E)).
Qed.

Lemma coproduct_point_injective {I : Type} (F : I -> frame) (i : I)
    (x y : @nodes (F i)) :
  coproduct_point F i x = coproduct_point F i y -> x = y.
Proof.
  intro H. apply coproduct_point_overlap in H. destruct H as [[Hx Hy]|H].
  - congruence.
  - apply Classical_Prop.EqdepTheory.inj_pair2 in H. exact H.
Qed.

Lemma coproduct_world_cases_raw {I : Type} (F : I -> frame)
    (w : coproduct_node F) :
  w = coproduct_expl F \/ exists i x, w = coproduct_point F i x.
Proof.
  destruct w as [S [HS|[i [x HS]]]].
  - left. apply coproduct_node_ext. cbn. rewrite HS. reflexivity.
  - right. exists i, x. apply coproduct_node_ext. cbn. rewrite HS. reflexivity.
Qed.

(** ** The two relations on the coproduct

    Each relation consists of the component steps together with a loop at
    the common exploding world. Any step starting at the image of a point
    of component [i] can be witnessed inside [i]. This will supply both
    back clauses for the inclusion of that component. *)

Definition coproduct_relation {I : Type} (F : I -> frame)
    (R : forall i, @nodes (F i) -> @nodes (F i) -> Prop)
    (u v : coproduct_node F) : Prop :=
  (u = coproduct_expl F /\ v = coproduct_expl F) \/
  exists i x y, u = coproduct_point F i x /\
    v = coproduct_point F i y /\ R i x y.
Definition coproduct_order {I : Type} (F : I -> frame) :=
  coproduct_relation F (fun i => @ireachable (F i)).
Definition coproduct_modal {I : Type} (F : I -> frame) :=
  coproduct_relation F (fun i => @mreachable (F i)).

Lemma coproduct_relation_expl {I : Type} (F : I -> frame)
    (R : forall i, @nodes (F i) -> @nodes (F i) -> Prop)
    (HR : forall i y, R i (@expl (F i)) y -> y = @expl (F i)) v :
  coproduct_relation F R (coproduct_expl F) v <-> v = coproduct_expl F.
Proof.
  split; [|intro H; left; auto]. intros [[_ Hv]|[i [x [y [Hx [Hy Hxy]]]]]]; auto.
  symmetry in Hx. apply coproduct_point_eq_expl in Hx. subst x.
  apply HR in Hxy. subst y. rewrite coproduct_point_expl in Hy. exact Hy.
Qed.

Lemma coproduct_relation_point_source {I : Type} (F : I -> frame)
    (R : forall i, @nodes (F i) -> @nodes (F i) -> Prop)
    (HR : forall i y, R i (@expl (F i)) y <-> y = @expl (F i))
    (i : I) (x : @nodes (F i)) (v : coproduct_node F) :
  coproduct_relation F R (coproduct_point F i x) v <->
  exists y, v = coproduct_point F i y /\ R i x y.
Proof.
  split.
  - intros [[Hx Hv]|[j [a [b [Hx [Hv Hab]]]]]].
    + apply coproduct_point_eq_expl in Hx. subst x.
      exists (@expl (F i)). rewrite coproduct_point_expl. split; auto.
      apply HR. reflexivity.
    + apply coproduct_point_overlap in Hx. destruct Hx as [[Hx Ha]|Heq].
      * subst x a. apply HR in Hab. subst b. rewrite coproduct_point_expl in Hv.
        exists (@expl (F i)). rewrite coproduct_point_expl. split; auto.
        apply HR. reflexivity.
      * pose proof (f_equal (@projT1 _ _) Heq) as Hij. cbn in Hij. subst j.
        apply Classical_Prop.EqdepTheory.inj_pair2 in Heq. subst a.
        exists b. auto.
  - intros [y [Hv Hxy]]. right. exists i, x, y. auto.
Qed.

Lemma coproduct_order_point_source {I : Type} (F : I -> frame) (i : I)
    (x : @nodes (F i)) (v : coproduct_node F) :
  coproduct_order F (coproduct_point F i x) v <->
  exists y, v = coproduct_point F i y /\ @ireachable (F i) x y.
Proof.
  apply (coproduct_relation_point_source F (fun j => @ireachable (F j))). intros j y. split.
  - apply ireach_expl.
  - intro H. subst y. apply ireach_refl.
Qed.

Lemma coproduct_modal_point_source {I : Type} (F : I -> frame) (i : I)
    (x : @nodes (F i)) (v : coproduct_node F) :
  coproduct_modal F (coproduct_point F i x) v <->
  exists y, v = coproduct_point F i y /\ @mreachable (F i) x y.
Proof.
  apply (coproduct_relation_point_source F (fun j => @mreachable (F j))). intros j y. apply mreach_expl.
Qed.

Lemma coproduct_point_order {I : Type} (F : I -> frame) (i : I)
    (x y : @nodes (F i)) :
  coproduct_order F (coproduct_point F i x) (coproduct_point F i y) <->
  @ireachable (F i) x y.
Proof.
  rewrite coproduct_order_point_source. split.
  - intros [z [Hz Hxz]]. apply coproduct_point_injective in Hz. subst z. exact Hxz.
  - intro H. exists y. auto.
Qed.

Lemma coproduct_point_modal {I : Type} (F : I -> frame) (i : I)
    (x y : @nodes (F i)) :
  coproduct_modal F (coproduct_point F i x) (coproduct_point F i y) <->
  @mreachable (F i) x y.
Proof.
  rewrite coproduct_modal_point_source. split.
  - intros [z [Hz Hxz]]. apply coproduct_point_injective in Hz. subst z. exact Hxz.
  - intro H. exists y. auto.
Qed.

(** ** The coproduct frame and its component inclusions

    The component description of successors lets us verify the frame
    laws locally. In particular, two successive order steps starting in
    a component can be composed using transitivity in that component. *)

Definition coproduct_frame {I : Type} (F : I -> frame) : frame.
Proof.
  refine {| nodes := coproduct_node F; expl := coproduct_expl F;
    ireachable := coproduct_order F; mreachable := coproduct_modal F |}.
  - intro u. destruct (coproduct_world_cases_raw F u) as [Hu|[i [x Hu]]]; subst u.
    + left. auto.
    + apply coproduct_point_order. apply ireach_refl.
  - intros u v w Huv Hvw.
    destruct (coproduct_world_cases_raw F u) as [Hu|[i [x Hu]]]; subst u.
    + apply (coproduct_relation_expl F _ (fun i => @ireach_expl (F i))) in Huv.
      subst v. exact Hvw.
    + apply coproduct_order_point_source in Huv.
      destruct Huv as [y [Hv Hxy]]. subst v.
      apply coproduct_order_point_source in Hvw.
      destruct Hvw as [z [Hw Hyz]]. apply coproduct_order_point_source.
      exists z. split; auto. eapply ireach_tran; eauto.
  - intros u H. apply (coproduct_relation_expl F _ (fun i => @ireach_expl (F i))) in H.
    exact H.
  - intro u. apply coproduct_relation_expl. intros i y H. apply mreach_expl. exact H.
Defined.

Lemma coproduct_world_cases {I : Type} (F : I -> frame)
    (w : @nodes (coproduct_frame F)) :
  w = @expl (coproduct_frame F) \/ exists i x, w = coproduct_point F i x.
Proof. apply coproduct_world_cases_raw. Qed.

Definition coproduct_inclusion {I : Type} (F : I -> frame) (i : I) :
    bounded_morphism (F i) (coproduct_frame F).
Proof.
  refine (@Build_bounded_morphism (F i) (coproduct_frame F)
    (coproduct_point F i) _ _ _ _ _).
  - apply coproduct_point_eq_expl.
  - intros x y Hxy. apply coproduct_point_order. exact Hxy.
  - intros x z Hxz. apply coproduct_order_point_source in Hxz.
    destruct Hxz as [y [Hz Hxy]]. exists y. auto.
  - intros x y Hxy. apply coproduct_point_modal. exact Hxy.
  - intros x z Hxz. apply coproduct_modal_point_source in Hxz.
    destruct Hxz as [y [Hz Hxy]]. exists y. auto.
Defined.

Lemma coproduct_inclusion_injective {I : Type} (F : I -> frame) (i : I) :
  bm_injective (coproduct_inclusion F i).
Proof. intros x y H. exact (coproduct_point_injective F i x y H). Qed.

(** Useful independently of up-closure: compatible predicates can be glued
    across the common exploding world without selecting a component. *)

Lemma coproduct_glue_at_point {I : Type} (F : I -> frame)
    (U : forall i, @nodes (F i) -> Prop)
    (HU : forall i, U i (@expl (F i))) (i : I) (x : @nodes (F i)) :
  (coproduct_point F i x = @expl (coproduct_frame F) \/
    exists j y, coproduct_point F j y = coproduct_point F i x /\ U j y) <-> U i x.
Proof.
  split.
  - intros [Hx|[j [y [Heq Hy]]]].
    + apply coproduct_point_eq_expl in Hx. subst x. apply HU.
    + apply coproduct_point_overlap in Heq. destruct Heq as [[Hy' Hx]|Heq].
      * subst x. apply HU.
      * pose proof (f_equal (@projT1 _ _) Heq) as Hij. cbn in Hij. subst j.
        apply Classical_Prop.EqdepTheory.inj_pair2 in Heq. subst y. exact Hy.
  - intro H. right. exists i, x. auto.
Qed.

(** ** Testing validity in the components

    Bounded embeddings transfer validity from the coproduct to each
    component. Conversely, a valuation on the coproduct can be pulled back
    along an inclusion to test forcing at a component point. Explosion
    forces every formula, which also settles the empty family in Lemma 2.18. *)

Theorem coproduct_validity {I : Type} (F : I -> frame) (φ : form) :
  fvalid (coproduct_frame F) φ <-> forall i, fvalid (F i) φ.
Proof.
  split.
  - intros H i. eapply bm_injective_reflects_validity; [apply coproduct_inclusion_injective|exact H].
  - intros H M HM. destruct M as [G V Hp He]. cbn in HM. subst G.
    intro w. destruct (coproduct_world_cases F w) as [Hw|[i [x Hw]]].
    + subst w. apply Expl.
    + subst w.
      apply (proj1 (bm_pullback_truth
        {| fra := coproduct_frame F; val := V; persist := Hp; val_expl := He |}
        (coproduct_inclusion F i) φ x)).
      exact (H i (bm_pullback_model
        {| fra := coproduct_frame F; val := V; persist := Hp; val_expl := He |}
        (coproduct_inclusion F i)) eq_refl x).
Qed.

Corollary empty_coproduct_valid (F : Empty_set -> frame) (φ : form) :
  fvalid (coproduct_frame F) φ.
Proof. apply coproduct_validity. intro i. destruct i. Qed.
