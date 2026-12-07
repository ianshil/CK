From Stdlib Require Import List Ensembles Logic.Classical_Prop.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_export.
Export Kripke.correspondence (cluster_Cd_frame, cluster_Cd_is_suff, stable_Idb_frame, stable_Idb_is_suff).
From Complepth Require Import general_epth_completeness.
Import ListNotations.

Section Canonical_Conditions.
Variable AdAx : form -> Prop.

(** * Finding a modal successor above a given ep-theory

    The prime theory of an ep-theory contains every theorem and is closed
    under finite conjunctions. These facts let us construct a successor
    of [x] above [y] when every formula in the prime theory of [y] occurs
    under a diamond in the prime theory of [x]. This construction works
    for any choice of additional axioms [AdAx]. *)

Corollary closed_theorem_in_pt (s : ep_theory AdAx) A :
  extCKH_prv AdAx (Empty_set _) A -> pt AdAx s A.
Proof.
  intro H. eapply closed_contains_theorem; [apply pt_closed | exact H].
Qed.

Corollary pt_list_conj (s : ep_theory AdAx) l :
  (forall A, List.In A l -> pt AdAx s A) -> pt AdAx s (list_conj l).
Proof.
  intro H. eapply closed_list_conj; [apply pt_closed | exact H].
Qed.

(* A nonempty upward-directed set gives the formulas to avoid in the
   Lindenbaum extension. If the set is empty, the exploding world is a
   suitable successor. *)

Lemma diamond_positive_extension (x y : ep_theory AdAx) :
  (forall A, pt AdAx y A -> pt AdAx x (◊ A)) ->
  exists z, cmreach AdAx x z /\ cireach AdAx y z.
Proof.
  intro Hpositive.
  destruct (classic (exists A, uds AdAx x A)) as [Hne | Hempty].
  - assert (Havoid : ~ pair_extCKH_prv AdAx
      (Union _ (box_inverse (pt AdAx x)) (pt AdAx y)) (uds AdAx x)).
    { intro Hpair.
      destruct (directed_pair_compression AdAx _ _ (uds_directed AdAx x) Hne Hpair)
        as [A [HA Hprv]].
      destruct (partial_finite_standard AdAx _ _ _ Hprv) as [l [Hl Hfinite]].
      apply prv_list_left_conj in Hfinite.
      apply (uds_refuses AdAx x A HA).
      eapply closed_diamond_rule; [apply pt_closed | | exact Hfinite].
      apply Hpositive, pt_list_conj. exact Hl. }
    destruct (Lindenbaum_pair AdAx _ _ Havoid) as [G [Hincl [HG [PG Hdisj]]]].
    pose proof (prime_of_quasi_prime G PG) as PG'.
    exists (ep_theory_of_prime_theory AdAx G HG PG'). split.
    + split.
      * intros A HA. apply Hincl. left. exact HA.
      * intros A HA HGA. apply Hdisj. exists [A]. split.
        -- intros B [-> | HB]; [exact HA | contradiction].
        -- cbn. eapply ND_OrI1. apply Id. exact HGA.
    + intros A HA. apply Hincl. right. exact HA.
  - exists (cexpl AdAx). split.
    + split; [intros A HA; exact I |].
      intros A HA Htrue. apply Hempty. exists A. exact HA.
    + intros A HA. exact I.
Qed.

(** * Modal predecessors of the exploding world

    A world with a modal edge to the exploding world has an empty
    upward-directed set, so its prime theory contains [◊ ⊥]. With [Nd]
    this makes the world itself exploding. With [Ndb] it makes every
    modal successor exploding. Each conclusion implies the corresponding
    frame condition. *)

Lemma CF_suff_Nd : AdAx Nd -> suff_Nd_frame (CF AdAx).
Proof.
  intros HNd s Hs. apply pt_bot_expl.
  apply (pt_closed AdAx s). eapply MP.
  - apply Ax. right. exact HNd.
  - apply Id, (empty_uds_diam_bot AdAx s).
    intros A HA. exact ((proj2 Hs) A HA I).
Qed.

Lemma CF_Nd : AdAx Nd -> Nd_frame (CF AdAx).
Proof. intro H. apply suff_impl_Nd, CF_suff_Nd, H. Qed.

Lemma CF_suff_Ndb : AdAx Ndb -> suff_Ndb_frame (CF AdAx).
Proof.
  intros HNdb s Hs t Hst. apply pt_bot_expl.
  apply (proj1 Hst). apply (pt_closed AdAx s). eapply MP.
  - apply Ax. right. exact HNdb.
  - apply Id, (empty_uds_diam_bot AdAx s).
    intros A HA. exact ((proj2 Hs) A HA I).
Qed.

Lemma CF_Ndb : AdAx Ndb -> Ndb_frame (CF AdAx).
Proof. intro H. apply suff_impl_Ndb, CF_suff_Ndb, H. Qed.

(** * A representative of each intuitionistic cluster for Cd

    At [x], take all formulas whose diamonds are absent from its prime
    theory. The [Cd] schema and primeness make this set directed under
    disjunction. Keeping the same prime theory and using this directed
    set gives a representative of the cluster of [x]. Its modal
    successors extend to modal successors of each of its intuitionistic
    successors, by [diamond_positive_extension]. *)

Lemma CF_cluster_Cd : (forall A B, AdAx (Cd A B)) ->
  cluster_Cd_frame (CF AdAx).
Proof.
  intros HCd x.
  set (D := fun A => ~ pt AdAx x (◊ A)).
  assert (HD : directed AdAx D).
  { intros A B HA HB. exists (A ∨ B). split.
    - intro Hor.
      assert (Hdisj : pt AdAx x ((◊ A) ∨ (◊ B))).
      { apply (pt_closed AdAx x). eapply MP; [apply Ax; right; apply HCd |].
        apply Id. exact Hor. }
      destruct (pt_prime AdAx x _ _ Hdisj); contradiction.
    - split.
      + eapply ND_OrI1. apply Id, In_singleton.
      + eapply ND_OrI2. apply Id, In_singleton. }
  assert (HE : (forall A, ~ D A) -> pt AdAx x (◊ ⊥)).
  { intro H. apply NNPP. intro Hnot. exact (H ⊥ Hnot). }
  pose (x' := Build_ep_theory AdAx (pt AdAx x) D
    (pt_closed AdAx x) (pt_prime AdAx x) HD (fun A HA => HA) HE).
  exists x'. split; [intros A HA; exact HA |]. split; [intros A HA; exact HA |].
  intros y z Hxy Hxz. apply diamond_positive_extension.
  intros A HA. apply Hxy. apply NNPP. intro Hnot.
  exact ((proj2 Hxz) A Hnot HA).
Qed.

Lemma CF_suff_Cd : (forall A B, AdAx (Cd A B)) -> suff_Cd_frame (CF AdAx).
Proof. intro H. apply cluster_Cd_is_suff, CF_cluster_Cd, H. Qed.

Lemma CF_Cd : (forall A B, AdAx (Cd A B)) -> Cd_frame (CF AdAx).
Proof. intro H. apply suff_impl_Cd, CF_suff_Cd, H. Qed.

(** * Stability of modal edges for Idb

    Given a modal edge from [x] to [y], find a world above [x] that still
    reaches [y] by a modal edge. When [y] is nonexploding, [Idb] allows
    a Lindenbaum extension containing the diamonds of formulas in the
    prime theory of [y] and avoiding the boxes of formulas absent from it.
    The diamonds persist at every later world, giving each such world a
    modal successor above [y]. Backward confluence then yields the
    sufficient frame condition for [Idb]. *)

Lemma CF_stable_Idb : (forall A B, AdAx (Idb A B)) ->
  stable_Idb_frame (CF AdAx).
Proof.
  intros HIdb x y Hxy.
  destruct (classic (y = cexpl AdAx)) as [Hy | Hy].
  - subst y. exists (cexpl AdAx). split; [intros A HA; exact I |]. split.
    + apply cmreach_expl. reflexivity.
    + intros t Ht. apply cireach_expl in Ht. subst t.
      exists (cexpl AdAx). split; [apply cmreach_expl; reflexivity | apply cireach_refl].
  - assert (Havoid : ~ pair_extCKH_prv AdAx
      (Union _ (pt AdAx x) (fun A => exists B, A = (◊ B) /\ pt AdAx y B))
      (fun A => exists B, A = (□ B) /\ ~ pt AdAx y B)).
    { intros [l0 [Hl0 Hprv]].
      destruct (list_Box_map_repr l0) as [l1 Hmap].
      { intros A HA. destruct (Hl0 A HA) as [B [-> HB]]. exists B. reflexivity. }
      subst l0.
      pose proof (MP _ _ _ _ (list_disj_Box_obj AdAx l1 _) Hprv) as Hbox.
      destruct (partial_finite_standard AdAx _ _ _ Hbox) as [l2 [Hl2 Hfinite]].
      apply prv_list_left_conj in Hfinite.
      destruct (list_Diam_map_repr l2) as [l3 Hmap].
      { intros A HA. destruct (Hl2 A HA) as [B [-> HB]]. exists B. reflexivity. }
      subst l2. apply extCKH_Deduction_Theorem in Hfinite.
      assert (Himp : pt AdAx x (□ (list_conj l3 → list_disj l1))).
      { apply (pt_closed AdAx x). eapply MP; [apply Ax; right; apply HIdb |].
        eapply meta_Imp_trans; [apply list_conj_Diam_obj | exact Hfinite]. }
      assert (Hconj : pt AdAx y (list_conj l3)).
      { apply pt_list_conj. intros A HA.
        destruct (Hl2 (◊ A)) as [B [Heq HB]].
        - apply in_map. exact HA.
        - inversion Heq; subst B. exact HB. }
      assert (Hdisj : pt AdAx y (list_disj l1)).
      { apply (pt_closed AdAx y). eapply MP.
        - apply Id, (proj1 Hxy), Himp.
        - apply Id. exact Hconj. }
      destruct (prime_list_disj l1 (pt AdAx y) (pt_prime AdAx y) Hdisj)
        as [A [[HA | HA] HAy]].
      - destruct (Hl0 (□ A)) as [B [Heq HB]].
        + apply in_map. exact HA.
        + inversion Heq; subst B. exact (HB HAy).
      - subst A. apply Hy, pt_bot_expl, HAy. }
    destruct (Lindenbaum_pair AdAx _ _ Havoid) as [G [Hincl [HG [PG Hdisj]]]].
    pose proof (prime_of_quasi_prime G PG) as PG'.
    pose (z := ep_theory_of_prime_theory AdAx G HG PG').
    assert (Hzbox : Included _ (box_inverse G) (pt AdAx y)).
    { intros A HA. apply NNPP. intro Hnot. apply Hdisj. exists [□ A]. split.
      - intros B HB. cbn in HB. destruct HB as [HB | HB].
        + subst B. exists A. auto.
        + contradiction.
      - cbn. eapply ND_OrI1. apply Id. exact HA. }
    assert (Hzdiam : forall A, pt AdAx y A -> G (◊ A)).
    { intros A HA. apply Hincl. right. exists A. auto. }
    exists z. split.
    + intros A HA. apply Hincl. left. exact HA.
    + split.
      * split; [exact Hzbox |]. intros A [-> Hnot] HBot.
        apply Hy, pt_bot_expl, HBot.
      * intros t Hzt. apply diamond_positive_extension.
        intros A HA. apply Hzt, Hzdiam, HA.
Qed.

Lemma CF_suff_Idb : (forall A B, AdAx (Idb A B)) -> suff_Idb_frame (CF AdAx).
Proof.
  intro H. apply stable_Idb_is_suff; [apply CF_backward_confluent |].
  apply CF_stable_Idb, H.
Qed.

Lemma CF_Idb : (forall A B, AdAx (Idb A B)) -> Idb_frame (CF AdAx).
Proof. intro H. apply suff_impl_Idb, CF_suff_Idb, H. Qed.

End Canonical_Conditions.
