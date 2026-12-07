(** * Pruning a descriptive general frame

    We retain the worlds whose sets of modal successors are closed under
    the signed hull. Every original world has a representative among the
    retained worlds that satisfies the same formulas under the restricted
    valuation. The pruned frame is semi-descriptive and validates exactly
    the same formulas as the original general frame. These two results
    allow the Sahlqvist persistence theorem to be applied after pruning. *)

From Stdlib Require Import List Classical_Prop Logic.PropExtensionality.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Sahlqvist_prelims Require Import semi_descriptive.

Import ListNotations.

(** ** Taking the signed hull

    A world belongs to the signed hull of [U] if it satisfies all the
    positive and negative admissible tests shared by the worlds of [U].
    Taking the hull includes [U], gives a union of clusters, and applying
    it again leaves that hull unchanged. *)

Lemma signed_hull_includes {F : frame} (G : general_frame F) U x :
  U x -> signed_hull G U x.
Proof. intros H U' HU'. split; intro Hsub; apply Hsub; exact H. Qed.

Lemma signed_hull_ext {F : frame} (G : general_frame F) U V :
  (forall x, U x <-> V x) ->
  forall x, signed_hull G U x <-> signed_hull G V x.
Proof.
  intros Heq x. split; intros H W HW; specialize (H W HW);
    destruct H as [Hpos Hneg]; split; intro Hsub.
  - apply Hpos. intros y Hy. apply Hsub. apply (proj1 (Heq y)). exact Hy.
  - apply Hneg. intros y Hy. apply Hsub. apply (proj1 (Heq y)). exact Hy.
  - apply Hpos. intros y Hy. apply Hsub. apply (proj2 (Heq y)). exact Hy.
  - apply Hneg. intros y Hy. apply Hsub. apply (proj2 (Heq y)). exact Hy.
Qed.

Lemma signed_hull_saturated {F : frame} (G : general_frame F) U :
  saturated (signed_hull G U).
Proof.
  intros x y Hx [Hxy Hyx] V HV. specialize (Hx V HV).
  split; intro Hsub.
  - exact (adm_up G V HV x y Hxy (proj1 Hx Hsub)).
  - intro Hy. apply (proj2 Hx Hsub). exact (adm_up G V HV y x Hyx Hy).
Qed.

Lemma signed_hull_idempotent {F : frame} (G : general_frame F) U x :
  signed_hull G (signed_hull G U) x <-> signed_hull G U x.
Proof.
  split; [|apply signed_hull_includes]. intros H V HV. split; intro Hsub.
  - apply (proj1 (H V HV)). intros y Hy. apply (proj1 (Hy V HV)). exact Hsub.
  - apply (proj2 (H V HV)). intros y Hy. apply (proj2 (Hy V HV)). exact Hsub.
Qed.

(** ** The retained worlds and their companions

    Restrict both relations to worlds whose modal successor sets equal
    their signed hulls. Explosion survives because its sole modal successor
    is explosion itself, the admissible bottom set. *)

Section Pruning.
Context {F : frame} (G : general_frame F) (HD : descriptive G).

Lemma prune_admissible_cluster U : admissible G U ->
  forall x y, cluster x y -> (U x <-> U y).
Proof.
  intros HU x y [Hxy Hyx]. split; intro H.
  - exact (adm_up G U HU x y Hxy H).
  - exact (adm_up G U HU y x Hyx H).
Qed.

Definition prune_world : Type :=
  { x : @nodes F | signed_closed G (@mreachable F x) }.

Definition prune_inclusion (x : prune_world) : @nodes F := proj1_sig x.

Lemma prune_world_ext (x y : prune_world) :
  prune_inclusion x = prune_inclusion y -> x = y.
Proof.
  destruct x as [x Hx], y as [y Hy]. cbn. intro H. subst y.
  f_equal. apply PropExtensionality.proof_irrelevance.
Qed.

Lemma prune_expl_closed : signed_closed G (@mreachable F (@expl F)).
Proof.
  intro y. split.
  - apply signed_hull_includes.
  - intro H. apply mreach_expl.
    apply (proj1 (H (set_bot F) (adm_bot G))).
    intros z Hz. apply mreach_expl in Hz. exact Hz.
Qed.

Definition prune_expl : prune_world := exist _ (@expl F) prune_expl_closed.

Definition prune_frame : frame.
Proof.
  refine {| nodes := prune_world; expl := prune_expl;
    ireachable := fun x y => @ireachable F (prune_inclusion x) (prune_inclusion y);
    mreachable := fun x y => @mreachable F (prune_inclusion x) (prune_inclusion y) |}.
  - intro x. apply ireach_refl.
  - intros x y z Hxy Hyz. eapply ireach_tran; eassumption.
  - intros x Hx. apply prune_world_ext. apply ireach_expl. exact Hx.
  - intro x. split.
    + intro Hx. apply prune_world_ext. apply mreach_expl. exact Hx.
    + intro Hx. subst x. apply mreach_expl. reflexivity.
Defined.

(** For each original world [x], the signed hull of its successors is
    compatible with its box and diamond constraints. D4 realises this hull
    as the successors of a world in the cluster of [x]. Idempotence ensures
    that this companion survives pruning. The proofs use a companion
    locally whenever they need one. *)

Lemma prune_hull_compatible (x : @nodes F) :
  compatible_tail G x (signed_hull G (@mreachable F x)).
Proof.
  split.
  - intros U HU Hbox z Hz. apply (proj1 (Hz U HU)).
    intros y Hxy. exact (Hbox x (@ireach_refl F x) y Hxy).
  - intros U HU Hdiamond.
    destruct (Hdiamond x (@ireach_refl F x)) as [z [Hxz Hz]].
    exists z. split; [apply signed_hull_includes; exact Hxz | exact Hz].
Qed.

Lemma prune_companion (x : @nodes F) :
  exists y : prune_world, cluster x (prune_inclusion y) /\
    forall z, @mreachable F (prune_inclusion y) z <->
      signed_hull G (@mreachable F x) z.
Proof.
  destruct (descriptive_D4 G HD x (signed_hull G (@mreachable F x))
    (signed_hull_saturated G _) (prune_hull_compatible x))
    as [y [[Hcluster Htail] Hunique]].
  assert (Hy : signed_closed G (@mreachable F y)).
  { intro z. rewrite Htail.
    rewrite (signed_hull_ext G _ _ Htail).
    symmetry. apply signed_hull_idempotent. }
  exists (exist _ y Hy). split; assumption.
Qed.

Lemma prune_representative (x : @nodes F) :
  exists y : prune_world, cluster x (prune_inclusion y).
Proof. destruct (prune_companion x) as [y [Hy _]]. exists y. exact Hy. Qed.

(** ** Restriction of admissible sets

    Worlds in the same cluster agree on all admissible sets. In the
    implication clause we can therefore replace an intuitionistic
    successor by a retained representative. For the modal clauses we
    also use the companion's successor set and D2, which makes successor
    sets unions of clusters. *)

Definition prune_restrict (U : @nodes F -> Prop) : @nodes prune_frame -> Prop :=
  fun x => U (prune_inclusion x).

Lemma prune_imp U V : admissible G U -> admissible G V ->
  forall x : prune_world,
  set_imp F U V (prune_inclusion x) <->
  set_imp prune_frame (prune_restrict U) (prune_restrict V) x.
Proof.
  intros HU HV x. split.
  - intros H y Hxy Hy. exact (H (prune_inclusion y) Hxy Hy).
  - intros H y Hxy Hy.
    destruct (prune_representative y) as [z Hz].
    apply (proj2 (prune_admissible_cluster V HV y (prune_inclusion z) Hz)).
    apply (H z).
    + exact (@ireach_tran F _ _ _ Hxy (proj1 Hz)).
    + apply (proj1 (prune_admissible_cluster U HU y (prune_inclusion z) Hz)).
      exact Hy.
Qed.

Lemma prune_box U : admissible G U -> forall x : prune_world,
  set_box F U (prune_inclusion x) <->
  set_box prune_frame (prune_restrict U) x.
Proof.
  intros HU x. split.
  - intros H y Hxy z Hyz. exact (H (prune_inclusion y) Hxy (prune_inclusion z) Hyz).
  - intros H y Hxy z Hyz.
    destruct (prune_companion y) as [yc [Hyc Htail]].
    destruct (prune_representative z) as [zc Hzc].
    apply (proj2 (prune_admissible_cluster U HU z (prune_inclusion zc) Hzc)).
    apply (H yc).
    + exact (@ireach_tran F _ _ _ Hxy (proj1 Hyc)).
    + apply (descriptive_D2 G HD (prune_inclusion yc) z (prune_inclusion zc)).
      * apply (proj2 (Htail z)). apply signed_hull_includes. exact Hyz.
      * exact Hzc.
Qed.

Lemma prune_diamond U : admissible G U -> forall x : prune_world,
  set_diamond F U (prune_inclusion x) <->
  set_diamond prune_frame (prune_restrict U) x.
Proof.
  intros HU x. split.
  - intros H y Hxy.
    destruct (H (prune_inclusion y) Hxy) as [z [Hyz Hz]].
    destruct (prune_representative z) as [zc Hzc].
    exists zc. split.
    + exact (descriptive_D2 G HD (prune_inclusion y) z
        (prune_inclusion zc) Hyz Hzc).
    + apply (proj1 (prune_admissible_cluster U HU z (prune_inclusion zc) Hzc)).
      exact Hz.
  - intros H y Hxy. apply NNPP. intro Hnone.
    destruct (prune_companion y) as [yc [Hyc Htail]].
    assert (Hxyc : @ireachable prune_frame x yc).
    { exact (@ireach_tran F _ _ _ Hxy (proj1 Hyc)). }
    destruct (H yc Hxyc) as [z [Hyz Hz]].
    apply (proj1 (Htail (prune_inclusion z))) in Hyz.
    apply (proj2 (Hyz U HU)).
    + intros w Hyw Hw. apply Hnone. exists w. split; assumption.
    + exact Hz.
Qed.

(** The admissible sets on the pruned frame are the restrictions of
    original admissible sets. The preceding lemmas identify restrictions
    of implication, box and diamond with the operations on the pruned
    frame, giving closure under those operations. *)

Definition prune_admissible (U : @nodes prune_frame -> Prop) : Prop :=
  exists V, admissible G V /\ forall x, U x <-> prune_restrict V x.

Definition prune_general_frame : general_frame prune_frame.
Proof.
  refine {| admissible := prune_admissible |}.
  - intros U V HUV [W [HW HU]]. exists W. split; [exact HW |].
    intro x. rewrite <- HU. symmetry. apply HUV.
  - intros U [V [HV HUV]] x y Hxy Hx. apply (proj2 (HUV y)).
    exact (adm_up G V HV _ _ Hxy (proj1 (HUV x) Hx)).
  - intros U [V [HV HUV]]. apply (proj2 (HUV prune_expl)). apply (adm_expl G V HV).
  - exists (set_top F). split; [apply adm_top | intro x; reflexivity].
  - exists (set_bot F). split; [apply adm_bot |]. intro x. split.
    + intro H. change (x = prune_expl) in H. subst x. reflexivity.
    + intro H. apply prune_world_ext. exact H.
  - intros U V [U' [HU HU']] [V' [HV HV']].
    exists (set_meet F U' V'). split; [apply adm_meet; assumption |].
    intro x. unfold set_meet, prune_restrict. rewrite HU', HV'. reflexivity.
  - intros U V [U' [HU HU']] [V' [HV HV']].
    exists (set_join F U' V'). split; [apply adm_join; assumption |].
    intro x. unfold set_join, prune_restrict. rewrite HU', HV'. reflexivity.
  - intros U V [U' [HU HU']] [V' [HV HV']].
    exists (set_imp F U' V'). split; [apply adm_imp; assumption |].
    intro x. unfold prune_restrict at 1. rewrite (prune_imp U' V' HU HV x).
    split; intros H y Hxy Hy.
    + apply (proj1 (HV' y)). apply (H y Hxy). apply (proj2 (HU' y)). exact Hy.
    + apply (proj2 (HV' y)). apply (H y Hxy). apply (proj1 (HU' y)). exact Hy.
  - intros U [V [HV HUV]]. exists (set_box F V). split; [apply adm_box; exact HV |].
    intro x. unfold prune_restrict at 1. rewrite (prune_box V HV x).
    split; intros H y Hxy z Hyz.
    + apply (proj1 (HUV z)). exact (H y Hxy z Hyz).
    + apply (proj2 (HUV z)). exact (H y Hxy z Hyz).
  - intros U [V [HV HUV]]. exists (set_diamond F V).
    split; [apply adm_diamond; exact HV |].
    intro x. unfold prune_restrict at 1. rewrite (prune_diamond V HV x).
    split; intros H y Hxy; destruct (H y Hxy) as [z [Hyz Hz]];
      exists z; split; [exact Hyz | |exact Hyz |].
    + apply (proj1 (HUV z)). exact Hz.
    + apply (proj2 (HUV z)). exact Hz.
Defined.

(** ** Algebra, truth and validity after pruning

    Restriction gives a homomorphism onto the pruned algebra by the
    definition of admissibility. It is injective because each original
    world has a retained representative in its cluster. The resulting
    isomorphism transports validity. *)

Definition prune_aset (U : admissible_set G) : admissible_set prune_general_frame :=
  exist _ (prune_restrict (aset_holds U))
    (ex_intro _ (aset_holds U)
      (conj (aset_admissible U) (fun x => iff_refl _))).

Definition prune_algebra_hom :
  alg_hom (general_algebra G) (general_algebra prune_general_frame).
Proof.
  refine (@Build_alg_hom (general_algebra G) (general_algebra prune_general_frame)
    prune_aset _ _ _ _ _ _ _).
  - apply admissible_set_ext. intro x. reflexivity.
  - apply admissible_set_ext. intro x. split.
    + intro H. apply prune_world_ext. exact H.
    + intro H. change (x = prune_expl) in H. subst x. reflexivity.
  - intros U V. apply admissible_set_ext. intro x. reflexivity.
  - intros U V. apply admissible_set_ext. intro x. reflexivity.
  - intros U V. apply admissible_set_ext. intro x.
    apply prune_imp; apply aset_admissible.
  - intro U. apply admissible_set_ext. intro x. apply prune_box. apply aset_admissible.
  - intro U. apply admissible_set_ext. intro x. apply prune_diamond. apply aset_admissible.
Defined.

Definition prune_algebra_isomorphism :
  alg_isomorphism (general_algebra G) (general_algebra prune_general_frame).
Proof.
  refine {| iso_hom := prune_algebra_hom |}.
  - intros U V Heq. apply admissible_set_ext. intro x.
    destruct (prune_representative x) as [y Hy].
    rewrite (prune_admissible_cluster _ (aset_admissible U) _ _ Hy),
      (prune_admissible_cluster _ (aset_admissible V) _ _ Hy).
    change (aset_holds (prune_aset U) y <-> aset_holds (prune_aset V) y).
    change (prune_aset U = prune_aset V) in Heq. rewrite Heq. reflexivity.
  - intros [U [V [HV HUV]]]. exists (exist _ V HV).
    apply admissible_set_ext. intro x. symmetry. apply HUV.
Defined.

(** Restricting the valuation preserves forcing at every retained world.
    Combining this with a cluster representative transfers the entire
    theory of an arbitrary original world in [prune_model_transfer]. *)

Definition prune_valuation (V : general_valuation G) :
  general_valuation prune_general_frame := fun p => prune_aset (V p).

Theorem prune_truth (V : general_valuation G) (φ : form) (x : prune_world) :
  forces (general_model (prune_valuation V)) x φ <->
  forces (general_model V) (prune_inclusion x) φ.
Proof.
  rewrite <- (general_algebra_truth prune_general_frame (prune_valuation V) φ x),
    <- (general_algebra_truth G V φ (prune_inclusion x)).
  change (aset_holds (alg_eval (general_algebra prune_general_frame)
      (fun p => hom_map prune_algebra_hom (V p)) φ) x <->
    aset_holds (hom_map prune_algebra_hom (alg_eval (general_algebra G) V φ)) x).
  rewrite alg_hom_eval. reflexivity.
Qed.

Theorem prune_validity (φ : form) :
  general_valid G φ <-> general_valid prune_general_frame φ.
Proof.
  rewrite !general_valid_iff_alg_valid.
  apply (alg_isomorphism_validity prune_algebra_isomorphism).
Qed.

Theorem prune_model_transfer (V : general_valuation G) (x : @nodes F) :
  exists (U : general_valuation prune_general_frame) (y : @nodes prune_frame),
    forall φ, forces (general_model U) y φ <-> forces (general_model V) x φ.
Proof.
  destruct (prune_representative x) as [y Hy].
  exists (prune_valuation V), y. intro φ. rewrite prune_truth.
  symmetry. exact (prune_admissible_cluster _ (forces_admissible G V φ) _ _ Hy).
Qed.

(** ** Semi-descriptiveness of the pruned frame

    D1 passes to the subframe by restricting a separating admissible set.
    For D2' we compare the positive and negative tests on modal successors
    before and after restriction. The retained worlds were chosen to have
    signed-closed successor sets. *)

Lemma prune_D1 : condition_D1 prune_general_frame.
Proof.
  intros x y Hnot.
  destruct (descriptive_D1 G HD (prune_inclusion x) (prune_inclusion y) Hnot)
    as [U [HU [Hx Hy]]].
  exists (prune_restrict U). split.
  - exists U. split; [exact HU | intro z; reflexivity].
  - split; assumption.
Qed.

Lemma prune_tail_positive (x : prune_world) U : admissible G U ->
  (forall y, @mreachable F (prune_inclusion x) y -> U y) <->
  (forall y, @mreachable prune_frame x y -> prune_restrict U y).
Proof.
  intro HU. split.
  - intros H y Hy. exact (H (prune_inclusion y) Hy).
  - intros H y Hy. destruct (prune_representative y) as [z Hz].
    apply (proj2 (prune_admissible_cluster U HU y (prune_inclusion z) Hz)).
    apply H. exact (descriptive_D2 G HD (prune_inclusion x) y
      (prune_inclusion z) Hy Hz).
Qed.

Lemma prune_tail_negative (x : prune_world) U : admissible G U ->
  (forall y, @mreachable F (prune_inclusion x) y -> ~ U y) <->
  (forall y, @mreachable prune_frame x y -> ~ prune_restrict U y).
Proof.
  intro HU. split.
  - intros H y Hy. exact (H (prune_inclusion y) Hy).
  - intros H y Hy HUy. destruct (prune_representative y) as [z Hz].
    apply (H z).
    + exact (descriptive_D2 G HD (prune_inclusion x) y (prune_inclusion z) Hy Hz).
    + apply (proj1 (prune_admissible_cluster U HU y (prune_inclusion z) Hz)). exact HUy.
Qed.

Lemma prune_D2p : condition_D2p prune_general_frame.
Proof.
  intros x y. split; [apply signed_hull_includes |].
  intro H. apply (proj2 (proj2_sig x (prune_inclusion y))).
  intros U HU.
  assert (HUr : admissible prune_general_frame (prune_restrict U)).
  { exists U. split; [exact HU | intro z; reflexivity]. }
  specialize (H (prune_restrict U) HUr). split; intro Hsub.
  - apply (proj1 H). apply (proj1 (prune_tail_positive x U HU)). exact Hsub.
  - apply (proj2 H). apply (proj1 (prune_tail_negative x U HU)). exact Hsub.
Qed.

(** To transfer compactness (D3), lift signed tests to the original frame.
    Finite satisfiability transfers by translating one finite list at a
    time. Original compactness supplies a world satisfying every lifted
    test, and a retained world in its cluster agrees on all of them. *)

Definition prune_test_lift (T : signed_set prune_frame -> Prop)
    (t : signed_set F) : Prop :=
  admissible G (fst t) /\ exists U,
    T (U, snd t) /\ forall x, U x <-> fst t (prune_inclusion x).

Lemma prune_tests_finite (T : signed_set prune_frame -> Prop) :
  finite_satisfiable T -> finite_satisfiable (prune_test_lift T).
Proof.
  intros Hfinite ts Hts.
  assert (Htranslate : exists us : list (signed_set prune_frame),
    (forall u, In u us -> T u) /\
    forall x, (forall u, In u us -> test_holds u x) ->
      forall t, In t ts -> test_holds t (prune_inclusion x)).
  { induction ts as [|[V sign] ts IH].
    - exists []. split; [intros u Hu; inversion Hu |].
      intros x H t Ht. inversion Ht.
    - destruct (Hts (V, sign) (or_introl eq_refl)) as [HV [U [HT HUV]]].
      destruct (IH (fun t Ht => Hts t (or_intror Ht))) as [us [Hus Htransfer]].
      exists ((U, sign) :: us). split.
      + intros u [<- | Hu]; [exact HT | apply Hus; exact Hu].
      + intros x Hsat t [<- | Ht].
        * specialize (Hsat (U, sign) (or_introl eq_refl)).
          destruct sign; cbn [test_holds] in *.
          -- apply (proj1 (HUV x)). exact Hsat.
          -- intro H. apply Hsat. apply (proj2 (HUV x)). exact H.
        * apply Htransfer; [|exact Ht]. intros u Hu. apply Hsat. right. exact Hu. }
  destruct Htranslate as [us [Hus Htransfer]].
  destruct (Hfinite us Hus) as [x Hx].
  exists (prune_inclusion x). apply Htransfer. exact Hx.
Qed.

Lemma prune_D3 : condition_D3 prune_general_frame.
Proof.
  intros T Hadmissible Hfinite.
  destruct (descriptive_D3 G HD (prune_test_lift T)
    (fun t Ht => proj1 Ht) (prune_tests_finite T Hfinite)) as [x Hx].
  destruct (prune_representative x) as [y Hy]. exists y.
  intros [U sign] HT. destruct (Hadmissible (U, sign) HT) as [V [HV HUV]].
  assert (Hlift : prune_test_lift T (V, sign)).
  { split; [exact HV | exists U; split; assumption]. }
  specialize (Hx (V, sign) Hlift).
  pose proof (prune_admissible_cluster V HV x (prune_inclusion y) Hy) as Hcluster.
  destruct sign; cbn [test_holds] in *.
  - apply (proj2 (HUV y)). apply (proj1 Hcluster). exact Hx.
  - intro HU. apply Hx. apply (proj2 Hcluster). apply (proj1 (HUV y)). exact HU.
Qed.

(** For D4' take the intersection of the admissible sets boxed at [x].
    This set is signed-closed, saturated and compatible with [x]. D4 of
    the original frame realises it in the cluster of [x], and signed
    closure ensures that the realising world survives pruning. *)

Definition prune_box_tail (x : @nodes F) (y : @nodes F) : Prop :=
  forall U, admissible G U -> set_box F U x -> U y.

Lemma prune_box_tail_closed x : signed_closed G (prune_box_tail x).
Proof.
  intro y. split; [apply signed_hull_includes |].
  intros H U HU Hbox. apply (proj1 (H U HU)).
  intros z Hz. exact (Hz U HU Hbox).
Qed.

Lemma prune_box_tail_saturated x : saturated (prune_box_tail x).
Proof.
  intros y z Hy [Hyz Hzy] U HU Hbox.
  exact (adm_up G U HU y z Hyz (Hy U HU Hbox)).
Qed.

Lemma prune_box_tail_compatible x : compatible_tail G x (prune_box_tail x).
Proof.
  split.
  - intros U HU Hbox y Hy. exact (Hy U HU Hbox).
  - intros U HU Hdiamond.
    destruct (Hdiamond x (@ireach_refl F x)) as [y [Hxy Hy]].
    exists y. split; [|exact Hy]. intros V HV Hbox.
    exact (Hbox x (@ireach_refl F x) y Hxy).
Qed.

Lemma prune_D4p : condition_D4p prune_general_frame.
Proof.
  intro x.
  destruct (descriptive_D4 G HD (prune_inclusion x)
    (prune_box_tail (prune_inclusion x))
    (prune_box_tail_saturated _) (prune_box_tail_compatible _))
    as [y [[Hcluster Htail] Hunique]].
  assert (Hy : signed_closed G (@mreachable F y)).
  { intro z. rewrite Htail, (signed_hull_ext G _ _ Htail).
    apply prune_box_tail_closed. }
  exists (exist _ y Hy). split; [exact Hcluster |]. intro z.
  change (@mreachable F y (prune_inclusion z) <->
    forall U, admissible prune_general_frame U -> set_box prune_frame U x -> U z).
  rewrite Htail. split.
  - intros H U [V [HV HUV]] Hbox. apply (proj2 (HUV z)).
    apply (H V HV). apply (proj2 (prune_box V HV x)).
    intros w Hxw t Hwt. apply (proj1 (HUV t)). exact (Hbox w Hxw t Hwt).
  - intros H U HU Hbox.
    apply (H (prune_restrict U)).
    + exists U. split; [exact HU | intro w; reflexivity].
    + apply (proj1 (prune_box U HU x)). exact Hbox.
Qed.

Theorem prune_semi_descriptive : semi_descriptive prune_general_frame.
Proof.
  constructor; [exact prune_D1 | exact prune_D2p | exact prune_D3 | exact prune_D4p].
Qed.

End Pruning.
