From Stdlib Require Import Arith.PeanoNat Ensembles Logic.Classical_Prop.
From Syntax Require Import im_syntax Scott_Lemmon_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_sem.
From Complepth Require Import general_epth_completeness epth_canonicity.
From Complepth.SL.limit Require Import Diamond_density_interpretation
  Diamond_density_classification Diamond_density_frame Diamond_density_nonroot_futures.

Local Abbreviation world := (ep_theory density_axioms).
Local Abbreviation theory := (pt density_axioms).

(** * The countervaluation on the ep-theory canonical frame

    Transfer the algebraic countervaluation to the canonical frame of CK
    extended by density. On proper worlds only atom zero can hold, and
    it holds exactly over B∞ and the finite C_n. All atoms hold at the
    exploding world. The description of intuitionistic futures gives
    persistence. *)

Definition density_valuation (s : world) (p : nat) : Prop :=
  s = cexpl density_axioms \/
  (p = 0 /\ exists x, theory s = density_point_theory x /\ density_countervaluation x).

Definition density_countermodel : model.
Proof.
  refine {| fra := CF density_axioms; val := density_valuation |}.
  - intros s t Hst p [-> | [-> [x [Hs Hx]]]].
    + left. apply cireach_expl, Hst.
    + destruct (proj1 (density_futures x s t Hs) Hst) as [Ht | ->].
      * right. split; [reflexivity |]. exists x. auto.
      * left. reflexivity.
  - intro p. left. reflexivity.
Defined.

Lemma density_atom_at_point x (s : world) : theory s = density_point_theory x ->
  (forces density_countermodel s (# 0) <-> density_countervaluation x).
Proof.
  intro Hs. split.
  - intros [He | [_ [y [Hy HP]]]].
    + subst s. assert (Hbot : pt density_axioms (cexpl density_axioms) ⊥) by exact I.
      rewrite Hs in Hbot. contradiction.
    + assert (x = y).
      { apply density_points_separate. intro A. rewrite <- Hs, <- Hy. reflexivity. }
      now subst y.
  - intro HP. right. split; [reflexivity |]. exists x. auto.
Qed.

(** * Forcing the first diamond at the root

    At every world over E the forbidden set leaves some point of the
    countervaluation available as a modal successor. If it covers B∞,
    some forbidden formula also covers a finite B_n. It must then leave
    C_n uncovered, since a common upper bound of formulas covering both
    B_n and C_n would have its diamond in the root theory. Otherwise B∞
    itself is available. Combined with the excluding futures away from E,
    this characterises where the first diamond holds among point theories. *)

Local Lemma density_singleton_consequence x A B :
  extCKH_prv density_axioms (Singleton _ A) B ->
  density_eval A x -> density_eval B x.
Proof.
  intros Hpr HA. apply (density_point_closed x).
  eapply extCKH_monot; [exact Hpr |]. intros C HC. inversion HC; subst. exact HA.
Qed.

Local Lemma density_root_survivor (s : world) :
  theory s = density_point_theory density_root ->
  exists y, density_countervaluation y /\
    forall A, uds density_axioms s A -> ~ density_eval A y.
Proof.
  intro Hs. destruct (classic (exists A, uds density_axioms s A /\ density_eval A density_ainf))
    as [[A [HA Hinf]] | Havoid].
  - destruct (density_eval_clopen A) as [n Htail].
    assert (HAn : density_eval A (density_a n)).
    { apply (proj2 (proj1 (Htail n (Nat.le_refl n)))), Hinf. }
    exists (density_b n). split; [right; exists n; reflexivity |].
    intros B HB HBn. destruct (uds_directed density_axioms s A B HA HB)
      as [C [HC [HAC HBC]]].
    apply (uds_refuses density_axioms s C HC). rewrite Hs. exists n. split.
    + exact (density_singleton_consequence (density_a n) A C HAC HAn).
    + exact (density_singleton_consequence (density_b n) B C HBC HBn).
  - exists density_ainf. split; [left; reflexivity |].
    intros A HA Hinf. apply Havoid. exists A. auto.
Qed.

Lemma density_forces_diamond_at_point x (s : world) :
  theory s = density_point_theory x ->
  (forces density_countermodel s (◊ (# 0)) <-> x = density_root).
Proof.
  intro Hs. split.
  - intro Hdiamond. apply NNPP. intro Hnonroot.
    destruct (density_nonroot_future x s Hs Hnonroot) as [t [Ht [Hst Hblock]]].
    destruct (Hdiamond t Hst) as [u [Htu Hu]].
    destruct (proj1 (density_modal_successors x t u Ht) Htu) as [y [Hy _]].
    exact (Hblock u Htu y Hy (proj1 (density_atom_at_point y u Hy) Hu)).
  - intros -> t Hst.
    destruct (proj1 (density_futures density_root s t Hs) Hst) as [Ht | ->].
    + destruct (density_root_survivor t Ht) as [y [Hy Havoid]].
      pose (u := ep_theory_of_prime_theory density_axioms (density_point_theory y)
        (density_point_closed y) (density_point_prime y)).
      exists u. split.
      * apply (proj2 (density_modal_successors density_root t u Ht)).
        exists y. split; [reflexivity | exact Havoid].
      * apply (proj2 (density_atom_at_point y u eq_refl)), Hy.
    + exists (cexpl density_axioms). split.
      * apply cmreach_expl. reflexivity.
      * left. reflexivity.
Qed.

(** * Refuting the density axiom at a canonical world

    At a world over E, forbid a formula naming the singleton containing E.
    This rules out every modal successor over E, hence every successor
    forcing the first diamond. The world itself therefore refutes the
    second diamond while forcing the first. This witnesses failure of
    density on the canonical frame of its own extension. *)

Theorem density_counterworld :
  exists w, forces density_countermodel w (◊ (# 0)) /\
    ~ forces density_countermodel w (◊ (◊ (# 0))).
Proof.
  assert (Hcl : density_clopen density_root_set).
  { exists 0. intros n _. split; split; discriminate. }
  destruct (density_atom_name_exists _ Hcl) as [n Hname].
  set (q := # (S n)).
  assert (Href : ~ density_point_theory density_root (◊ q)).
  { intros [k [Ha _]]. apply (proj1 (Hname (density_a k))) in Ha. discriminate. }
  pose (w := singleton_uds_ep_theory density_axioms (density_point_theory density_root)
    (density_point_closed density_root) (density_point_prime density_root) q Href).
  exists w. split.
  - apply (proj2 (density_forces_diamond_at_point density_root w eq_refl)). reflexivity.
  - intro Htwice. destruct (Htwice w (cireach_refl density_axioms w)) as [t [Hwt Hdiamond]].
    destruct (proj1 (density_modal_successors density_root w t eq_refl) Hwt)
      as [y [Ht Havoid]].
    apply (proj1 (density_forces_diamond_at_point y t Ht)) in Hdiamond. subst y.
    apply (Havoid q (In_singleton form q)). apply (proj2 (Hname density_root)). reflexivity.
Qed.

Theorem density_canonical_frame_refutes_density :
  ~ fvalid (CF density_axioms) (Scott_Lemmon_density (# 0)).
Proof.
  intro Hvalid. destruct density_counterworld as [w [Honce Htwice]].
  exact (Htwice (Hvalid density_countermodel eq_refl w w (cireach_refl density_axioms w) Honce)).
Qed.

Theorem Diamond_density_not_canonical : ~ canonical (Scott_Lemmon_density (# 0)).
Proof.
  intro Hcanonical. apply density_canonical_frame_refutes_density.
  apply (Hcanonical density_schemes), In_singleton.
Qed.

Print Assumptions density_canonical_frame_refutes_density.
Print Assumptions Diamond_density_not_canonical.
