From Stdlib Require Import Arith Lia Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Complepth Require Import general_epth_completeness.
From Complepth.SL.limit Require Import Diamond_density_algebra Diamond_density_interpretation.

(** * Changing the forbidden set at a fixed point

    To make diamond of the atom fail away from E, it suffices to find
    one intuitionistic future whose modal successors all miss the atom.
    Keep the point theory fixed and choose a forbidden set whose formulas
    together cover all points of the countervaluation. *)

Local Definition excluding_future (x : density_point) (s : ep_theory density_axioms) :=
  exists t, pt density_axioms t = density_point_theory x /\ cireach density_axioms s t /\
    forall u, cmreach density_axioms t u -> forall y,
      pt density_axioms u = density_point_theory y -> ~ density_countervaluation y.

Local Lemma future_with_cover x s t :
  pt density_axioms s = density_point_theory x ->
  pt density_axioms t = density_point_theory x ->
  (forall y, density_countervaluation y ->
     exists A, uds density_axioms t A /\ density_eval A y) ->
  excluding_future x s.
Proof.
  intros Hs Ht Hcover. exists t. split; [exact Ht |]. split.
  - unfold cireach. rewrite Hs, Ht. intros A HA. exact HA.
  - intros u [_ Havoid] y Hu Hy.
    destruct (Hcover y Hy) as [A [HA Hvalue]].
    apply (Havoid A HA). rewrite Hu. exact Hvalue.
Qed.

(** * Futures over the finite points B_n and C_n

    Forbid one formula naming the complement of B_n. Its diamond fails
    at both points of index n, so either point admits this forbidden set.
    Only B_n can occur at a modal successor, and the atom is false there. *)

Local Lemma without_a_clopen n : density_clopen (density_without_a n).
Proof.
  exists (S n). intros m Hm. unfold density_without_a.
  split; split; intros _ Heq; inversion Heq; lia.
Qed.

Local Lemma finite_excluding_future x n s :
  x = density_a n \/ x = density_b n ->
  pt density_axioms s = density_point_theory x -> excluding_future x s.
Proof.
  intros Hx Hs.
  destruct (density_name_exists _ (without_a_clopen n)) as [A HA].
  assert (Href : ~ density_point_theory x (◊ A)).
  { intro H. apply (proj1 (HA (density_a n))); [|reflexivity].
    destruct Hx as [-> | ->]; exact (proj1 H). }
  pose (t := singleton_uds_ep_theory density_axioms (density_point_theory x)
    (density_point_closed x) (density_point_prime x) A Href).
  apply (future_with_cover x s t); [exact Hs | reflexivity |].
  intros y Hy. exists A. split; [apply In_singleton |].
  apply (proj2 (HA y)), density_countervaluation_without_a, Hy.
Qed.

(** * Futures over the limit points B∞ and C∞

    Take the clopens (1, ℕ, {0,...,n}) from “The limits of canonicity”,
    the appendix to Canonicity chronicles for constructive modal logics
    by de Groot, Padhiar and Shillito. As n grows
    they cover the countervaluation, and each omits C∞, so its diamond
    fails at both limits. Forbid all formulas denoting one of these
    clopens. Disjoining two such formulas denotes the larger clopen and
    gives the upper bound needed for directedness. *)

Local Definition limit_prefix (n : nat) (y : density_point) : Prop :=
  match y with
  | density_b k => k <= n
  | density_binf => False
  | _ => True
  end.

Local Lemma limit_prefix_clopen n : density_clopen (limit_prefix n).
Proof. exists (S n). intros m Hm. split; cbn; [tauto | lia]. Qed.

Local Definition limit_forbidden (A : form) : Prop :=
  exists n, forall y, density_eval A y <-> limit_prefix n y.

Local Lemma limit_forbidden_directed : directed density_axioms limit_forbidden.
Proof.
  intros A B [n HA] [m HB]. exists (A ∨ B). split.
  - exists (Nat.max n m). intro y.
    change (density_eval A y \/ density_eval B y <-> limit_prefix (Nat.max n m) y).
    rewrite HA, HB. destruct y; cbn; try tauto; lia.
  - split; [apply ND_OrI1 | apply ND_OrI2]; apply Id, In_singleton.
Qed.

Local Lemma limit_excluding_future x s :
  x = density_ainf \/ x = density_binf ->
  pt density_axioms s = density_point_theory x -> excluding_future x s.
Proof.
  intros Hx Hs.
  assert (Hname : forall n, exists A, forall y, density_eval A y <-> limit_prefix n y).
  { intro n. apply density_name_exists, limit_prefix_clopen. }
  assert (Href : forall A, limit_forbidden A -> ~ density_point_theory x (◊ A)).
  { intros A [n HA] H. apply (proj1 (HA density_binf)).
    destruct Hx as [-> | ->]; exact (proj2 H). }
  assert (Hnonempty : (forall A, ~ limit_forbidden A) -> density_point_theory x (◊ ⊥)).
  { intro Hempty. exfalso. destruct (Hname 0) as [A HA]. apply (Hempty A).
    exists 0. exact HA. }
  pose (t := Build_ep_theory density_axioms (density_point_theory x) limit_forbidden
    (density_point_closed x) (density_point_prime x) limit_forbidden_directed Href Hnonempty).
  apply (future_with_cover x s t); [exact Hs | reflexivity |].
  intros y Hy.
  assert (Hcovered : exists n, limit_prefix n y).
  { destruct Hy as [-> | [k ->]]; [exists 0; exact I | exists k; apply Nat.le_refl]. }
  destruct Hcovered as [n Hn]. destruct (Hname n) as [A HA].
  exists A. split; [exists n; exact HA | apply (proj2 (HA y)), Hn].
Qed.

Lemma density_nonroot_future x s :
  pt density_axioms s = density_point_theory x -> x <> density_root ->
  exists t, pt density_axioms t = density_point_theory x /\ cireach density_axioms s t /\
    forall u, cmreach density_axioms t u -> forall y,
      pt density_axioms u = density_point_theory y -> ~ density_countervaluation y.
Proof.
  intros Hs Hnonroot. change (excluding_future x s).
  destruct x as [|n| |n|].
  - contradiction.
  - apply (finite_excluding_future (density_a n) n); [left; reflexivity | exact Hs].
  - apply (limit_excluding_future density_ainf); [left; reflexivity | exact Hs].
  - apply (finite_excluding_future (density_b n) n); [right; reflexivity | exact Hs].
  - apply (limit_excluding_future density_binf); [right; reflexivity | exact Hs].
Qed.
