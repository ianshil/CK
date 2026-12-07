(** * The canonical frame condition for one final diamond

    The common endpoint must now be a modal successor of the target [v].
    The residual directed set of [v] determines which formulas to omit
    when constructing that successor. The argument works without Cd. *)

From Stdlib Require Import List Bool Ensembles Logic.Classical_Prop.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_sem.
From Complepth Require Import general_epth_completeness epth_canonicity.
From Complepth Require Export Scott_Lemmon_conditions.
From Syntax Require Export Scott_Lemmon_syntax.
From Complepth Require Import Scott_Lemmon_34_one_diamond.
Import ListNotations.

(** ** The alternating frame condition

    These names specialise the paths, game, and terminal condition of
    [Scott_Lemmon_conditions] to the one-diamond case. *)

Definition slf_path := Scott_Lemmon_path.
Definition slf_game := Scott_Lemmon_game.

Definition slf_terminal (F : frame) n (v z : @nodes F) : Prop :=
  Scott_Lemmon_terminal F n 1 v z.

Definition slf_one_diamond_frame (F : frame) m n k : Prop :=
  Scott_Lemmon_34_one_diamond_frame_condition F m n k.

(* For m = 2, the non-exploding alternative expands to:
   exists w1 >= w, forall z1 with w1 R z1,
   exists w2 >= z1, forall z2 with w2 R z2,
   exists u >= z2 and u', u R^n u' and v R u'.
   Every existential choice may depend on the earlier universal choices. *)

(** ** Constructing modal paths between ep-theories

    Boxes propagate forward along a canonical modal path. In the other
    direction, inclusion of the iterated box inverse in a proper target
    theory lets us build a positive-length path from the ep-theory of the
    source prime theory. *)

Section Canonical_Geometry.
Variable AdAx : form -> Prop.

Lemma slf_path_boxes k s t : slf_path (CF AdAx) k s t ->
  forall A, pt AdAx s (slf_box k A) -> pt AdAx t A.
Proof.
  revert s. induction k as [|k IH]; cbn; intros s H A HA.
  - subst t. exact HA.
  - destruct H as [u [Hsu Hut]]. apply (IH u Hut A), (proj1 Hsu), HA.
Qed.

(* For a proper target, the minimal EP-theory supplies a genuine pure R^n path.
   The zero-step case is deliberately excluded: inclusion alone gives a future. *)

Lemma slf_inverse_path n G (HG : closed AdAx G) (PG : prime G) t :
  ~ pt AdAx t ⊥ ->
  Included _ (slf_inverse (S n) G) (pt AdAx t) ->
  slf_path (CF AdAx) (S n) (ep_theory_of_prime_theory AdAx G HG PG) t.
Proof.
  revert G HG PG. induction n as [|n IH]; intros G HG PG Hproper Hinc.
  - cbn. exists t. split; [|reflexivity]. split; [exact Hinc |].
    intros A [-> Hnot]. exact Hproper.
  - set (K := fun C => exists A, ~ pt AdAx t A /\ C = slf_box (S n) A).
    assert (HKne : exists C, K C).
    { exists (slf_box (S n) ⊥), ⊥. auto. }
    assert (HK : directed AdAx K).
    { intros C D [A [HA ->]] [B [HB ->]].
      exists (slf_box (S n) (A ∨ B)). split.
      - exists (A ∨ B). split; [|reflexivity]. intro H.
        destruct (pt_prime AdAx t A B H); contradiction.
      - split; apply slf_box_monotone; [apply ND_OrI1 | apply ND_OrI2];
        apply Id, In_singleton. }
    assert (Hcons : ~ pair_extCKH_prv AdAx (box_inverse G) K).
    { intro Hbad. destruct (directed_pair_compression AdAx _ _ HK HKne Hbad)
        as [C [[A [HA ->]] HC]].
      apply HA, Hinc. apply HG. apply K_rule in HC.
      eapply extCKH_monot; [exact HC |].
      intros X [Y [HY ->]]. exact HY. }
    destruct (Lindenbaum_pair AdAx _ _ Hcons) as [D [HGD [HD [PD Hdisj]]]].
    pose proof (prime_of_quasi_prime D PD) as PD'.
    assert (Havoid : forall C, K C -> ~ D C).
    { apply (pair_underivable_disjoint AdAx), Hdisj. }
    assert (HDproper : ~ D ⊥).
    { intro HB. destruct HKne as [C HC]. apply (Havoid C HC), HD, ND_BotE, Id, HB. }
    pose (u := ep_theory_of_prime_theory AdAx D HD PD').
    cbn. exists u. split.
    + split; [exact HGD |]. intros A [-> Hnot]. exact HDproper.
    + apply (IH D HD PD' Hproper). intros A HA. apply NNPP. intro Hnot.
      apply (Havoid (slf_box (S n) A)); [exists A; auto | exact HA].
Qed.

(** ** A common successor and the preceding game

    A prime extension combines the [n]-fold box inverse at [s] with the
    box inverse at [v], while omitting the directed set of [v]. It gives
    the common endpoint. Induction on [m] then constructs a future at each
    round whose modal successors omit the remaining residual instances. *)

Lemma slf_terminal_from_avoidance n v s :
  (exists A, uds AdAx v A) ->
  (forall A, sl_residual_uds AdAx v A -> ~ pt AdAx s (slf_box n A)) ->
  slf_terminal (CF AdAx) n v s.
Proof.
  intros Hne Havoid.
  assert (Hcons : ~ pair_extCKH_prv AdAx
    (Union _ (slf_inverse n (pt AdAx s)) (box_inverse (pt AdAx v))) (uds AdAx v)).
  { intro Hbad.
    destruct (directed_pair_compression AdAx _ _ (uds_directed AdAx v) Hne Hbad)
      as [C [HC Hprv]].
    destruct (residual_context AdAx (slf_inverse n (pt AdAx s))
      (box_inverse (pt AdAx v)) (box_inverse_closed AdAx _ (pt_closed AdAx v))
      _ _ Hprv) as [B [HB HBC]].
    - intros X HX. exact HX.
    - apply (Havoid (B → C)); [exists B, C; auto |].
      apply (slf_inverse_closed AdAx n _ (pt_closed AdAx s)), HBC. }
  destruct (Lindenbaum_pair AdAx _ _ Hcons) as [G [Hinc [HG [PG Hdisj]]]].
  pose proof (prime_of_quasi_prime G PG) as PG'.
  assert (Havoids : forall A, uds AdAx v A -> ~ G A).
  { apply (pair_underivable_disjoint AdAx), Hdisj. }
  assert (Hproper : ~ G ⊥).
  { intro HB. destruct Hne as [A HA]. apply (Havoids A HA), HG, ND_BotE, Id, HB. }
  pose (z := ep_theory_of_prime_theory AdAx G HG PG').
  assert (Hvz : cmreach AdAx v z).
  { split; [|exact Havoids]. intros A HA. apply Hinc. right. exact HA. }
  assert (Hvz_path : slf_path (CF AdAx) 1 v z).
  { exists z. split; [exact Hvz | reflexivity]. }
  destruct n as [|n].
  - exists z, z. split.
    + intros A HA. apply Hinc. left. exact HA.
    + split; [reflexivity | exact Hvz_path].
  - exists (ep_theory_of_prime_theory AdAx (pt AdAx s) (pt_closed AdAx s) (pt_prime AdAx s)), z.
    split; [intros A HA; exact HA |]. split; [|exact Hvz_path].
    apply slf_inverse_path; [exact Hproper |].
    intros A HA. apply Hinc. left. exact HA.
Qed.

Lemma slf_game_from_refusal m n v s :
  (exists A, uds AdAx v A) ->
  (forall A, sl_residual_uds AdAx v A ->
    ~ pt AdAx s (slf_dia m (slf_box n A))) ->
  slf_game (CF AdAx) m (slf_terminal (CF AdAx) n v) s.
Proof.
  revert s. induction m as [|m IH]; intros s Hne Href.
  - apply slf_terminal_from_avoidance; assumption.
  - set (K := fun C => exists A, sl_residual_uds AdAx v A /\
      C = slf_dia m (slf_box n A)).
    assert (HKne : exists C, K C).
    { destruct (sl_residual_nonempty AdAx v Hne) as [A HA].
      exists (slf_dia m (slf_box n A)), A. auto. }
    assert (HK : directed AdAx K).
    { intros C D [A [HA ->]] [B [HB ->]].
      destruct (sl_residual_directed AdAx v A B HA HB) as [E [HE [HAE HBE]]].
      exists (slf_dia m (slf_box n E)). split; [exists E; auto |].
      split; apply slf_dia_monotone, slf_box_monotone; assumption. }
    assert (HR : forall C, K C -> ~ pt AdAx s (◊ C)).
    { intros C [A [HA ->]]. exact (Href A HA). }
    assert (HE : (forall C, ~ K C) -> pt AdAx s (◊ ⊥)).
    { intro H. destruct HKne as [C HC]. exfalso. exact (H C HC). }
    pose (s' := Build_ep_theory AdAx (pt AdAx s) K
      (pt_closed AdAx s) (pt_prime AdAx s) HK HR HE).
    exists s'. split; [intros A HA; exact HA |]. intros t Hst.
    apply IH; [exact Hne |]. intros A HA. apply (proj2 Hst).
    exists A. auto.
Qed.

End Canonical_Geometry.

(** ** Applying the axiom at the start of the path

    An empty directed set at [v] makes the exploding world accessible.
    Otherwise the scheme at [w] and the [k]-step path to [v] give the
    refusals needed to construct the game. *)

Section One_Diamond_Frame.
Variable AdAx : form -> Prop.
Variables m n k : nat.

Local Abbreviation extended_axioms :=
  (extend_with_scheme AdAx (Scott_Lemmon_34_one_diamond m n k)).

Theorem CF_one_diamond_frame :
  Scott_Lemmon_34_one_diamond_frame_condition (CF extended_axioms) m n k.
Proof.
  intros w v Hwv.
  destruct (classic (exists A, uds extended_axioms v A)) as [Hne | Hempty].
  - right. apply slf_game_from_refusal; [exact Hne |]. intros A HA Hbad.
    apply (sl_residual_refuses extended_axioms v A HA),
      (slf_path_boxes extended_axioms k w v Hwv (◊ A)).
    apply (pt_closed extended_axioms w). eapply MP.
    + exact (added_scheme_axiom AdAx (Scott_Lemmon_34_one_diamond m n k) _ A).
    + apply Id, Hbad.
  - left. exists (cexpl extended_axioms). split; [|reflexivity].
    apply cmreach_expl_iff. intros A HA. apply Hempty. exists A. exact HA.
Qed.

(* Public family name alongside the earlier compatibility theorem name. *)

Theorem CF_Scott_Lemmon_34_one_diamond_frame :
  Scott_Lemmon_34_one_diamond_frame_condition (CF extended_axioms) m n k.
Proof. apply CF_one_diamond_frame. Qed.

End One_Diamond_Frame.

(** ** Semantic sufficiency on arbitrary backward-confluent frames

    The shared path and game lemmas specialise to a single modal successor
    of [v] forcing the argument of the final diamond. *)

Lemma slf_path_lift F : backward_confluent F ->
  forall n x y z, slf_path F n x y -> @ireachable F y z ->
  exists x', @ireachable F x x' /\ slf_path F n x' z.
Proof. apply Scott_Lemmon_path_lift. Qed.

Lemma slf_box_path (M : model) n A :
  forall w, forces M w (slf_box n A) ->
  forall u v, ireachable w u -> slf_path (@fra M) n u v -> forces M v A.
Proof. apply Scott_Lemmon_box_path. Qed.

Lemma slf_game_realize (M : model) m n v :
  forall w A, slf_game (@fra M) m (slf_terminal (@fra M) n v) w ->
  forces M w (slf_dia m (slf_box n A)) ->
  exists z, mreachable v z /\ forces M z A.
Proof.
  intros w A Hgame Hleft.
  destruct (Scott_Lemmon_game_realize M m n 1 v w A Hgame Hleft)
    as [z [Hvz Hz]].
  exists z. split; [apply Scott_Lemmon_path_one, Hvz | exact Hz].
Qed.

Lemma slf_box_pure_sufficient (M : model) : backward_confluent (@fra M) ->
  forall k A w,
  (forall u v, ireachable w u -> slf_path (@fra M) k u v -> forces M v A) ->
  forces M w (slf_box k A).
Proof. apply Scott_Lemmon_box_pure_sufficient. Qed.

Theorem sufficient_slf_one_diamond F m n k :
  backward_confluent F -> Scott_Lemmon_34_one_diamond_frame_condition F m n k ->
  forall A, fvalid F (Scott_Lemmon_34_one_diamond m n k A).
Proof. apply sufficient_Scott_Lemmon_34_one_diamond. Qed.

Print Assumptions CF_one_diamond_frame.
Print Assumptions CF_Scott_Lemmon_34_one_diamond_frame.
Print Assumptions sufficient_slf_one_diamond.
