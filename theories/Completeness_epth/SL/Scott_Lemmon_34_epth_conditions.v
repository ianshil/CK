(** * Canonicity of the three-quarter Scott--Lemmon schemes

    With no final diamond, the two paths in the frame condition must meet
    at the target itself. We first construct the required worlds for an
    arbitrary set of Hilbert axioms, then use the scheme to establish the
    hypotheses of that construction. *)

From Stdlib Require Import Ensembles Logic.Classical_Prop.
From Syntax Require Import im_syntax Scott_Lemmon_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_sem.
From Complepth Require Import general_epth_completeness epth_canonicity.
From Complepth Require Export Scott_Lemmon_conditions.
From Complepth Require Import Scott_Lemmon_34_one_diamond_frame.

(** ** Reaching a proper target

    The formulas missing from the target prime theory form an upward directed
    set. If two formulas are missing, primeness makes their disjunction
    missing as well. This supplies the common upper bounds used at each
    stage of the game. *)

Section Three_Quarter_Canonical_Conditions.
Variable AdAx : form -> Prop.

(* Avoidance of every boxed missing formula puts the entire n-fold box
   inverse inside the target prime theory. The zero-path case requires a future,
   whereas positive paths use the proper-target factorisation lemma. *)

Lemma sl34_terminal_from_avoidance n (v s : ep_theory AdAx) :
  ~ pt AdAx v ⊥ ->
  (forall A, ~ pt AdAx v A -> ~ pt AdAx s (slf_box n A)) ->
  Scott_Lemmon_terminal (CF AdAx) n 0 v s.
Proof.
  intros Hproper Havoid.
  assert (Hinc : Included _ (slf_inverse n (pt AdAx s)) (pt AdAx v)).
  { intros A HA. apply NNPP. intro Hnot. exact (Havoid A Hnot HA). }
  destruct n as [|n].
  - exists v, v. split.
    + exact Hinc.
    + split; reflexivity.
  - exists (ep_theory_of_prime_theory AdAx (pt AdAx s)
      (pt_closed AdAx s) (pt_prime AdAx s)), v.
    split; [intros A HA; exact HA |]. split; [|reflexivity].
    apply slf_inverse_path; [exact Hproper | exact Hinc].
Qed.

(* At each initial diamond, choose a future with the same prime theory and
   put the remaining modal formulas in its directed set. Every modal
   successor then omits those formulas, as required for the next round. *)

Lemma sl34_game_from_refusal m n (v s : ep_theory AdAx) :
  ~ pt AdAx v ⊥ ->
  (forall A, ~ pt AdAx v A ->
    ~ pt AdAx s (slf_dia m (slf_box n A))) ->
  Scott_Lemmon_game (CF AdAx) m
    (Scott_Lemmon_terminal (CF AdAx) n 0 v) s.
Proof.
  revert s. induction m as [|m IH]; intros s Hproper Href.
  - apply sl34_terminal_from_avoidance; assumption.
  - set (K := fun C => exists A, ~ pt AdAx v A /\
      C = slf_dia m (slf_box n A)).
    assert (HKne : exists C, K C).
    { exists (slf_dia m (slf_box n ⊥)), ⊥. auto. }
    assert (HK : directed AdAx K).
    { intros C D [A [HA ->]] [B [HB ->]].
      exists (slf_dia m (slf_box n (A ∨ B))). split.
      - exists (A ∨ B). split; [|reflexivity]. intro Hor.
        destruct (pt_prime AdAx v A B Hor); contradiction.
      - split; apply slf_dia_monotone, slf_box_monotone;
          [apply ND_OrI1 | apply ND_OrI2]; apply Id, In_singleton. }
    assert (HR : forall C, K C -> ~ pt AdAx s (◊ C)).
    { intros C [A [HA ->]]. exact (Href A HA). }
    assert (HE : (forall C, ~ K C) -> pt AdAx s (◊ ⊥)).
    { intro H. destruct HKne as [C HC]. exfalso. exact (H C HC). }
    pose (s' := Build_ep_theory AdAx (pt AdAx s) K
      (pt_closed AdAx s) (pt_prime AdAx s) HK HR HE).
    exists s'. split; [intros A HA; exact HA |]. intros t Hst.
    apply IH; [exact Hproper |]. intros A HA. apply (proj2 Hst).
    exists A. auto.
Qed.

End Three_Quarter_Canonical_Conditions.

(** ** The scheme on the canonical frame

    For a [k]-step path from [w] to a proper target [v], the added axiom at
    [w] rules out each antecedent instance whose argument is missing at [v].
    This gives the game constructed above. An exploding target satisfies
    the other disjunct of the frame condition immediately. *)

Section Three_Quarter_Extension.
Variable AdAx : form -> Prop.
Variables m n k : nat.
Local Abbreviation Extended := (extend_with_scheme AdAx (Scott_Lemmon_34 m n k)).

Theorem CF_Scott_Lemmon_34_frame :
  Scott_Lemmon_34_frame_condition (CF Extended) m n k.
Proof.
  intros w v Hwv.
  destruct (classic (pt Extended v ⊥)) as [Hbot | Hproper].
  - left. apply pt_bot_expl in Hbot. exact Hbot.
  - right. apply sl34_game_from_refusal; [exact Hproper |].
    intros A HA Hbad. apply HA, (slf_path_boxes Extended k w v Hwv A).
    apply (pt_closed Extended w). eapply MP.
    + exact (added_scheme_axiom AdAx (Scott_Lemmon_34 m n k) (pt Extended w) A).
    + apply Id, Hbad.
Qed.

Theorem CF_valid_Scott_Lemmon_34 :
  forall A, fvalid (CF Extended) (Scott_Lemmon_34 m n k A).
Proof.
  apply sufficient_Scott_Lemmon_34.
  - apply CF_backward_confluent.
  - apply CF_Scott_Lemmon_34_frame.
Qed.

End Three_Quarter_Extension.

Theorem Scott_Lemmon_34_canonical m n k :
  canonical (Scott_Lemmon m n k 0 (# 0)).
Proof.
  apply (canonical_from_scheme_extension (Scott_Lemmon_34 m n k)).
  - intro A. unfold Scott_Lemmon_34. apply Scott_Lemmon_subst.
  - intro AdAx. apply CF_valid_Scott_Lemmon_34.
Qed.

Print Assumptions CF_Scott_Lemmon_34_frame.
Print Assumptions CF_valid_Scott_Lemmon_34.
Print Assumptions Scott_Lemmon_34_canonical.
