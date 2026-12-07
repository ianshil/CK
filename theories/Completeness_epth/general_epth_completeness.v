From Stdlib Require Import Ensembles Logic.Classical_Prop Logic.ProofIrrelevance.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From GHC Require Export extra_properties.
From Kripke Require Import kripke_sem.

Section general_epth_completeness.
Variable AdAx : form -> Prop.

(** * Enhanced prime theories and the exploding world

    De Groot, Padhiar and Shillito define an enhanced prime theory as a pair
    (Γ, I) in “A canonical model construction” in Canonicity chronicles for
    constructive modal logics. Here [pt] is the prime theory Γ, closed under
    derivability with the chosen additional axioms [AdAx], and [uds] is the
    upward directed set I. If [A] belongs to I, then [◊ A] is absent from Γ.
    If I is empty, Γ must contain [◊ ⊥]. The exploding world has every
    formula in Γ and is the unique world whose prime theory contains [⊥]. *)

Record ep_theory : Type := {
  pt : Ensemble form;
  uds : Ensemble form;
  pt_closed : closed AdAx pt;
  pt_prime : prime pt;
  uds_directed : directed AdAx uds;
  uds_refuses : forall A, uds A -> ~ pt (◊ A);
  empty_uds_diam_bot : (forall A, ~ uds A) -> pt (◊ ⊥)
}.

Lemma ep_theory_ext (s t : ep_theory) : pt s = pt t -> uds s = uds t -> s = t.
Proof.
  destruct s as [G I HG PG DI RI EI], t as [D J HD PD DJ RJ EJ].
  cbn. intros -> ->. f_equal; apply proof_irrelevance.
Qed.

Definition cexpl : ep_theory.
Proof.
  refine {| pt := AllForm; uds := Empty_set _ |}.
  - intros A HA. exact I.
  - intros A B H. left. exact I.
  - intros A B HA. inversion HA.
  - intros A HA. inversion HA.
  - intros H. exact I.
Defined.

Lemma pt_bot_all (s : ep_theory) : pt s ⊥ -> pt s = AllForm.
Proof. exact (closed_bot_all AdAx (pt s) (pt_closed s)). Qed.

Lemma pt_bot_expl (s : ep_theory) : pt s ⊥ -> s = cexpl.
Proof.
  intro HB. apply ep_theory_ext.
  - apply pt_bot_all. exact HB.
  - apply Extensionality_Ensembles. split; intros A HA.
    + exfalso. apply (uds_refuses s A HA). rewrite (pt_bot_all s HB). exact I.
    + inversion HA.
Qed.

(** * Extending a prime theory to an EP-theory

    A theory containing [◊ ⊥] admits the empty second component. Whenever
    [◊ A] is absent, the singleton containing [A] is an admissible second
    component. Taking [A] to be [⊥] covers every closed prime theory
    in which [◊ ⊥] is absent. *)

Definition empty_uds_ep_theory G (HG : closed AdAx G) (PG : prime G)
  (HB : G (◊ ⊥)) : ep_theory.
Proof.
  refine {| pt := G; uds := Empty_set _; pt_closed := HG; pt_prime := PG |}.
  - intros A B HA. inversion HA.
  - intros A HA. inversion HA.
  - intros H. exact HB.
Defined.

Definition singleton_uds_ep_theory G (HG : closed AdAx G) (PG : prime G)
  A (HA : ~ G (◊ A)) : ep_theory.
Proof.
  refine {| pt := G; uds := Singleton _ A; pt_closed := HG; pt_prime := PG |}.
  - intros B C HB HC. inversion HB; subst B. inversion HC; subst C.
    exists A. repeat split; try apply Id; try apply In_singleton.
  - intros B HB. inversion HB; subst. exact HA.
  - intro H. exfalso. apply (H A). apply In_singleton.
Defined.

(* For this EP-theory, I is empty when G contains diamond bottom
   and is the singleton containing bottom otherwise. *)

Definition ep_theory_of_prime_theory G (HG : closed AdAx G) (PG : prime G) : ep_theory.
Proof.
  refine {| pt := G; uds := fun A => A = ⊥ /\ ~ G (◊ ⊥);
            pt_closed := HG; pt_prime := PG |}.
  - intros A B [-> HA] [-> HB]. exists ⊥. repeat split; auto; apply Id; apply In_singleton.
  - intros A [-> HA]. exact HA.
  - intro H. apply NNPP. intro Hn. apply (H ⊥). split; auto.
Defined.

Definition minimal_ep_theory := ep_theory_of_prime_theory.

(** * Accessibility and backward confluence

    Intuitionistic accessibility is inclusion of prime theories. A modal
    successor must contain [A] for each [□ A] in the source theory and omit
    every formula in the source's upward directed set. These relations give
    the canonical frame [CF]. Its backward confluence lets us extend the
    source of a modal edge when its target grows. *)

Definition cireach (s t : ep_theory) : Prop := Included _ (pt s) (pt t).
Definition cmreach (s t : ep_theory) : Prop :=
  Included _ (box_inverse (pt s)) (pt t) /\
  forall A, uds s A -> ~ pt t A.

Lemma cireach_refl s : cireach s s.
Proof. intros A HA. exact HA. Qed.

Lemma cireach_trans s t u : cireach s t -> cireach t u -> cireach s u.
Proof. intros Hst Htu A HA. apply Htu, Hst, HA. Qed.

Lemma cireach_expl s : cireach cexpl s -> s = cexpl.
Proof. intro H. apply pt_bot_expl, H. exact I. Qed.

Lemma cmreach_expl s : cmreach cexpl s <-> s = cexpl.
Proof.
  split.
  - intros [H _]. apply pt_bot_expl, H. exact I.
  - intro H. subst s. split.
    + intros A HA. exact I.
    + intros A HA. inversion HA.
Qed.

Definition CF : frame :=
  {| nodes := ep_theory; expl := cexpl;
     ireachable := cireach; ireach_refl := cireach_refl;
     ireach_tran := cireach_trans; ireach_expl := cireach_expl;
     mreachable := cmreach; mreach_expl := cmreach_expl |}.

Lemma cmreach_expl_iff s : cmreach s cexpl <-> forall A, ~ uds s A.
Proof.
  split.
  - intros [_ H] A HA. exact (H A HA I).
  - intro H. split; [intros A HA; exact I |]. intros A HA. exfalso. apply (H A HA).
Qed.

Lemma CF_backward_confluent : backward_confluent CF.
Proof.
  intros s t u [Hbox Havoid] Htu.
  destruct (classic (pt s (◊ ⊥))) as [HB | HB].
  - exists (empty_uds_ep_theory (pt s) (pt_closed s) (pt_prime s) HB).
    split; [intros A HA; exact HA |]. split.
    + intros A HA. apply Htu, Hbox, HA.
    + intros A HA. inversion HA.
  - destruct (classic (pt u ⊥)) as [HU | HU].
    + exists cexpl. split.
      * intros A HA. exact I.
      * apply cmreach_expl, pt_bot_expl, HU.
    + exists (singleton_uds_ep_theory (pt s) (pt_closed s) (pt_prime s) ⊥ HB).
      split; [intros A HA; exact HA |]. split.
      * intros A HA. apply Htu, Hbox, HA.
      * intros A HA. inversion HA; subst. exact HU.
Qed.

(** * From underivability to a world of the canonical model

    Lindenbaum's lemma gives a closed prime theory extending the premises
    and omitting the underivable conclusion. We extend it to an EP-theory.
    In the canonical model [CM], membership in the prime theory already
    determines which atoms a world forces. *)

Lemma Lindenbaum_ep_theory A G : ~ extCKH_prv AdAx G A ->
  exists s : ep_theory, Included _ G (pt s) /\ ~ pt s A.
Proof.
  intro H. destruct (Lindenbaum AdAx G A H) as [D [HGD [HD [PD HDA]]]].
  pose proof (prime_of_quasi_prime D PD) as PD'.
  exists (ep_theory_of_prime_theory D HD PD'). split; [exact HGD |].
  intro HA. apply HDA, Id, HA.
Qed.

Definition cval (s : ep_theory) (p : nat) := pt s (# p).

Definition CM : model.
Proof.
  refine {| fra := CF; val := cval |}.
  - intros s t Hst p Hp. apply Hst, Hp.
  - intros p. exact I.
Defined.

(** * Witnesses for the modal forcing clauses

    A theory containing [◊ A] has a modal successor containing [A].
    When the upward directed set is inhabited, the Lindenbaum lemma for
    pairs supplies a successor that avoids the whole set. When it is empty,
    the exploding world suffices. To witness a missing [□ A], we move to
    an intuitionistic extension with a modal successor omitting [A]. *)

Lemma diamond_successor (s : ep_theory) A : pt s (◊ A) ->
  exists t : ep_theory, cmreach s t /\ pt t A.
Proof.
  intro HA. destruct (classic (exists B, uds s B)) as [Hne | Hempty].
  - assert (Hcons : ~ pair_extCKH_prv AdAx
      (Union _ (box_inverse (pt s)) (Singleton _ A)) (uds s)).
    { apply diamond_pair_consistent; [apply pt_closed | apply uds_directed |
        exact Hne | apply uds_refuses | exact HA]. }
    destruct (Lindenbaum_pair AdAx _ _ Hcons) as [G [HG [Hclosed [Hprime Havoid]]]].
    pose proof (prime_of_quasi_prime G Hprime) as PG.
    exists (ep_theory_of_prime_theory G Hclosed PG). split.
    + split.
      * intros B HB. apply HG. left. exact HB.
      * apply (pair_underivable_disjoint AdAx), Havoid.
    + apply HG. right. apply In_singleton.
  - exists cexpl. split; [|exact I]. apply cmreach_expl_iff.
    intros B HB. apply Hempty. exists B. exact HB.
Qed.

Lemma ep_theory_existence (s : ep_theory) : pt s (◊ ⊤) ->
  exists t : ep_theory, cmreach s t.
Proof.
  intro H. destruct (diamond_successor s ⊤ H) as [t [Hst _]]. exists t. exact Hst.
Qed.

Lemma box_counterexample (s : ep_theory) A : ~ pt s (□ A) ->
  exists u t : ep_theory, cireach s u /\ cmreach u t /\ ~ pt t A.
Proof.
  intro Hnot.
  assert (Hcons : ~ extCKH_prv AdAx (box_inverse (pt s)) A).
  { intro HD. apply Hnot, (box_inverse_closed AdAx _ (pt_closed s) A HD). }
  destruct (Lindenbaum_ep_theory A (box_inverse (pt s)) Hcons)
    as [t [Ht HnotA]].
  exists (ep_theory_of_prime_theory (pt s) (pt_closed s) (pt_prime s)), t.
  split; [intros B HB; exact HB |]. split; [|exact HnotA]. split.
  - exact Ht.
  - intros B [-> HB] Hbot. apply HnotA, (pt_closed t).
    apply ND_BotE, Id, Hbot.
Qed.

(** * The truth lemma

    Induction on the formula identifies forcing with membership in the
    world's prime theory. For a missing [◊ A], we keep that prime theory
    and take the singleton containing [A] as the second component. This
    gives an intuitionistic extension where every modal successor omits [A]. *)

Lemma truth_lemma : forall A (s : ep_theory), forces CM s A <-> pt s A.
Proof.
  induction A as [p| |A IHA B IHB|A IHA B IHB|A IHA B IHB|A IHA|A IHA];
    intro s.
  - reflexivity.
  - cbn. split.
    + intro H. subst s. exact I.
    + apply pt_bot_expl.
  - cbn. split.
    + intros [HA HB]. apply (pt_closed s), ND_AndI; apply Id.
      * apply IHA, HA.
      * apply IHB, HB.
    + intro H. split.
      * apply IHA, (pt_closed s). eapply ND_AndE1. apply Id, H.
      * apply IHB, (pt_closed s). eapply ND_AndE2. apply Id, H.
  - cbn. split.
    + intros [HA | HB]; apply (pt_closed s).
      * apply ND_OrI1, Id, IHA, HA.
      * apply ND_OrI2, Id, IHB, HB.
    + intro H. destruct (pt_prime s A B H) as [HA | HB].
      * left. apply IHA, HA.
      * right. apply IHB, HB.
  - cbn. split.
    + intro H. apply NNPP. intro Hnot.
      assert (Hcons : ~ extCKH_prv AdAx (Union _ (pt s) (Singleton _ A)) B).
      { intro HD. apply Hnot, (pt_closed s), extCKH_Deduction_Theorem, HD. }
      destruct (Lindenbaum_ep_theory B _ Hcons) as [t [Ht HnotB]].
      apply HnotB, IHB. apply (H t).
      * intros C HC. apply Ht. left. exact HC.
      * apply IHA, Ht. right. apply In_singleton.
    + intros H t Hst HA. apply IHB, (pt_closed t).
      eapply MP.
      * apply Id, Hst, H.
      * apply Id, IHA, HA.
  - cbn. split.
    + intro H. apply NNPP. intro Hnot.
      destruct (box_counterexample s A Hnot) as [u [t [Hsu [Hut HnotA]]]].
      apply HnotA, IHA. exact (H u Hsu t Hut).
    + intros H u Hsu t [Hut Havoid]. apply IHA, Hut, Hsu, H.
  - cbn. split.
    + intro H. apply NNPP. intro Hnot.
      pose (u := singleton_uds_ep_theory (pt s) (pt_closed s) (pt_prime s) A Hnot).
      assert (Hsu : cireach s u) by (intros B HB; exact HB).
      destruct (H u Hsu) as [t [[Hbox Havoid] HA]].
      apply (Havoid A).
      * apply In_singleton.
      * apply IHA, HA.
    + intros H u Hsu. destruct (diamond_successor u A (Hsu _ H)) as [t [Hut HA]].
      exists t. split; [exact Hut |]. apply IHA, HA.
Qed.

(** * Canonical countermodels and strong completeness

    The truth lemma turns a theory separating premises from conclusion into
    a world forcing all the premises and refuting the conclusion. Thus any
    class of frames containing [CF] gives strong completeness for [AdAx]. *)

Theorem canonical_countermodel G A : ~ extCKH_prv AdAx G A ->
  exists s : ep_theory, (forall B, G B -> forces CM s B) /\ ~ forces CM s A.
Proof.
  intro H. destruct (Lindenbaum_ep_theory A G H) as [s [Hsub Hnot]].
  exists s. split.
  - intros B HB. apply truth_lemma, Hsub, HB.
  - intro HA. apply Hnot, truth_lemma, HA.
Qed.

Variable ClassF : frame -> Prop.
Hypothesis CF_ClassF : ClassF CF.

Theorem QuasiCompleteness G A : ~ extCKH_prv AdAx G A ->
  ~ loc_conseq ClassF G A.
Proof.
  intros H Hvalid. destruct (canonical_countermodel G A H) as [s [HG Hnot]].
  apply Hnot. exact (Hvalid CM CF_ClassF s HG).
Qed.

Theorem Strong_Completeness G A : loc_conseq ClassF G A -> extCKH_prv AdAx G A.
Proof.
  intro H. apply NNPP. intro Hnot. exact (QuasiCompleteness G A Hnot H).
Qed.

End general_epth_completeness.
