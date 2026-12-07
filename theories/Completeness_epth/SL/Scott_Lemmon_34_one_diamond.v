(** * Canonicity for modal words with one final diamond

    The antecedent may be any word of boxes and diamonds, while the
    consequent consists of boxes followed by a single diamond. The argument
    uses directed unions of formula truth sets and works without diamond
    distributivity. *)

From Stdlib Require Import List Bool Ensembles Logic.Classical_Prop.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_sem.
From Complepth Require Import general_epth_completeness epth_canonicity.
From Syntax Require Export Scott_Lemmon_syntax.
Import ListNotations.

(** ** The residual directed set at a target

    If [t] contains [□ B] in its prime theory and [C] in its directed set,
    it must refuse the diamond of [B → C]. These implications form the
    residual set. An ep-theory omitting all of them has a future accessible
    by a modal step from [t], provided the directed set of [t] is inhabited. *)

Section Residual_UDS.
Variable AdAx : form -> Prop.

Definition sl_residual_uds (t : ep_theory AdAx) A :=
  exists B C, pt AdAx t (□ B) /\ uds AdAx t C /\ A = (B → C).

Lemma sl_residual_directed t : directed AdAx (sl_residual_uds t).
Proof.
  intros A A' [B [C [HB [HC ->]]]] [B' [C' [HB' [HC' ->]]]].
  destruct (uds_directed AdAx t C C' HC HC') as [D [HD [HCD HC'D]]].
  assert (HBB : pt AdAx t (□ (B ∧ B'))).
  { apply (box_inverse_closed AdAx _ (pt_closed AdAx t)), ND_AndI;
    apply Id; assumption. }
  exists ((B ∧ B') → D). split.
  - exists (B ∧ B'), D. auto.
  - split; apply extCKH_Deduction_Theorem.
    + eapply extCKH_comp; [exact HCD |]. intros X HX. inversion HX; subst.
      eapply MP.
      * apply Id. left. apply In_singleton.
      * eapply ND_AndE1. apply Id. right. apply In_singleton.
    + eapply extCKH_comp; [exact HC'D |]. intros X HX. inversion HX; subst.
      eapply MP.
      * apply Id. left. apply In_singleton.
      * eapply ND_AndE2. apply Id. right. apply In_singleton.
Qed.

Lemma sl_residual_nonempty t : (exists A, uds AdAx t A) ->
  exists A, sl_residual_uds t A.
Proof.
  intros [A HA]. exists (⊤ → A). exists ⊤, A. split; [|auto].
  apply (pt_closed AdAx t), Nec, prv_Top.
Qed.

Lemma sl_residual_refuses t : forall A, sl_residual_uds t A ->
  ~ pt AdAx t (◊ A).
Proof.
  intros A [B [C [HB [HC ->]]]] Hbad.
  apply (uds_refuses AdAx t C HC).
  exact (closed_box_diamond_mp AdAx _ B C (pt_closed AdAx t) HB Hbad).
Qed.

(* Avoiding the residual set permits a prime extension which is also
   a modal successor of the original target. *)

Lemma sl_common_extension t v : (exists A, uds AdAx t A) ->
  (forall A, sl_residual_uds t A -> ~ pt AdAx v A) ->
  exists z, cireach AdAx v z /\ cmreach AdAx t z.
Proof.
  intros Hne Havoid.
  assert (Hcons : ~ pair_extCKH_prv AdAx
    (Union _ (pt AdAx v) (box_inverse (pt AdAx t))) (uds AdAx t)).
  { intro Hbad.
    destruct (directed_pair_compression AdAx _ _ (uds_directed AdAx t) Hne Hbad)
      as [C [HC Hprv]].
    destruct (residual_context AdAx (pt AdAx v) (box_inverse (pt AdAx t))
      (box_inverse_closed AdAx _ (pt_closed AdAx t)) _ _ Hprv)
      as [B [HB HBC]].
    - intros X HX. exact HX.
    - apply (Havoid (B → C)).
      + exists B, C. auto.
      + apply (pt_closed AdAx v), HBC. }
  destruct (Lindenbaum_pair AdAx _ _ Hcons) as [G [Hinc [Hcl [Hprime Hdisj]]]].
  pose proof (prime_of_quasi_prime G Hprime) as HP.
  exists (ep_theory_of_prime_theory AdAx G Hcl HP). split.
  - intros A HA. apply Hinc. left. exact HA.
  - split.
    + intros A HA. apply Hinc. right. exact HA.
    + apply (pair_underivable_disjoint AdAx), Hdisj.
Qed.

End Residual_UDS.

(** ** Finding a formula in a directed union of truth sets

    [sl_open L] holds where the prime theory contains some member of [L].
    For an inhabited directed [L], a box or diamond holding of this union
    yields a single member whose box or diamond belongs to the prime
    theory. Induction extends this choice of a witness to any modal word. *)

Section Directed_Opens.
Variable AdAx : form -> Prop.

Definition sl_open (L : Ensemble form) (s : ep_theory AdAx) :=
  exists A, L A /\ pt AdAx s A.
Definition sl_box (P : ep_theory AdAx -> Prop) (s : ep_theory AdAx) :=
  forall t, cireach AdAx s t -> forall u, cmreach AdAx t u -> P u.
Definition sl_diamond (P : ep_theory AdAx -> Prop) (s : ep_theory AdAx) :=
  forall t, cireach AdAx s t -> exists u, cmreach AdAx t u /\ P u.

Lemma sl_box_open L : directed AdAx L -> (exists A, L A) ->
  forall s, sl_box (sl_open L) s -> exists A, L A /\ pt AdAx s (□ A).
Proof.
  intros HL Hne s Hbox. apply NNPP. intro Hnone.
  assert (Hcons : ~ pair_extCKH_prv AdAx (box_inverse (pt AdAx s)) L).
  { intro Hbad.
    destruct (directed_pair_compression AdAx _ _ HL Hne Hbad) as [A [HA Hprv]].
    apply Hnone. exists A. split; [exact HA |].
    exact (box_inverse_closed AdAx _ (pt_closed AdAx s) _ Hprv). }
  destruct (Lindenbaum_pair AdAx _ _ Hcons) as [G [Hinc [Hcl [Hprime Hdisj]]]].
  pose proof (prime_of_quasi_prime G Hprime) as HP.
  assert (HA : forall A, L A -> ~ G A).
  { apply (pair_underivable_disjoint AdAx), Hdisj. }
  assert (Hbot : ~ G ⊥).
  { intro HB. destruct Hne as [A HLA]. apply (HA A HLA), Hcl, ND_BotE, Id, HB. }
  pose (t := ep_theory_of_prime_theory AdAx (pt AdAx s) (pt_closed AdAx s) (pt_prime AdAx s)).
  pose (u := ep_theory_of_prime_theory AdAx G Hcl HP).
  assert (Hst : cireach AdAx s t) by (intros A H; exact H).
  assert (Htu : cmreach AdAx t u).
  { split; [exact Hinc |]. intros A [-> H]. exact Hbot. }
  destruct (Hbox t Hst u Htu) as [A [HLA HGA]].
  exact (HA A HLA HGA).
Qed.

Lemma sl_diamond_open L : directed AdAx L -> (exists A, L A) ->
  forall s, sl_diamond (sl_open L) s -> exists A, L A /\ pt AdAx s (◊ A).
Proof.
  intros HL Hne s Hdia. apply NNPP. intro Hnone.
  assert (HR : forall A, L A -> ~ pt AdAx s (◊ A)).
  { intros A HA Hpt. apply Hnone. exists A. auto. }
  assert (HE : (forall A, ~ L A) -> pt AdAx s (◊ ⊥)).
  { intro H. destruct Hne as [A HA]. exfalso. exact (H A HA). }
  pose (t := Build_ep_theory AdAx (pt AdAx s) L
    (pt_closed AdAx s) (pt_prime AdAx s) HL HR HE).
  destruct (Hdia t (fun A H => H)) as [u [[Hbox Havoid] [A [HLA Hpt]]]].
  exact (Havoid A HLA Hpt).
Qed.

Fixpoint sl_eval (w : list bool) (P : ep_theory AdAx -> Prop) : ep_theory AdAx -> Prop :=
  match w with
  | [] => P
  | b :: w => if b then sl_box (sl_eval w P) else sl_diamond (sl_eval w P)
  end.

Lemma sl_eval_monotone w P Q :
  (forall s, P s -> Q s) -> forall s, sl_eval w P s -> sl_eval w Q s.
Proof.
  intro H. induction w as [|b w IH]; cbn; [exact H |].
  destruct b; cbn; intros s HE t Hst.
  - intros u Htu. apply IH, (HE t Hst u Htu).
  - destruct (HE t Hst) as [u [Htu Hu]]. exists u. split; [exact Htu | apply IH, Hu].
Qed.

Lemma sl_word_open w L : directed AdAx L -> (exists A, L A) ->
  forall s, sl_eval w (sl_open L) s -> exists A, L A /\ pt AdAx s (sl_word w A).
Proof.
  intros HL Hne. induction w as [|b w IH]; cbn; [intros s H; exact H |].
  set (K := sl_image (sl_word w) L).
  assert (HK : directed AdAx K).
  { apply sl_image_directed; [intros A B; apply sl_word_monotone | exact HL]. }
  assert (HKne : exists A, K A).
  { destruct Hne as [A HA]. exists (sl_word w A), A. auto. }
  assert (Hsub : forall t, sl_eval w (sl_open L) t -> sl_open K t).
  { intros t Ht. destruct (IH t Ht) as [A [HA Hpt]].
    exists (sl_word w A). split; [exists A; auto | exact Hpt]. }
  destruct b; intros s H.
  - assert (HB : sl_box (sl_open K) s).
    { intros t Hst u Htu. apply Hsub, (H t Hst u Htu). }
    destruct (sl_box_open K HK HKne s HB) as [B [[A [HA ->]] Hpt]].
    exists A. auto.
  - assert (HD : sl_diamond (sl_open K) s).
    { intros t Hst. destruct (H t Hst) as [u [Htu Hu]].
      exists u. split; [exact Htu | apply Hsub, Hu]. }
    destruct (sl_diamond_open K HK HKne s HD) as [B [[A [HA ->]] Hpt]].
    exists A. auto.
Qed.

End Directed_Opens.

(** ** What a failed consequent tells us

    If the consequent fails, we follow the failed boxes to a world where
    the final diamond fails. That world has an intuitionistic future whose
    modal successors all miss [P]. If [P] is persistent and the directed
    set at this future is inhabited, the common-extension lemma shows that
    its residual formulas cover every world satisfying [P]. *)

Section One_Final_Diamond.
Variable AdAx : form -> Prop.

Lemma sl_boxes_bad k (P : ep_theory AdAx -> Prop) s :
  ~ sl_eval AdAx (repeat true k) P s ->
  exists t, (forall A, pt AdAx s (sl_word (repeat true k) A) -> pt AdAx t A) /\ ~ P t.
Proof.
  revert s. induction k as [|k IH]; cbn; intros s Hbad.
  - exists s. split; [intros A H; exact H | exact Hbad].
  - assert (Hwit : exists t u, cireach AdAx s t /\ cmreach AdAx t u /\
        ~ sl_eval AdAx (repeat true k) P u).
    { apply NNPP. intro Hnone. apply Hbad. intros t Hst u Htu.
      apply NNPP. intro Hn. apply Hnone. exists t, u. auto. }
    destruct Hwit as [t [u [Hst [Htu Hu]]]].
    destruct (IH u Hu) as [v [Hpt Hv]]. exists v. split; [|exact Hv].
    intros A HA. apply Hpt, (proj1 Htu), Hst, HA.
Qed.

Lemma sl_diamond_bad (P : ep_theory AdAx -> Prop) t :
  ~ sl_diamond AdAx P t ->
  exists u, cireach AdAx t u /\ forall v, cmreach AdAx u v -> ~ P v.
Proof.
  intro Hbad. apply NNPP. intro Hnone. apply Hbad. intros u Htu.
  apply NNPP. intro Hno. apply Hnone. exists u. split; [exact Htu |].
  intros v Huv HP. apply Hno. exists v. auto.
Qed.

Lemma sl_residual_cover (P : ep_theory AdAx -> Prop) t :
  (forall s u, cireach AdAx s u -> P s -> P u) ->
  (exists A, uds AdAx t A) ->
  (forall u, cmreach AdAx t u -> ~ P u) ->
  forall s, P s -> sl_open AdAx (sl_residual_uds AdAx t) s.
Proof.
  intros Hpers Hne Hno s HP. apply NNPP. intro Hnone.
  assert (Havoid : forall A, sl_residual_uds AdAx t A -> ~ pt AdAx s A).
  { intros A HA Hpt. apply Hnone. exists A. auto. }
  destruct (sl_common_extension AdAx t s Hne Havoid) as [u [Hsu Htu]].
  apply (Hno u Htu), (Hpers s u Hsu HP).
Qed.

Definition sl_model (V : ep_theory AdAx -> nat -> Prop)
  (HV : forall s t, cireach AdAx s t -> forall p, V s p -> V t p)
  (HE : forall p, V (cexpl AdAx) p) : model :=
  {| fra := CF AdAx; val := V; persist := HV; val_expl := HE |}.

Lemma sl_eval_forces w V HV HE :
  forall A s, sl_eval AdAx w (fun t => forces (sl_model V HV HE) t A) s <->
    forces (sl_model V HV HE) s (sl_word w A).
Proof.
  induction w as [|b w IH]; cbn; intros A s; [reflexivity |].
  destruct b; cbn; split; intros H t Hst.
  - intros u Htu. apply (proj1 (IH A u)), (H t Hst u Htu).
  - intros u Htu. apply (proj2 (IH A u)), (H t Hst u Htu).
  - destruct (H t Hst) as [u [Htu Hu]]. exists u. split; [exact Htu |].
    apply (proj1 (IH A u)), Hu.
  - destruct (H t Hst) as [u [Htu Hu]]. exists u. split; [exact Htu |].
    apply (proj2 (IH A u)), Hu.
Qed.

End One_Final_Diamond.

(** ** Canonical validity for an arbitrary antecedent word

    Suppose the antecedent holds and the consequent fails. Since [P]
    contains the exploding world, the directed set at the future witnessing
    failure must be inhabited. The residual cover then supplies a formula
    witnessing the antecedent word. Applying the added scheme to that
    formula contradicts the refusal of its diamond. *)

Definition sl_word_one_diamond_scheme w k A :=
  (sl_word w A) → (sl_word (repeat true k) (◊ A)).

Section Modal_Word_Extension.
Variable AdAx : form -> Prop.
Variable w : list bool.
Variable k : nat.

Local Abbreviation word_axioms :=
  (extend_with_scheme AdAx (sl_word_one_diamond_scheme w k)).

Theorem sl_word_one_diamond_valid :
  forall (P : ep_theory word_axioms -> Prop),
  (forall s t, cireach word_axioms s t -> P s -> P t) -> P (cexpl word_axioms) ->
  forall s, sl_eval word_axioms w P s ->
    sl_eval word_axioms (repeat true k) (sl_diamond word_axioms P) s.
Proof.
  intros P Hpers Hexpl s Hleft. apply NNPP. intro Hbad.
  destruct (sl_boxes_bad word_axioms k _ s Hbad) as [t [Hpt HnotD]].
  destruct (sl_diamond_bad word_axioms P t HnotD) as [u [Htu Hno]].
  assert (Hne : exists A, uds word_axioms u A).
  { apply NNPP. intro Hempty. apply (Hno (cexpl word_axioms)); [|exact Hexpl].
    apply cmreach_expl_iff. intros A HA. apply Hempty. exists A. exact HA. }
  pose (L := sl_residual_uds word_axioms u).
  assert (Hcover : forall v, P v -> sl_open word_axioms L v).
  { apply sl_residual_cover; assumption. }
  assert (Hleft_open : sl_eval word_axioms w (sl_open word_axioms L) s).
  { eapply sl_eval_monotone; [exact Hcover | exact Hleft]. }
  destruct (sl_word_open word_axioms w L (sl_residual_directed word_axioms u)
    (sl_residual_nonempty word_axioms u Hne) s Hleft_open) as [A [HA Hword]].
  apply (sl_residual_refuses word_axioms u A HA), Htu, Hpt.
  apply (pt_closed word_axioms s). eapply MP.
  - exact (added_scheme_axiom AdAx (sl_word_one_diamond_scheme w k) _ A).
  - apply Id, Hword.
Qed.

Theorem CF_valid_sl_word_one_diamond :
  forall A, fvalid (CF word_axioms) (sl_word_one_diamond_scheme w k A).
Proof.
  intros A [F V HV HE] HM. cbn in HM. subst F.
  pose (M := sl_model word_axioms V HV HE).
  intros s. cbn [sl_word_one_diamond_scheme forces]. intros t Hst Hleft.
  apply (proj1 (sl_eval_forces word_axioms (repeat true k) V HV HE (◊ A) t)).
  apply (sl_word_one_diamond_valid (fun u => forces M u A)).
  - intros u v Huv Hu. eapply Persistence; eassumption.
  - apply Expl.
  - apply (proj2 (sl_eval_forces word_axioms w V HV HE A t)), Hleft.
Qed.

End Modal_Word_Extension.

(** ** Specialisation to three-quarter Scott--Lemmon schemes

    Taking the antecedent word to be [m] diamonds followed by [n] boxes
    gives the named scheme. Substitution and validity on the canonical
    frames of the scheme extensions yield the two canonicity theorems. *)

Theorem CF_valid_Scott_Lemmon_34_one_diamond AdAx m n k :
  forall A, fvalid (CF (extend_with_scheme AdAx (Scott_Lemmon_34_one_diamond m n k)))
    (Scott_Lemmon_34_one_diamond m n k A).
Proof.
  intro A. set (base := extend_with_scheme AdAx (Scott_Lemmon_34_one_diamond m n k)).
  rewrite Scott_Lemmon_34_one_diamond_as_word.
  rewrite <- (extend_with_scheme_absorbed base
    (sl_word_one_diamond_scheme (repeat false m ++ repeat true n) k)).
  - apply CF_valid_sl_word_one_diamond.
  - intro B. right. exists B. symmetry. apply Scott_Lemmon_34_one_diamond_as_word.
Qed.

Theorem Modal_word_one_diamond_canonical w k :
  canonical ((sl_word w (# 0)) → (sl_word (repeat true k) (◊ (# 0)))).
Proof.
  apply (canonical_from_scheme_extension (sl_word_one_diamond_scheme w k)).
  - intro A. unfold sl_word_one_diamond_scheme. cbn [subst].
    rewrite !sl_word_subst. reflexivity.
  - intro AdAx. apply CF_valid_sl_word_one_diamond.
Qed.

Theorem Scott_Lemmon_34_one_diamond_canonical m n k :
  canonical (Scott_Lemmon m n k 1 (# 0)).
Proof.
  apply (canonical_from_scheme_extension (Scott_Lemmon_34_one_diamond m n k)).
  - intro A. unfold Scott_Lemmon_34_one_diamond. apply Scott_Lemmon_subst.
  - intro AdAx. apply CF_valid_Scott_Lemmon_34_one_diamond.
Qed.

(** ** Four diamond and Geach

    Four diamond has two initial diamonds and no boxes. Geach uses one
    initial diamond, one antecedent box, and one consequent box. *)

Section Examples.

Corollary Four_diamond_canonical :
  canonical (Scott_Lemmon_four_diamond (# 0)).
Proof. exact (Scott_Lemmon_34_one_diamond_canonical 2 0 0). Qed.

Corollary Geach_canonical :
  canonical (Scott_Lemmon_geach (# 0)).
Proof. exact (Scott_Lemmon_34_one_diamond_canonical 1 1 1). Qed.

End Examples.

Print Assumptions Modal_word_one_diamond_canonical.
Print Assumptions CF_valid_Scott_Lemmon_34_one_diamond.
Print Assumptions Scott_Lemmon_34_one_diamond_canonical.
