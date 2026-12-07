(* Proof rules and properties shared by arbitrary extensions of CK. *)

From Stdlib Require Import List Ensembles Logic.Classical_Prop.
From Syntax Require Import im_syntax Scott_Lemmon_syntax.
From GHC Require Import CKH logic properties Lindenbaum_lem Lindenbaum_lem_pair.
Import ListNotations.

Section Additional_Properties.

Variable AdAx : form -> Prop.

Lemma singleton_comp A B C :
  extCKH_prv AdAx (Singleton _ A) B ->
  extCKH_prv AdAx (Singleton _ B) C ->
  extCKH_prv AdAx (Singleton _ A) C.
Proof.
  intros HAB HBC. eapply extCKH_comp; [exact HBC |].
  intros D HD. inversion HD; subst. exact HAB.
Qed.

Lemma singleton_imp G A B :
  extCKH_prv AdAx (Singleton _ A) B -> extCKH_prv AdAx G (A → B).
Proof.
  intro H. apply extCKH_Deduction_Theorem.
  eapply extCKH_monot; [exact H |]. intros C HC. right. exact HC.
Qed.

(* These names also expose the derived rules in [properties] to clients of this module. *)

Definition meta_Imp_trans := properties.meta_Imp_trans AdAx.
Definition Or_imp_assoc := properties.Or_imp_assoc AdAx.
Definition Diam_rule := properties.Diam_rule AdAx.
Definition ND_BotE := properties.ND_BotE AdAx.
Definition ND_AndI := properties.ND_AndI AdAx.
Definition ND_AndE1 := properties.ND_AndE1 AdAx.
Definition ND_AndE2 := properties.ND_AndE2 AdAx.
Definition ND_OrI1 := properties.ND_OrI1 AdAx.
Definition ND_OrI2 := properties.ND_OrI2 AdAx.
Definition ND_OrE := properties.ND_OrE AdAx.
Definition assoc_And_obj := properties.assoc_And_obj AdAx.

End Additional_Properties.

Section Closed_Theories.
Variable AdAx : form -> Prop.

Lemma closed_contains_theorem G A : closed AdAx G ->
  extCKH_prv AdAx (Empty_set _) A -> G A.
Proof.
  intros HG H. apply HG. eapply extCKH_monot; [exact H |].
  intros B HB. inversion HB.
Qed.

Lemma closed_list_conj G l : closed AdAx G ->
  (forall A, List.In A l -> G A) -> G (list_conj l).
Proof.
  intros HG H. apply HG, forall_list_conj. intros A HA. apply Id, H, HA.
Qed.

Lemma closed_bot_all G : closed AdAx G -> G ⊥ -> G = AllForm.
Proof.
  intros HG HB. apply Extensionality_Ensembles. split; intros A HA; [exact I |].
  apply HG. eapply ND_BotE. apply Id. exact HB.
Qed.
End Closed_Theories.

Lemma prime_of_quasi_prime G : quasi_prime G -> prime G.
Proof. intros H A B HAB. apply NNPP, H, HAB. Qed.

(* Standard excluded middle suffices to extract the finite extra premises;
   this avoids the imported helper's separate, custom LEM assumption. *)

Lemma finite_sublist (P : form -> Prop) l :
  exists l', forall A, List.In A l' <-> P A /\ List.In A l.
Proof.
  induction l as [|A l [l' Hl']].
  - exists []. intro B. cbn. tauto.
  - destruct (classic (P A)) as [HA | HA].
    + exists (A :: l'). intro B. cbn. rewrite Hl'. firstorder congruence.
    + exists l'. intro B. rewrite Hl'. cbn. firstorder congruence.
Qed.

Lemma partial_finite_standard (AdAx : form -> Prop) G D A :
  extCKH_prv AdAx (Union _ G D) A -> exists l,
    (forall B, List.In B l -> D B) /\
    extCKH_prv AdAx (Union _ G (fun B => List.In B l)) A.
Proof.
  intro H. destruct (extCKH_finite AdAx _ _ H) as [F [HF [Hprv [l Hl]]]].
  destruct (finite_sublist D l) as [l' Hl']. exists l'. split.
  - intros B HB. apply Hl' in HB. exact (proj1 HB).
  - eapply extCKH_monot; [exact Hprv |]. intros B HB.
    destruct (classic (D B)) as [HD | HD].
    + right. apply Hl'. split; [exact HD | apply (proj1 (Hl B)), HB].
    + left. destruct (HF B HB); [assumption | contradiction].
Qed.






Section Hilbert_Theories.
Variable AdAx : form -> Prop.

Definition directed (I : Ensemble form) : Prop :=
  forall A B, I A -> I B -> exists C, I C /\
    extCKH_prv AdAx (Singleton _ A) C /\
    extCKH_prv AdAx (Singleton _ B) C.

Definition box_inverse (G : Ensemble form) : Ensemble form := fun A => G (□ A).

Lemma box_inverse_closed G : closed AdAx G -> closed AdAx (box_inverse G).
Proof.
  intros HG A H. apply HG. apply K_rule in H.
  eapply extCKH_monot; [exact H |].
  intros B [C [HC ->]]. exact HC.
Qed.

Lemma closed_diamond_rule G A B : closed AdAx G -> G (◊ A) ->
  extCKH_prv AdAx (Union _ (box_inverse G) (Singleton _ A)) B -> G (◊ B).
Proof.
  intros HG HA HD. apply HG. apply Diam_rule in HD.
  eapply extCKH_monot; [exact HD |]. intros C HC. destruct HC as [C HC | C HC].
  - destruct HC as [D [HD' ->]]. exact HD'.
  - inversion HC; subst. exact HA.
Qed.

Lemma closed_box_diamond_mp G A B : closed AdAx G ->
  G (□ A) -> G (◊ (A → B)) -> G (◊ B).
Proof.
  intros HG HA HAB. eapply closed_diamond_rule; [exact HG | exact HAB |].
  eapply MP; apply Id; [right; apply In_singleton | left; exact HA].
Qed.

Lemma directed_upper_list I : directed I -> (exists A, I A) ->
  forall l, (forall A, List.In A l -> I A) ->
  exists B, I B /\ forall A, List.In A l -> extCKH_prv AdAx (Singleton _ A) B.
Proof.
  intros HI [D HD] l. induction l as [|A l IH]; intro Hl.
  - exists D. split; [exact HD |]. intros C HC. inversion HC.
  - destruct IH as [B [HB HUB]].
    { intros C HC. apply Hl. right. exact HC. }
    destruct (HI A B (Hl A (or_introl eq_refl)) HB) as [C [HC [HAC HBC]]].
    exists C. split; [exact HC |]. intros E [-> | HE]; [exact HAC |].
    eapply singleton_comp; [apply HUB; exact HE | exact HBC].
Qed.

Lemma directed_pair_compression G I : directed I -> (exists A, I A) ->
  pair_extCKH_prv AdAx G I -> exists A, I A /\ extCKH_prv AdAx G A.
Proof.
  intros HI Hne [l [Hl Hprv]].
  destruct (directed_upper_list I HI Hne l Hl) as [A [HA HU]].
  exists A. split; [exact HA |]. eapply forall_list_disj; [exact Hprv |].
  intros B HB. apply singleton_imp, HU. exact HB.
Qed.

(* Nonemptiness lets directedness compress a finite conclusion to one formula. *)

Lemma diamond_pair_consistent G I A :
  closed AdAx G -> directed I -> (exists B, I B) ->
  (forall B, I B -> ~ G (◊ B)) -> G (◊ A) ->
  ~ pair_extCKH_prv AdAx (Union _ (box_inverse G) (Singleton _ A)) I.
Proof.
  intros HG HI Hne HR HA Hbad.
  destruct (directed_pair_compression _ _ HI Hne Hbad) as [B [HB HD]].
  apply (HR B HB). exact (closed_diamond_rule G A B HG HA HD).
Qed.

Lemma pair_underivable_disjoint G I :
  ~ pair_extCKH_prv AdAx G I -> forall A, I A -> ~ G A.
Proof.
  intros H A HIA HGA. apply H. exists [A]. split.
  - intros B [-> | Hnil]; [exact HIA | contradiction].
  - cbn. apply ND_OrI1, Id, HGA.
Qed.

End Hilbert_Theories.

Section Residual_Context.
Variable AdAx : form -> Prop.

Lemma residual_context G H : closed AdAx H ->
  forall C A, extCKH_prv AdAx C A -> Included _ C (Union _ G H) ->
  exists B, H B /\ extCKH_prv AdAx G (B → A).
Proof.
  intros HH C A HD. induction HD as
    [C A HA | C A HA | C A B Himp IHimp HA IHA | C A HA IHA]; intro HI.
  - destruct (HI A HA) as [A HGA | A HHA].
    + exists ⊤. split; [apply HH, prv_Top |].
      apply extCKH_Deduction_Theorem, Id. left. exact HGA.
    + exists A. split; [exact HHA | apply imp_Id_gen].
  - exists ⊤. split; [apply HH, prv_Top |].
    apply extCKH_Deduction_Theorem, Ax, HA.
  - destruct (IHimp HI) as [D [HD HDD]].
    destruct (IHA HI) as [E [HE HEE]].
    exists (D ∧ E). split.
    + apply HH, ND_AndI; apply Id; assumption.
    + apply extCKH_Deduction_Theorem. eapply MP.
      * eapply MP.
        -- eapply extCKH_monot; [exact HDD |]. intros X HX. left. exact HX.
        -- eapply ND_AndE1. apply Id. right. apply In_singleton.
      * eapply MP.
        -- eapply extCKH_monot; [exact HEE |]. intros X HX. left. exact HX.
        -- eapply ND_AndE2. apply Id. right. apply In_singleton.
  - exists ⊤. split; [apply HH, prv_Top |].
    apply extCKH_Deduction_Theorem, Nec, HA.
Qed.

End Residual_Context.

Section Directed_Images.
Variable AdAx : form -> Prop.

Definition sl_image (f : form -> form) (L : Ensemble form) : Ensemble form :=
  fun B => exists A, L A /\ B = f A.

Lemma sl_image_directed f L :
  (forall A B, extCKH_prv AdAx (Singleton _ A) B ->
    extCKH_prv AdAx (Singleton _ (f A)) (f B)) ->
  directed AdAx L -> directed AdAx (sl_image f L).
Proof.
  intros Hf HL X Y [A [HA ->]] [B [HB ->]].
  destruct (HL A B HA HB) as [C [HC [HAC HBC]]].
  exists (f C). split; [exists C; auto |]. split; apply Hf; assumption.
Qed.

End Directed_Images.

Section Modal_Derivability.
Variable AdAx : form -> Prop.

Lemma box_mono A B : extCKH_prv AdAx (Singleton _ A) B ->
  extCKH_prv AdAx (Singleton _ (□ A)) (□ B).
Proof.
  intro H. apply K_rule in H.
  eapply extCKH_monot; [exact H |].
  intros X [Y [HY ->]]. inversion HY; subst. apply In_singleton.
Qed.

Lemma diamond_mono A B :
  extCKH_prv AdAx (Singleton _ A) B ->
  extCKH_prv AdAx (Singleton _ (◊ A)) (◊ B).
Proof.
  intro H. eapply MP.
  - eapply MP.
    + apply Ax. left. right. eapply Kd. reflexivity.
    + apply Nec, singleton_imp. exact H.
  - apply Id, In_singleton.
Qed.

Lemma sl_word_monotone w A B :
  extCKH_prv AdAx (Singleton _ A) B ->
  extCKH_prv AdAx (Singleton _ (sl_word w A)) (sl_word w B).
Proof.
  intro H. induction w as [|b w IH]; cbn; [exact H |].
  destruct b; [apply box_mono | apply diamond_mono]; exact IH.
Qed.

Lemma slf_box_monotone n A B :
  extCKH_prv AdAx (Singleton _ A) B ->
  extCKH_prv AdAx (Singleton _ (slf_box n A)) (slf_box n B).
Proof. intro H. induction n; cbn; [exact H | apply box_mono; exact IHn]. Qed.

Lemma slf_dia_monotone m A B :
  extCKH_prv AdAx (Singleton _ A) B ->
  extCKH_prv AdAx (Singleton _ (slf_dia m A)) (slf_dia m B).
Proof. intro H. induction m; cbn; [exact H | apply diamond_mono; exact IHm]. Qed.

Definition slf_inverse n (G : Ensemble form) : Ensemble form :=
  fun A => G (slf_box n A).

Lemma slf_inverse_closed n G : closed AdAx G -> closed AdAx (slf_inverse n G).
Proof.
  revert G. induction n as [|n IH]; intros G HG; [exact HG |].
  exact (IH (box_inverse G) (box_inverse_closed AdAx G HG)).
Qed.

End Modal_Derivability.

(* Extend the ambient Hilbert axioms by all formula instances of a unary scheme. *)

Definition extend_with_scheme (AdAx : form -> Prop) (scheme : form -> form)
    (φ : form) : Prop :=
  AdAx φ \/ exists A, φ = scheme A.

Lemma added_scheme_axiom AdAx scheme G A :
  extCKH_prv (extend_with_scheme AdAx scheme) G (scheme A).
Proof. apply Ax. right. right. exists A. reflexivity. Qed.

Lemma extend_with_scheme_absorbed (AdAx : form -> Prop) scheme :
  (forall A, AdAx (scheme A)) -> extend_with_scheme AdAx scheme = AdAx.
Proof.
  intro H. apply Extensionality_Ensembles. split.
  - intros φ [Hbase | [A ->]]; [exact Hbase | apply H].
  - intros φ Hbase. left. exact Hbase.
Qed.

(* The Hilbert parameter denotes actual formulas. A collection of schemes is
   therefore expanded explicitly to all its substitution instances. *)

Definition epth_schema_axioms (Lambda : form -> Prop) (A : form) : Prop :=
  exists φ sigma, Lambda φ /\ A = subst sigma φ.

Lemma epth_substitution_identity φ : subst Var φ = φ.
Proof. induction φ; cbn; congruence. Qed.

Lemma epth_substitution_composition sigma tau φ :
  subst tau (subst sigma φ) = subst (fun p => subst tau (sigma p)) φ.
Proof. induction φ; cbn; congruence. Qed.

Lemma epth_schema_axioms_contains Lambda φ :
  Lambda φ -> epth_schema_axioms Lambda φ.
Proof.
  intro H. exists φ, Var. split; [exact H |].
  symmetry. apply epth_substitution_identity.
Qed.

Lemma epth_schema_axioms_subst_closed Lambda :
  forall φ, epth_schema_axioms Lambda φ -> forall sigma,
    epth_schema_axioms Lambda (subst sigma φ).
Proof.
  intros φ [ax [tau [Hax ->]]] sigma.
  exists ax, (fun p => subst sigma (tau p)).
  split; [exact Hax | apply epth_substitution_composition].
Qed.
