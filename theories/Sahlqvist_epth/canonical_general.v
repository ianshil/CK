From Stdlib Require Import List Arith Ensembles Logic.Classical_Prop.
From Syntax Require Import im_syntax.
From GHC Require Import CKH_export.
From Kripke Require Import kripke_sem.
From Complepth Require Import general_epth_completeness epth_canonicity.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Sahlqvist_prelims Require Import semi_descriptive.

Import ListNotations.

(** * Admissible sets on the EP-theory canonical frame

    Take as admissible sets the truth sets of formulas in the canonical
    model. By the Truth Lemma, a world belongs to such a set exactly when
    its prime theory contains the defining formula. *)

Definition canonical_general_frame (AdAx : form -> Prop) : general_frame (CF AdAx).
Proof.
  refine (@Build_general_frame (CF AdAx)
    (fun U => exists φ, forall s, U s <-> forces (CM AdAx) s φ)
    _ _ _ _ _ _ _ _ _ _).
  - intros U V HUV [φ Hφ]. exists φ. intro s.
    rewrite <- Hφ. symmetry. apply HUV.
  - intros U [φ Hφ] s t Hst Hs.
    apply (proj2 (Hφ t)). eapply Persistence;
      [apply (proj1 (Hφ s)); exact Hs | exact Hst].
  - intros U [φ Hφ]. apply (proj2 (Hφ _)), Expl.
  - exists ⊤. intro s. split.
    + intros _ t Hst Ht. exact Ht.
    + intro H. exact I.
  - exists ⊥. intro s. reflexivity.
  - intros U V [φ Hφ] [ψ Hψ]. exists (φ ∧ ψ). intro s.
    unfold set_meet. cbn [forces]. rewrite Hφ, Hψ. reflexivity.
  - intros U V [φ Hφ] [ψ Hψ]. exists (φ ∨ ψ). intro s.
    unfold set_join. cbn [forces]. rewrite Hφ, Hψ. reflexivity.
  - intros U V [φ Hφ] [ψ Hψ]. exists (φ → ψ). intro s.
    unfold set_imp. cbn [forces]. split; intros H t Hst Ht.
    + apply (proj1 (Hψ t)), (H t Hst), (proj2 (Hφ t)), Ht.
    + apply (proj2 (Hψ t)), (H t Hst), (proj1 (Hφ t)), Ht.
  - intros U [φ Hφ]. exists (□ φ). intro s.
    unfold set_box. cbn [forces]. split; intros H t Hst u Htu.
    + apply (proj1 (Hφ u)), (H t Hst u Htu).
    + apply (proj2 (Hφ u)), (H t Hst u Htu).
  - intros U [φ Hφ]. exists (◊ φ). intro s.
    unfold set_diamond. cbn [forces]. split; intros H t Hst;
      destruct (H t Hst) as [u [Htu Hu]]; exists u; split;
      [exact Htu | |exact Htu |].
    + apply (proj1 (Hφ u)). exact Hu.
    + apply (proj2 (Hφ u)). exact Hu.
Defined.

Lemma canonical_admissible_pt AdAx U :
  admissible (canonical_general_frame AdAx) U <->
  exists φ, forall s, U s <-> pt AdAx s φ.
Proof.
  split; intros [φ Hφ]; exists φ; intro s.
  - rewrite Hφ. apply truth_lemma.
  - rewrite Hφ. symmetry. apply truth_lemma.
Qed.

Lemma canonical_pt_admissible AdAx φ :
  admissible (canonical_general_frame AdAx) (fun s => pt AdAx s φ).
Proof.
  apply canonical_admissible_pt. exists φ. intro s. reflexivity.
Qed.

(** * Representing admissible valuations by substitution

    To evaluate a given formula, we need representatives only for the
    finitely many letters occurring in it. Induction on that list gives
    a substitution with which we can evaluate the formula in the canonical
    model. *)

Fixpoint canonical_variables (φ : form) : list nat :=
  match φ with
  | # p => [p]
  | ⊥ => []
  | φ ∧ ψ | φ ∨ ψ | φ → ψ =>
      canonical_variables φ ++ canonical_variables ψ
  | □ φ | ◊ φ => canonical_variables φ
  end.

Lemma canonical_finite_valuation_representatives AdAx
    (V : general_valuation (canonical_general_frame AdAx)) (ps : list nat) :
  exists sigma : nat -> form,
    forall p, List.In p ps -> forall s,
      aset_holds (V p) s <-> forces (CM AdAx) s (sigma p).
Proof.
  induction ps as [|p ps [sigma Hsigma]].
  - exists Var. intros q Hq. inversion Hq.
  - destruct (aset_admissible (V p)) as [χ Hχ].
    exists (fun q => if Nat.eq_dec q p then χ else sigma q).
    intros q Hq s. destruct (Nat.eq_dec q p) as [-> | Hne].
    + exact (Hχ s).
    + apply Hsigma. destruct Hq as [Hq | Hq]; [congruence | exact Hq].
Qed.

Lemma canonical_valuation_substitution_on AdAx
    (V : general_valuation (canonical_general_frame AdAx))
    (sigma : nat -> form) (φ : form) :
  (forall p, List.In p (canonical_variables φ) -> forall s,
    aset_holds (V p) s <-> forces (CM AdAx) s (sigma p)) ->
  forall s, forces (general_model V) s φ <->
    forces (CM AdAx) s (subst sigma φ).
Proof.
  induction φ; intro Hsigma; cbn [canonical_variables] in Hsigma; intro s.
  - apply Hsigma. left. reflexivity.
  - reflexivity.
  - specialize (IHφ1 (fun p Hp => Hsigma p
      (@in_or_app nat _ _ p (or_introl Hp)))).
    specialize (IHφ2 (fun p Hp => Hsigma p
      (@in_or_app nat _ _ p (or_intror Hp)))).
    cbn [forces subst]. rewrite IHφ1, IHφ2. reflexivity.
  - specialize (IHφ1 (fun p Hp => Hsigma p
      (@in_or_app nat _ _ p (or_introl Hp)))).
    specialize (IHφ2 (fun p Hp => Hsigma p
      (@in_or_app nat _ _ p (or_intror Hp)))).
    cbn [forces subst]. rewrite IHφ1, IHφ2. reflexivity.
  - specialize (IHφ1 (fun p Hp => Hsigma p
      (@in_or_app nat _ _ p (or_introl Hp)))).
    specialize (IHφ2 (fun p Hp => Hsigma p
      (@in_or_app nat _ _ p (or_intror Hp)))).
    cbn [forces subst]. split; intros H t Hst Ht.
    + apply (proj1 (IHφ2 t)), (H t Hst), (proj2 (IHφ1 t)), Ht.
    + apply (proj2 (IHφ2 t)), (H t Hst), (proj1 (IHφ1 t)), Ht.
  - specialize (IHφ Hsigma). cbn [forces subst]. split; intros H t Hst u Htu.
    + apply (proj1 (IHφ u)), (H t Hst u Htu).
    + apply (proj2 (IHφ u)), (H t Hst u Htu).
  - specialize (IHφ Hsigma). cbn [forces subst]. split; intros H t Hst;
      destruct (H t Hst) as [u [Htu Hu]]; exists u; split;
      [exact Htu | |exact Htu |].
    + apply (proj1 (IHφ u)). exact Hu.
    + apply (proj2 (IHφ u)). exact Hu.
Qed.

Lemma canonical_valuation_substitution AdAx
    (V : general_valuation (canonical_general_frame AdAx)) (sigma : nat -> form) :
  (forall p s, aset_holds (V p) s <-> forces (CM AdAx) s (sigma p)) ->
  forall φ s, forces (general_model V) s φ <->
    forces (CM AdAx) s (subst sigma φ).
Proof.
  intros Hsigma φ. apply canonical_valuation_substitution_on.
  intros p Hp. exact (Hsigma p).
Qed.

(** * Validity of the axiom schemes

    Every axiom holds throughout the canonical model. When the axioms are
    closed under substitution, the preceding argument extends this to all
    admissible valuations. Taking all instances of a scheme gives exactly
    the substitution closure required here. *)

Lemma canonical_axiom_truth AdAx φ :
  AdAx φ -> forall s, forces (CM AdAx) s φ.
Proof.
  intros Hφ s. apply (proj2 (truth_lemma AdAx φ s)).
  apply (pt_closed AdAx s). apply Ax. right. exact Hφ.
Qed.

Theorem canonical_general_valid_axiom (AdAx : form -> Prop) :
  (forall ax, AdAx ax -> forall sigma, AdAx (subst sigma ax)) ->
  forall φ, AdAx φ -> general_valid (canonical_general_frame AdAx) φ.
Proof.
  intros Hclosed φ Hφ V s.
  destruct (canonical_finite_valuation_representatives AdAx V
    (canonical_variables φ)) as [sigma Hsigma].
  apply (proj2 (canonical_valuation_substitution_on AdAx V sigma φ Hsigma s)).
  apply canonical_axiom_truth, Hclosed, Hφ.
Qed.

Theorem canonical_general_validates (Lambda : form -> Prop) (φ : form) :
  Lambda φ -> general_valid
    (canonical_general_frame (epth_schema_axioms Lambda)) φ.
Proof.
  intro Hφ. apply canonical_general_valid_axiom.
  - apply epth_schema_axioms_subst_closed.
  - apply epth_schema_axioms_contains. exact Hφ.
Qed.

(** * Separation and closedness of the successor sets (D1 and D2′)

    A formula in one prime theory and absent from another witnesses failure
    of the intuitionistic order. The boxes in the source theory determine
    which formulas its modal successors must contain, and the directed
    set determines which formulas they must omit. *)

Theorem canonical_D1 AdAx : condition_D1 (canonical_general_frame AdAx).
Proof.
  intros s t Hnot. apply NNPP. intro Hnone. apply Hnot.
  intros φ Hφ. apply NNPP. intro Hnφ. apply Hnone.
  exists (fun u => pt AdAx u φ). split.
  - apply canonical_pt_admissible.
  - split; assumption.
Qed.

Theorem canonical_D2p AdAx : condition_D2p (canonical_general_frame AdAx).
Proof.
  intros s t. split.
  - intros Hst U HU. split; intros H; apply (H t Hst).
  - intro Hhull. split.
    + intros φ Hbox. apply (proj1 (Hhull (fun u => pt AdAx u φ)
        (canonical_pt_admissible AdAx φ))).
      intros u [Hsu _]. apply Hsu, Hbox.
    + intros φ Huds. apply (proj2 (Hhull (fun u => pt AdAx u φ)
        (canonical_pt_admissible AdAx φ))).
      intros u [_ Hsu]. apply Hsu, Huds.
Qed.

(** * Realising the box constraints (D4†)

    We choose a representative with the same prime theory as the given
    world. Its modal successors, together with the exploding world, are
    exactly the worlds containing every [φ] for which [□ φ] belongs to
    the original prime theory. *)

Lemma canonical_box_intersection AdAx (s t : ep_theory AdAx) :
  (forall U, admissible (canonical_general_frame AdAx) U ->
    set_box (CF AdAx) U s -> U t) <->
  Included _ (box_inverse (pt AdAx s)) (pt AdAx t).
Proof.
  split.
  - intros H φ Hφ. apply (H (fun u => pt AdAx u φ)
      (canonical_pt_admissible AdAx φ)).
    intros u Hsu v Huv. apply (proj1 (truth_lemma AdAx φ v)).
    apply ((proj2 (truth_lemma AdAx (□ φ) s)) Hφ u Hsu v Huv).
  - intros H U HU Hbox.
    destruct (proj1 (canonical_admissible_pt AdAx U) HU) as [φ Hφ].
    apply (proj2 (Hφ t)), H.
    apply (proj1 (truth_lemma AdAx (□ φ) s)).
    intros u Hsu v Huv. apply (proj2 (truth_lemma AdAx φ v)), (proj1 (Hφ v)).
    exact (Hbox u Hsu v Huv).
Qed.

Theorem canonical_D4dagger AdAx :
  condition_D4dagger (canonical_general_frame AdAx).
Proof.
  intro s. exists (ep_theory_of_prime_theory AdAx (pt AdAx s)
    (pt_closed AdAx s) (pt_prime AdAx s)). split.
  - split; intros φ Hφ; exact Hφ.
  - intro t. rewrite canonical_box_intersection. split.
    + intros [[H _] | ->].
      * exact H.
      * intros φ Hφ. exact I.
    + intro H. destruct (classic (pt AdAx t ⊥)) as [Ht | Ht].
      * right. apply pt_bot_expl. exact Ht.
      * left. split; [exact H |]. intros φ [-> _]. exact Ht.
Qed.

(** * Compactness of the admissible sets (D3)

    A signed constraint asks a world to belong to an admissible set or to
    lie outside it. Using formula representatives, we translate finite
    satisfiability of these constraints into the consistency of a pair for
    the Lindenbaum lemma. When all constraints are positive, the exploding
    world itself satisfies them. *)

Definition canonical_signed_theory AdAx
    (T : signed_set (CF AdAx) -> Prop) (b : bool) (φ : form) : Prop :=
  exists U, T (U, b) /\ forall s, U s <-> pt AdAx s φ.

Lemma canonical_finite_signed_tests AdAx T b (l : list form) :
  (forall φ, List.In φ l -> canonical_signed_theory AdAx T b φ) ->
  exists ts : list (signed_set (CF AdAx)),
    (forall t, List.In t ts -> T t) /\
    forall s, (forall t, List.In t ts -> test_holds t s) ->
      forall φ, List.In φ l ->
        if b then pt AdAx s φ else ~ pt AdAx s φ.
Proof.
  induction l as [|φ l IH]; intro Hl.
  - exists []. split.
    + intros t Ht. inversion Ht.
    + intros s Hs φ Hφ. inversion Hφ.
  - destruct (Hl φ (or_introl eq_refl)) as [U [HU Hφ]].
    destruct (IH (fun ψ Hψ => Hl ψ (or_intror Hψ))) as [ts [HT Htests]].
    exists ((U, b) :: ts). split.
    + intros t [Ht | Ht]; [subst t; exact HU | apply HT; exact Ht].
    + intros s Hs ψ [Hψ | Hψ].
      * subst ψ. specialize (Hs (U, b) (or_introl eq_refl)).
        destruct b; cbn [test_holds] in Hs |- *.
        -- apply (proj1 (Hφ s)), Hs.
        -- intro Hpt. apply Hs, (proj2 (Hφ s)), Hpt.
      * apply Htests; [intros t Ht; apply Hs; right; exact Ht | exact Hψ].
Qed.

Lemma canonical_finite_pt_constraints AdAx T :
  finite_satisfiable T -> forall lp ln,
  (forall φ, List.In φ lp -> canonical_signed_theory AdAx T true φ) ->
  (forall φ, List.In φ ln -> canonical_signed_theory AdAx T false φ) ->
  exists s : ep_theory AdAx,
    (forall φ, List.In φ lp -> pt AdAx s φ) /\
    (forall φ, List.In φ ln -> ~ pt AdAx s φ).
Proof.
  intros Hfinite lp ln Hp Hn.
  destruct (canonical_finite_signed_tests AdAx T true lp Hp) as [tp [HTp Htp]].
  destruct (canonical_finite_signed_tests AdAx T false ln Hn) as [tn [HTn Htn]].
  destruct (Hfinite (tp ++ tn)) as [s Hs].
  { intros t Ht. apply in_app_or in Ht. destruct Ht as [Ht | Ht];
      [apply HTp | apply HTn]; exact Ht. }
  exists s. split.
  - apply Htp. intros t Ht. apply Hs, in_or_app. left. exact Ht.
  - apply Htn. intros t Ht. apply Hs, in_or_app. right. exact Ht.
Qed.

Theorem canonical_D3 AdAx : condition_D3 (canonical_general_frame AdAx).
Proof.
  intros T Hadm Hfinite.
  set (G := canonical_signed_theory AdAx T true).
  set (I := canonical_signed_theory AdAx T false).
  destruct (classic (exists φ, I φ)) as [[ψ Hψ] | Hnone].
  - assert (Hpair : ~ pair_extCKH_prv AdAx G I).
    { intros [ln [Hln Hder]].
      destruct (extCKH_finite AdAx G (list_disj ln) Hder)
        as [Fin [HFin [HderFin [lp Hlp]]]].
      (* Keeping one negative requirement also excludes bottom when the
         purported finite disjunction is empty. *)
      destruct (canonical_finite_pt_constraints AdAx T Hfinite lp (ψ :: ln))
        as [s [Hspos Hsneg]].
      { intros φ Hφ. apply HFin, (proj2 (Hlp φ)), Hφ. }
      { intros φ [-> | Hφ]; [exact Hψ | apply Hln, Hφ]. }
      assert (Hdisj : pt AdAx s (list_disj ln)).
      { apply (pt_closed AdAx s). eapply extCKH_monot; [exact HderFin |].
        intros φ Hφ. apply Hspos, (proj1 (Hlp φ)), Hφ. }
      destruct (prime_list_disj ln (pt AdAx s) (pt_prime AdAx s) Hdisj)
        as [φ [[Hφ | Hφ] Hpt]].
      - exact (Hsneg φ (or_intror Hφ) Hpt).
      - subst φ. apply (Hsneg ψ (or_introl eq_refl)).
        apply (pt_closed AdAx s). apply ND_BotE, Id, Hpt. }
    destruct (Lindenbaum_pair AdAx G I Hpair) as [D [HGD [HD [PD Havoid]]]].
    pose proof (prime_of_quasi_prime D PD) as PD'.
    exists (ep_theory_of_prime_theory AdAx D HD PD').
    intros [U b] HT. cbn [test_holds].
    destruct (proj1 (canonical_admissible_pt AdAx U) (Hadm (U, b) HT))
      as [φ Hφ].
    destruct b.
    + apply (proj2 (Hφ _)), HGD. exists U. split; assumption.
    + intro HU. apply (pair_underivable_disjoint AdAx D I Havoid φ).
      * exists U. split; assumption.
      * exact (proj1 (Hφ (ep_theory_of_prime_theory AdAx D HD PD')) HU).
  - (* With no negative requirement, explosion satisfies every constraint;
       no consistency assumption on the positive theory is appropriate. *)
    exists (cexpl AdAx). intros [U b] HT. cbn [test_holds].
    destruct b.
    + exact (adm_expl (canonical_general_frame AdAx) U (Hadm (U, true) HT)).
    + exfalso. apply Hnone.
      destruct (proj1 (canonical_admissible_pt AdAx U) (Hadm (U, false) HT))
        as [φ Hφ].
      exists φ, U. split; assumption.
Qed.

(** Together, D1, D2′, D3 and D4† give the hypotheses of the shared
    persistence theorem for CK-Sahlqvist formulas. *)

Theorem canonical_semi_descriptive_dagger AdAx :
  semi_descriptive_dagger (canonical_general_frame AdAx).
Proof.
  constructor.
  - apply canonical_D1.
  - apply canonical_D2p.
  - apply canonical_D3.
  - apply canonical_D4dagger.
Qed.
