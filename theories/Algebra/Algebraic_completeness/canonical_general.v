(** * A canonical general frame for a schema extension of CK

    Start with the canonical segment model of the Hilbert calculus and
    take formula truth sets as the admissible sets. This general frame
    validates the chosen axiom schemas. Its algebra in turn has a
    descriptive segment frame, where [canonical_segment_countermodel]
    realises the premises of an underivable sequent and refutes its
    conclusion. *)

From Stdlib Require Import Logic.ClassicalChoice.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From GHC Require Import CKH.
From Complseg Require Import general_seg_completeness.
From Algebra.CK_algebras Require Import ck_algebra prime_filters.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Algebra.Representation Require Import algebra_segments general_representation
  segment_descriptive.

(** ** Closing the additional axioms under substitution

    The [AdAx] parameter of the Hilbert system is a predicate on formulas.
    [schema_axioms] takes the formulas in [Lambda] together with all their
    substitution instances. Composition of substitutions proves that the
    resulting family is closed under further substitutions. *)

Definition schema_axioms (Lambda : form -> Prop) (φ : form) : Prop :=
  exists ax sigma, Lambda ax /\ φ = subst sigma ax.

Lemma substitution_identity (φ : form) : subst Var φ = φ.
Proof.
  induction φ; cbn; congruence.
Qed.

Lemma substitution_composition (sigma tau : nat -> form) (φ : form) :
  subst tau (subst sigma φ) = subst (fun p => subst tau (sigma p)) φ.
Proof.
  induction φ; cbn; congruence.
Qed.

Lemma schema_axioms_contains (Lambda : form -> Prop) (φ : form) :
  Lambda φ -> schema_axioms Lambda φ.
Proof.
  intro H. exists φ, Var. split; [exact H | symmetry; apply substitution_identity].
Qed.

Lemma schema_axioms_subst_closed (Lambda : form -> Prop) :
  forall φ, schema_axioms Lambda φ -> forall sigma,
    schema_axioms Lambda (subst sigma φ).
Proof.
  intros φ [ax [tau [Hax ->]]] sigma.
  exists ax, (fun p => subst sigma (tau p)).
  split; [exact Hax | apply substitution_composition].
Qed.

(** ** Formula-definable sets in a model

    Keep the worlds and relations of a model [M], and take as admissible
    the sets defined by formulas in [M]. Closure follows from the forcing
    clauses. For example, the intersection of two definable sets is
    defined by the conjunction of their defining formulas. *)

Definition formula_general_frame (M : model) : general_frame (@fra M).
Proof.
  refine (@Build_general_frame (@fra M)
    (fun U => exists φ, forall x, U x <-> forces M x φ)
    _ _ _ _ _ _ _ _ _ _).
  - intros U V HUV [φ Hφ]. exists φ. intro x.
    rewrite <- Hφ. symmetry. apply HUV.
  - intros U [φ Hφ] x y Hxy Hx.
    apply (proj2 (Hφ y)). eapply Persistence; [apply (proj1 (Hφ x)); exact Hx | exact Hxy].
  - intros U [φ Hφ]. apply (proj2 (Hφ _)), Expl.
  - exists ⊤. intro x. split.
    + intros _ y Hxy Hy. exact Hy.
    + intro H. exact I.
  - exists ⊥. intro x. reflexivity.
  - intros U V [φ Hφ] [ψ Hψ]. exists (φ ∧ ψ). intro x.
    unfold set_meet. cbn [forces]. rewrite Hφ, Hψ. reflexivity.
  - intros U V [φ Hφ] [ψ Hψ]. exists (φ ∨ ψ). intro x.
    unfold set_join. cbn [forces]. rewrite Hφ, Hψ. reflexivity.
  - intros U V [φ Hφ] [ψ Hψ]. exists (φ → ψ). intro x.
    unfold set_imp. cbn [forces]. split; intros H y Hxy Hy.
    + apply (proj1 (Hψ y)), (H y Hxy), (proj2 (Hφ y)), Hy.
    + apply (proj2 (Hψ y)), (H y Hxy), (proj1 (Hφ y)), Hy.
  - intros U [φ Hφ]. exists (□ φ). intro x.
    unfold set_box. cbn [forces]. split; intros H y Hxy z Hyz.
    + apply (proj1 (Hφ z)), (H y Hxy z Hyz).
    + apply (proj2 (Hφ z)), (H y Hxy z Hyz).
  - intros U [φ Hφ]. exists (◊ φ). intro x.
    unfold set_diamond. cbn [forces]. split; intros H y Hxy;
      destruct (H y Hxy) as [z [Hyz Hz]]; exists z; split;
      [exact Hyz | |exact Hyz |].
    + apply (proj1 (Hφ z)). exact Hz.
    + apply (proj2 (Hφ z)). exact Hz.
Defined.

Definition formula_admissible (M : model) (φ : form) :
    admissible_set (formula_general_frame M) :=
  exist _ (fun x => forces M x φ) (ex_intro _ φ (fun x => iff_refl _)).

(** ** Reading admissible valuations as substitutions

    Every admissible value assigned to a variable has a defining formula.
    Choice picks one such formula for each variable, giving a substitution
    [sigma]. Induction then relates forcing under the admissible valuation
    to forcing the substituted formula in the original model. *)

Lemma formula_valuation_representatives (M : model)
    (V : general_valuation (formula_general_frame M)) :
  exists sigma : nat -> form,
    forall p x, aset_holds (V p) x <-> forces M x (sigma p).
Proof.
  apply (@choice nat form
    (fun p φ => forall x, aset_holds (V p) x <-> forces M x φ)).
  intro p. exact (aset_admissible (V p)).
Qed.

Lemma formula_valuation_substitution (M : model)
    (V : general_valuation (formula_general_frame M)) (sigma : nat -> form) :
  (forall p x, aset_holds (V p) x <-> forces M x (sigma p)) ->
  forall φ x, forces (general_model V) x φ <-> forces M x (subst sigma φ).
Proof.
  intro Hsigma. induction φ; intro x.
  - exact (Hsigma n x).
  - reflexivity.
  - cbn [forces subst]. rewrite IHφ1, IHφ2. reflexivity.
  - cbn [forces subst]. rewrite IHφ1, IHφ2. reflexivity.
  - cbn [forces subst]. split; intros H y Hxy Hy.
    + apply (proj1 (IHφ2 y)), (H y Hxy), (proj2 (IHφ1 y)), Hy.
    + apply (proj2 (IHφ2 y)), (H y Hxy), (proj1 (IHφ1 y)), Hy.
  - cbn [forces subst]. split; intros H y Hxy z Hyz.
    + apply (proj1 (IHφ z)), (H y Hxy z Hyz).
    + apply (proj2 (IHφ z)), (H y Hxy z Hyz).
  - cbn [forces subst]. split; intros H y Hxy;
      destruct (H y Hxy) as [z [Hyz Hz]]; exists z; split;
      [exact Hyz | |exact Hyz |].
    + apply (proj1 (IHφ z)). exact Hz.
    + apply (proj2 (IHφ z)). exact Hz.
Qed.

Definition model_substitution (M : model) (sigma : nat -> form) : model :=
  general_model (fun p => formula_admissible M (sigma p)).

Theorem forcing_substitution (M : model) (sigma : nat -> form)
    (φ : form) (w : @nodes (@fra M)) :
  forces (model_substitution M sigma) w φ <-> forces M w (subst sigma φ).
Proof.
  apply formula_valuation_substitution. intros p x. reflexivity.
Qed.

Theorem frame_valid_substitution (F : frame) (φ : form) (sigma : nat -> form) :
  fvalid F φ -> fvalid F (subst sigma φ).
Proof.
  intros H M Hframe w. apply (proj1 (forcing_substitution M sigma φ w)).
  apply (H (model_substitution M sigma) Hframe w).
Qed.

(** ** Validating the schemas on the canonical general frame

    Apply the definable-set construction to the canonical model [CM AdAx].
    The valuation given by the variables recovers its original forcing.
    For an arbitrary admissible valuation, the substitution argument
    reduces validity of an axiom to truth of one of its instances. *)

Definition canonical_general_frame (AdAx : form -> Prop) : general_frame (CF AdAx) :=
  formula_general_frame (CM AdAx).

Definition canonical_base_valuation (AdAx : form -> Prop) :
    general_valuation (canonical_general_frame AdAx) :=
  fun p => formula_admissible (CM AdAx) (# p).

Lemma canonical_base_truth (AdAx : form -> Prop) (φ : form) (w : segment AdAx) :
  forces (general_model (canonical_base_valuation AdAx)) w φ <->
  forces (CM AdAx) w φ.
Proof.
  change (forces (model_substitution (CM AdAx) Var) w φ <-> forces (CM AdAx) w φ).
  rewrite forcing_substitution, substitution_identity. reflexivity.
Qed.

Lemma canonical_axiom_truth (AdAx : form -> Prop) (φ : form) :
  AdAx φ -> forall w, forces (CM AdAx) w φ.
Proof.
  intros Hax w. apply (proj2 (truth_lemma AdAx φ w)).
  apply (@segClosed AdAx w (@head AdAx w)); [left; reflexivity |].
  apply Ax. right. exact Hax.
Qed.

Theorem canonical_general_valid_axiom (AdAx : form -> Prop) :
  (forall ax, AdAx ax -> forall sigma, AdAx (subst sigma ax)) ->
  forall φ, AdAx φ -> general_valid (canonical_general_frame AdAx) φ.
Proof.
  intros Hclosed φ Hφ V w.
  destruct (formula_valuation_representatives (CM AdAx) V) as [sigma Hsigma].
  apply (proj2 (formula_valuation_substitution (CM AdAx) V sigma Hsigma φ w)).
  apply canonical_axiom_truth. apply Hclosed. exact Hφ.
Qed.

Theorem canonical_general_validates (Lambda : form -> Prop) (φ : form) :
  Lambda φ -> general_valid (canonical_general_frame (schema_axioms Lambda)) φ.
Proof.
  intro Hφ. apply canonical_general_valid_axiom.
  - apply schema_axioms_subst_closed.
  - apply schema_axioms_contains. exact Hφ.
Qed.

(** ** From the canonical algebra to its descriptive segment frame

    The admissible sets just constructed form [canonical_algebra].
    Applying the algebraic segment representation to this algebra gives
    a descriptive general frame and transports validity of the schemas. *)

Definition canonical_algebra (Lambda : form -> Prop) : ck_algebra :=
  general_algebra (canonical_general_frame (schema_axioms Lambda)).

Definition canonical_segment_general (Lambda : form -> Prop) :
    general_frame (segment_frame (canonical_algebra Lambda)) :=
  segment_general_frame (canonical_algebra Lambda).

Theorem canonical_segment_descriptive (Lambda : form -> Prop) :
  descriptive (canonical_segment_general Lambda).
Proof.
  apply algebra_segment_descriptive.
Qed.

Theorem canonical_segment_validates (Lambda : form -> Prop) (φ : form) :
  Lambda φ -> general_valid (canonical_segment_general Lambda) φ.
Proof.
  intro Hφ. apply (proj1 (algebra_segment_validity (canonical_algebra Lambda) φ)).
  apply (proj1 (general_valid_iff_alg_valid
    (canonical_general_frame (schema_axioms Lambda)) φ)).
  apply canonical_general_validates. exact Hφ.
Qed.

(** ** Transporting a countermodel

    At a world [x], the admissible sets containing [x] form its evaluation
    filter. The trivial segment built from that filter agrees with [x] on
    every formula under the transported valuation. In particular, we can
    take a canonical world supplied by the Lindenbaum construction and
    carry its premises and refuted conclusion to the descriptive frame. *)

Lemma segment_evaluation_truth {F : frame} (G : general_frame F)
    (V : general_valuation G) (x : @nodes F) (φ : form) :
  forces (general_model (fun p => @theta_admissible (general_algebra G) (V p)))
    (trivial_segment (evaluation_filter G x)) φ <->
  forces (general_model V) x φ.
Proof.
  rewrite theta_truth.
  change (aset_holds (alg_eval (general_algebra G) V φ) x <->
    forces (general_model V) x φ).
  apply general_algebra_truth.
Qed.

Definition canonical_segment_valuation (Lambda : form -> Prop) :
    general_valuation (canonical_segment_general Lambda) :=
  fun p => @theta_admissible (canonical_algebra Lambda)
    (canonical_base_valuation (schema_axioms Lambda) p).

Theorem canonical_segment_countermodel (Lambda Gamma : form -> Prop) (φ : form) :
  ~ extCKH_prv (schema_axioms Lambda) Gamma φ ->
  exists (V : general_valuation (canonical_segment_general Lambda))
      (s : alg_segment (canonical_algebra Lambda)),
    (forall ψ, Gamma ψ -> forces (general_model V) s ψ) /\
    ~ forces (general_model V) s φ.
Proof.
  intro Hnot.
  destruct (Lindenbaum_segment (schema_axioms Lambda) φ Gamma Hnot)
    as [w [HGamma Hφ]].
  exists (canonical_segment_valuation Lambda),
    (trivial_segment (evaluation_filter
      (canonical_general_frame (schema_axioms Lambda)) w)).
  split.
  - intros ψ Hψ. apply (proj2 (segment_evaluation_truth
      (canonical_general_frame (schema_axioms Lambda))
      (canonical_base_valuation (schema_axioms Lambda)) w ψ)).
    apply (proj2 (canonical_base_truth (schema_axioms Lambda) ψ w)).
    apply (proj2 (truth_lemma (schema_axioms Lambda) ψ w)).
    apply HGamma. exact Hψ.
  - intro H. apply Hφ.
    apply (proj1 (truth_lemma (schema_axioms Lambda) φ w)).
    apply (proj1 (canonical_base_truth (schema_axioms Lambda) φ w)).
    apply (proj1 (segment_evaluation_truth
      (canonical_general_frame (schema_axioms Lambda))
      (canonical_base_valuation (schema_axioms Lambda)) w φ)).
    exact H.
Qed.
