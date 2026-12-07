(** * Completeness for degree-preserving consequence

    [algebra_degree_completeness] identifies derivability from arbitrary
    premises with degree-preserving consequence over the CK-algebras
    validating the axiom schemas. The finite list of premises matters in
    both directions. A derivation uses only finitely many premises, and a
    single canonical algebra suffices to refute every candidate list for
    an underivable sequent.

    Definition 2.5 and Theorem 2.9 are from Section 2.2 of
    {{https://arxiv.org/abs/2601.03762v2}Duality for Constructive Modal Logics}
    by Jim de Groot, Ian Shillito and Ranald Clouston. *)

From Stdlib Require Import Lists.List Logic.Classical_Prop.
From Syntax Require Import im_syntax.
From GHC Require Import CKH logic.
From Complseg Require Import general_seg_completeness.
From Algebra.CK_algebras Require Import ck_algebra.
From Algebra.General_frames Require Import general_frames.
From Algebra.Algebraic_completeness Require Import canonical_general algebra_soundness.

(** ** Algebraic consequence for a class of algebras

    The class determined by [Lambda] validates every schema under every
    algebra valuation. The corresponding calculus includes all substitution
    instances of these schemas. *)

Definition ck_algebra_class (Lambda : form -> Prop) (A : ck_algebra) : Prop :=
  forall φ, Lambda φ -> alg_valid A φ.

(** Definition 2.5: the finite witness is chosen before the algebra,
    valuation, and degree.  Lists represent finite sets; repetitions do not
    affect the lower-bound condition.  The empty list is allowed. *)

Definition degree_preserving_consequence (C : ck_algebra -> Prop)
    (Gamma : form -> Prop) (φ : form) : Prop :=
  exists l : list form,
    (forall ψ, List.In ψ l -> Gamma ψ) /\
    forall A, C A -> forall (V : nat -> alg_carrier A) a,
      (forall ψ, List.In ψ l -> alg_le a (alg_eval A V ψ)) ->
      alg_le a (alg_eval A V φ).

(** ** Combining the premises into one algebra element

    The meet of the values in a finite list is their greatest common lower
    bound. For the empty list it is top. Degree preservation can thus be
    tested by comparing the premise meet with the value of the conclusion. *)

Fixpoint alg_premise_meet (A : ck_algebra) (V : nat -> alg_carrier A)
    (l : list form) : alg_carrier A :=
  match l with
  | nil => alg_top
  | cons φ rest => alg_meet (alg_eval A V φ) (alg_premise_meet A V rest)
  end.

Lemma alg_premise_meet_lower_bound (A : ck_algebra)
    (V : nat -> alg_carrier A) (l : list form) (a : alg_carrier A) :
  alg_le a (alg_premise_meet A V l) <->
  forall ψ, List.In ψ l -> alg_le a (alg_eval A V ψ).
Proof.
  induction l as [|φ rest IH]; cbn.
  - split; [intros _ ψ H; contradiction | intros _; apply alg_le_top].
  - split.
    + intros H ψ [<- | Hψ].
      * eapply alg_le_trans; [exact H | apply alg_meet_le_l].
      * apply (proj1 IH); [|exact Hψ].
        eapply alg_le_trans; [exact H | apply alg_meet_le_r].
    + intro H. apply alg_le_meet.
      * apply H. left. reflexivity.
      * apply (proj2 IH). intros ψ Hψ. apply H. right. exact Hψ.
Qed.

Lemma alg_premise_meet_below (A : ck_algebra)
    (V : nat -> alg_carrier A) (l : list form) (φ : form) :
  List.In φ l -> alg_le (alg_premise_meet A V l) (alg_eval A V φ).
Proof.
  apply (proj1 (alg_premise_meet_lower_bound A V l _)), alg_le_refl.
Qed.

Theorem degree_preserving_consequence_meet (C : ck_algebra -> Prop)
    (Gamma : form -> Prop) (φ : form) :
  degree_preserving_consequence C Gamma φ <->
  exists l : list form,
    (forall ψ, List.In ψ l -> Gamma ψ) /\
    forall A, C A -> forall V,
      alg_le (alg_premise_meet A V l) (alg_eval A V φ).
Proof.
  split; intros [l [Hl H]]; exists l; split; [exact Hl | |exact Hl |].
  - intros A HA V. apply H; [exact HA | apply alg_premise_meet_below].
  - intros A HA V a Ha. eapply alg_le_trans.
    + apply (proj2 (alg_premise_meet_lower_bound A V l a)). exact Ha.
    + apply H. exact HA.
Qed.

(** ** A counterexample in the canonical algebra

    The canonical algebra belongs to the class because its general frame
    validates [Lambda]. Under the canonical valuation a world belongs to
    the premise meet exactly when its segment head contains every formula
    on the list. This turns a canonical counterworld into a failure of the
    required algebraic inequality. *)

Lemma canonical_algebra_in_class (Lambda : form -> Prop) :
  ck_algebra_class Lambda (canonical_algebra Lambda).
Proof.
  intros φ Hφ. apply (proj1 (general_valid_iff_alg_valid
    (canonical_general_frame (schema_axioms Lambda)) φ)).
  apply canonical_general_validates. exact Hφ.
Qed.

Lemma canonical_premise_meet_truth (Lambda : form -> Prop) (l : list form)
    (w : segment (schema_axioms Lambda)) :
  aset_holds (alg_premise_meet (canonical_algebra Lambda)
    (canonical_base_valuation (schema_axioms Lambda)) l) w <->
  forall ψ, List.In ψ l -> @head (schema_axioms Lambda) w ψ.
Proof.
  induction l as [|φ rest IH].
  - cbn. split; [intros _ ψ H; contradiction | intros _; exact I].
  - change ((aset_holds (alg_eval (canonical_algebra Lambda)
      (canonical_base_valuation (schema_axioms Lambda)) φ) w /\
      aset_holds (alg_premise_meet (canonical_algebra Lambda)
        (canonical_base_valuation (schema_axioms Lambda)) rest) w) <->
      forall ψ, List.In ψ (φ :: rest) -> @head (schema_axioms Lambda) w ψ).
    rewrite general_algebra_truth, canonical_base_truth, truth_lemma, IH.
    cbn. split.
    + intros [Hφ Hrest] ψ [<- | Hψ]; [exact Hφ |apply Hrest; exact Hψ].
    + intro H. split; [apply H; left; reflexivity |].
      intros ψ Hψ. apply H. right. exact Hψ.
Qed.

(** A failed derivation has a counterexample in one fixed algebra and under
    one fixed valuation, for every finite subset of its premises.  No passage
    to algebraic segments, prime-filter representation, or morphisms is used. *)

Theorem canonical_degree_counterexample (Lambda Gamma : form -> Prop) (φ : form) :
  ~ extCKH_prv (schema_axioms Lambda) Gamma φ ->
  forall l : list form, (forall ψ, List.In ψ l -> Gamma ψ) ->
    ~ alg_le (alg_premise_meet (canonical_algebra Lambda)
        (canonical_base_valuation (schema_axioms Lambda)) l)
      (alg_eval (canonical_algebra Lambda)
        (canonical_base_valuation (schema_axioms Lambda)) φ).
Proof.
  intros Hnot l Hl Hle.
  destruct (Lindenbaum_segment (schema_axioms Lambda) φ Gamma Hnot)
    as [w [HGamma Hφ]].
  apply Hφ. apply (proj1 (truth_lemma (schema_axioms Lambda) φ w)).
  apply (proj1 (canonical_base_truth (schema_axioms Lambda) φ w)).
  apply (proj1 (general_algebra_truth
    (canonical_general_frame (schema_axioms Lambda))
    (canonical_base_valuation (schema_axioms Lambda)) φ w)).
  apply Hle. apply (proj2 (canonical_premise_meet_truth Lambda l w)).
  intros ψ Hψ. apply HGamma, Hl. exact Hψ.
Qed.

(** ** Soundness and completeness

    For soundness, extract the finite premises actually used by a derivation
    and apply [algebra_degree_soundness]. Conversely, a finite list witnessing
    consequence would have to satisfy the meet inequality in the canonical
    algebra, where [canonical_degree_counterexample] rules out such a list
    for an underivable sequent. *)

Theorem algebra_degree_soundness_finite (Lambda Gamma : form -> Prop) (φ : form) :
  extCKH_prv (schema_axioms Lambda) Gamma φ ->
  degree_preserving_consequence (ck_algebra_class Lambda) Gamma φ.
Proof.
  intro Hprv.
  destruct (extCKH_finite (schema_axioms Lambda) Gamma φ Hprv)
    as [Fin [Hsub [Hfin [l Hl]]]].
  exists l. split.
  - intros ψ Hψ. apply Hsub, (proj2 (Hl ψ)). exact Hψ.
  - intros A HA V a Hpremises.
    eapply (algebra_degree_soundness A (schema_axioms Lambda)); [|exact Hfin |].
    + apply alg_valid_schema_axioms. exact HA.
    + intros ψ Hψ. apply Hpremises, (proj1 (Hl ψ)). exact Hψ.
Qed.

(** Theorem 2.9, for arbitrary premise sets and arbitrary axiom schemas. *)

Theorem algebra_degree_completeness (Lambda Gamma : form -> Prop) (φ : form) :
  extCKH_prv (schema_axioms Lambda) Gamma φ <->
  degree_preserving_consequence (ck_algebra_class Lambda) Gamma φ.
Proof.
  split; [apply algebra_degree_soundness_finite |].
  intro H. apply NNPP. intro Hnot.
  apply degree_preserving_consequence_meet in H.
  destruct H as [l [Hl Hle]].
  apply (canonical_degree_counterexample Lambda Gamma φ Hnot l Hl).
  apply Hle, canonical_algebra_in_class.
Qed.

Print Assumptions algebra_degree_soundness_finite.
Print Assumptions canonical_degree_counterexample.
Print Assumptions algebra_degree_completeness.
