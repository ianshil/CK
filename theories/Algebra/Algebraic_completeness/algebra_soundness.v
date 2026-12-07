(** * Degree-preserving soundness

    Let [A] be a CK-algebra validating the chosen additional axioms.
    If a derivation proves [φ] from [Gamma], then under every valuation
    each common lower bound of the premises is also below the value of [φ].
    Taking the lower bound to be top recovers preservation of truth. *)

From Stdlib Require Import Sets.Ensembles.
From Syntax Require Import im_syntax.
From GHC Require Import CKH.
From Algebra.CK_algebras Require Import ck_algebra.
From Algebra.Algebraic_completeness Require Import canonical_general.

(** ** From schemas to their instances

    To evaluate a substitution instance, assign each variable the value
    of its substituting formula. This gives an explicit valuation, so
    validity of a schema entails validity of every instance. *)

Lemma alg_eval_substitution (A : ck_algebra)
    (V : nat -> alg_carrier A) (sigma : nat -> form) (φ : form) :
  alg_eval A V (subst sigma φ) =
  alg_eval A (fun p => alg_eval A V (sigma p)) φ.
Proof.
  induction φ; cbn; congruence.
Qed.

Lemma alg_valid_schema_axioms (A : ck_algebra) (Lambda : form -> Prop) :
  (forall ax, Lambda ax -> alg_valid A ax) ->
  forall φ, schema_axioms Lambda φ -> alg_valid A φ.
Proof.
  intros Hvalid φ [ax [sigma [Hax ->]]] V.
  rewrite alg_eval_substitution. apply Hvalid, Hax.
Qed.

(** ** Validity of the CK axioms

    An implication has value top whenever the antecedent lies below the
    consequent. This lets us verify the intuitionistic axioms by lattice
    inequalities. The two modal axioms then use preservation of meets by
    box and the mixed box-diamond law. *)

Section AlgebraicAxioms.
  Context {A : ck_algebra}.

  Lemma alg_imp_eq_top (a b : alg_carrier A) :
    alg_le a b -> alg_imp a b = alg_top.
  Proof.
    intro H. apply alg_le_antisym; [apply alg_le_top |].
    apply (proj1 (alg_imp_adjoint _ _ _)).
    rewrite alg_meet_comm, alg_meet_top. exact H.
  Qed.

  Lemma alg_imp_apply (x a b : alg_carrier A) :
    alg_le x (alg_imp a b) -> alg_le x a -> alg_le x b.
  Proof.
    intros Himp Ha.
    eapply (alg_le_trans x (alg_meet (alg_imp a b) a) b).
    - apply alg_le_meet; assumption.
    - apply alg_imp_elim.
  Qed.

  Lemma algebra_intuitionistic_axiom_valid (φ : form) :
    IAxioms φ -> alg_valid A φ.
  Proof.
    intros Hax V. destruct Hax; subst; cbn; apply alg_imp_eq_top.
    - apply (proj1 (alg_imp_adjoint _ _ _)), alg_meet_le_l.
    - apply (proj1 (alg_imp_adjoint _ _ _)).
      apply (proj1 (alg_imp_adjoint _ _ _)).
      eapply alg_imp_apply.
      + eapply alg_imp_apply.
        * eapply alg_le_trans; [apply alg_meet_le_l | apply alg_meet_le_l].
        * apply alg_meet_le_r.
      + eapply alg_imp_apply.
        * eapply alg_le_trans; [apply alg_meet_le_l | apply alg_meet_le_r].
        * apply alg_meet_le_r.
    - apply alg_le_join_l.
    - apply alg_le_join_r.
    - apply (proj1 (alg_imp_adjoint _ _ _)).
      apply (proj1 (alg_imp_adjoint _ _ _)).
      rewrite alg_meet_join_distrib. apply alg_join_le.
      + eapply alg_imp_apply.
        * eapply alg_le_trans; [apply alg_meet_le_l | apply alg_meet_le_l].
        * apply alg_meet_le_r.
      + eapply alg_imp_apply.
        * eapply alg_le_trans; [apply alg_meet_le_l | apply alg_meet_le_r].
        * apply alg_meet_le_r.
    - apply alg_meet_le_l.
    - apply alg_meet_le_r.
    - apply (proj1 (alg_imp_adjoint _ _ _)).
      apply (proj1 (alg_imp_adjoint _ _ _)).
      apply alg_le_meet.
      + eapply alg_imp_apply.
        * eapply alg_le_trans; [apply alg_meet_le_l | apply alg_meet_le_l].
        * apply alg_meet_le_r.
      + eapply alg_imp_apply.
        * eapply alg_le_trans; [apply alg_meet_le_l | apply alg_meet_le_r].
        * apply alg_meet_le_r.
    - apply alg_bot_le.
  Qed.

  Lemma algebra_modal_axiom_valid (φ : form) :
    MAxioms φ -> alg_valid A φ.
  Proof.
    intros Hax V. destruct Hax; subst; cbn; apply alg_imp_eq_top;
      apply (proj1 (alg_imp_adjoint _ _ _)).
    - rewrite <- alg_box_meet. apply alg_box_monotone, alg_imp_elim.
    - eapply alg_le_trans; [apply alg_box_diamond |].
      apply alg_diamond_monotone, alg_imp_elim.
  Qed.

  Theorem algebra_axiom_valid (φ : form) :
    Axioms φ -> alg_valid A φ.
  Proof.
    intros [H | H];
      auto using algebra_intuitionistic_axiom_valid, algebra_modal_axiom_valid.
  Qed.
End AlgebraicAxioms.

(** ** From axioms to derivations

    Modus ponens preserves the chosen lower bound by [alg_imp_apply].
    In the necessitation case the premise is a theorem. Its induction
    hypothesis can therefore be applied at top, and box preserves top. *)

Theorem algebra_degree_soundness (A : ck_algebra) (AdAx : form -> Prop) :
  (forall ax, AdAx ax -> alg_valid A ax) ->
  forall Gamma φ, extCKH_prv AdAx Gamma φ ->
  forall V a,
    (forall ψ, Gamma ψ -> alg_le a (alg_eval A V ψ)) ->
    alg_le a (alg_eval A V φ).
Proof.
  intros Hvalid Gamma φ Hprv. induction Hprv; intros V a Hprem.
  - apply Hprem, H.
  - destruct H as [Hax | Hax].
    + rewrite (algebra_axiom_valid A0 Hax V). apply alg_le_top.
    + rewrite (Hvalid A0 Hax V). apply alg_le_top.
  - eapply alg_imp_apply; [apply IHHprv1 | apply IHHprv2]; exact Hprem.
  - cbn. assert (Htop : alg_eval A V A0 = alg_top).
    { apply alg_le_antisym; [apply alg_le_top |].
      apply IHHprv. intros ψ Hempty. inversion Hempty. }
    rewrite Htop, alg_box_top. apply alg_le_top.
Qed.
