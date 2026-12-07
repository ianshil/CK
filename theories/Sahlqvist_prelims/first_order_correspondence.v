From Stdlib Require Import List Lia.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import
  sahlqvist_syntax sahlqvist_semantics minimum_valuation
  first_order first_order_minimum.

Import ListNotations.

(** * Translating a formula under the minimum valuation

    For a fixed branch, each proposition letter is translated by the
    first-order formula for its minimum valuation. The root [s] stays
    fixed as the evaluation world [t] changes under quantifiers.
    Shifting the terms keeps their variables free of capture. *)
    
Fixpoint minimum_translation (b : branch) (φ : form)
    (s t : fo_term) : fo_formula :=
  match φ with
  | # p => minimum_atom b s t p
  | ⊥ => FOEq t FOExpl
  | ψ ∧ χ => FOAnd (minimum_translation b ψ s t)
      (minimum_translation b χ s t)
  | ψ ∨ χ => FOOr (minimum_translation b ψ s t)
      (minimum_translation b χ s t)
  | ψ → χ => FOAll
      (FOImp (FOAnd (FOLe (term_shift t) (FOVar 0))
        (minimum_translation b ψ (term_shift s) (FOVar 0)))
        (minimum_translation b χ (term_shift s) (FOVar 0)))
  | □ ψ => FOAll (FOImp (FOLe (term_shift t) (FOVar 0))
      (FOAll (FOImp (FORel (FOVar 1) (FOVar 0))
        (minimum_translation b ψ (term_shift (term_shift s)) (FOVar 0)))))
  | ◊ ψ => FOAll (FOImp (FOLe (term_shift t) (FOVar 0))
      (FOEx (FOAnd (FORel (FOVar 1) (FOVar 0))
        (minimum_translation b ψ (term_shift (term_shift s)) (FOVar 0)))))
  end.

Theorem minimum_translation_correct (F : frame)
    (P : nat -> @nodes F -> Prop) (b : branch) (φ : form) :
  forall rho s t,
  fo_eval F P rho (minimum_translation b φ s t) <->
  forces (vmodel (minimum_valuation F (term_eval rho s) b))
    (term_eval rho t) φ.
Proof.
  induction φ; intros rho s t.
  - apply minimum_atom_correct.
  - reflexivity.
  - cbn [minimum_translation fo_eval forces].
    rewrite IHφ1, IHφ2. reflexivity.
  - cbn [minimum_translation fo_eval forces].
    rewrite IHφ1, IHφ2. reflexivity.
  - cbn [minimum_translation fo_eval forces].
    split; intros H y;
      pose proof (IHφ1 (fo_push y rho) (term_shift s) (FOVar 0)) as IH1;
      pose proof (IHφ2 (fo_push y rho) (term_shift s) (FOVar 0)) as IH2;
      rewrite term_shift_eval in IH1, IH2;
      cbn [term_eval fo_push] in IH1, IH2.
    + intros Hty Hφ.
      apply (proj1 IH2).
      apply H. split.
      * rewrite term_shift_eval. exact Hty.
      * apply (proj2 IH1). exact Hφ.
    + intros [Hty Hφ].
      apply (proj2 IH2).
      apply H.
      * rewrite term_shift_eval in Hty. exact Hty.
      * apply (proj1 IH1). exact Hφ.
  - cbn [minimum_translation fo_eval forces].
    split; intros H y Hty z Hyz.
    + pose proof (H y) as Hy.
      rewrite term_shift_eval in Hy.
      specialize (Hy Hty z Hyz).
      apply (proj1 (IHφ (fo_push z (fo_push y rho))
        (term_shift (term_shift s)) (FOVar 0))) in Hy.
      rewrite !term_shift_eval in Hy. exact Hy.
    + apply (proj2 (IHφ (fo_push z (fo_push y rho))
        (term_shift (term_shift s)) (FOVar 0))).
      rewrite !term_shift_eval. cbn [term_eval fo_push].
      rewrite term_shift_eval in Hty. exact (H y Hty z Hyz).
  - cbn [minimum_translation fo_eval forces].
    split; intros H y Hty.
    + pose proof (H y) as Hy. rewrite term_shift_eval in Hy.
      destruct (Hy Hty) as [z [Hyz Hz]]. exists z. split; [exact Hyz |].
      apply (proj1 (IHφ (fo_push z (fo_push y rho))
        (term_shift (term_shift s)) (FOVar 0))) in Hz.
      rewrite !term_shift_eval in Hz. exact Hz.
    + rewrite term_shift_eval in Hty.
      destruct (H y Hty) as [z [Hyz Hz]]. exists z. split; [exact Hyz |].
      apply (proj2 (IHφ (fo_push z (fo_push y rho))
        (term_shift (term_shift s)) (FOVar 0))).
      rewrite !term_shift_eval. exact Hz.
Qed.

Lemma minimum_translation_pure (b : branch) (φ : form) :
  forall s t, fo_pure (minimum_translation b φ s t).
Proof.
  induction φ; intros s t; cbn [minimum_translation fo_pure];
    auto using minimum_atom_pure.
Qed.

Lemma minimum_translation_scoped (b : branch) (φ : form) :
  forall k s t, term_scoped k s -> term_scoped k t ->
    fo_scoped k (minimum_translation b φ s t).
Proof.
  induction φ; intros k s t Hs Ht; cbn [minimum_translation fo_scoped].
  - apply minimum_atom_scoped; assumption.
  - split; [exact Ht | exact I].
  - split; [apply IHφ1 | apply IHφ2]; assumption.
  - split; [apply IHφ1 | apply IHφ2]; assumption.
  - repeat split.
    + apply term_shift_scoped. exact Ht.
    + cbn [term_scoped]. lia.
    + apply IHφ1; [apply term_shift_scoped; exact Hs | cbn [term_scoped]; lia].
    + apply IHφ2; [apply term_shift_scoped; exact Hs | cbn [term_scoped]; lia].
  - repeat split.
    + apply term_shift_scoped. exact Ht.
    + cbn [term_scoped]. lia.
    + cbn [term_scoped]. lia.
    + cbn [term_scoped]. lia.
    + apply IHφ; [apply term_shift_scoped, term_shift_scoped; exact Hs |
        cbn [term_scoped]; lia].
  - repeat split.
    + apply term_shift_scoped. exact Ht.
    + cbn [term_scoped]. lia.
    + cbn [term_scoped]. lia.
    + cbn [term_scoped]. lia.
    + apply IHφ; [apply term_shift_scoped, term_shift_scoped; exact Hs |
        cbn [term_scoped]; lia].
Qed.

(** * Assembling the correspondent

    At the root we test the consequent [ψ] under the minimum valuation
    for each branch of the antecedent. We conjoin these first-order tests
    and quantify universally over the root to obtain a sentence. *)

Fixpoint branch_correspondents (bs : list branch) (ψ : form)
    (t : fo_term) : fo_formula :=
  match bs with
  | [] => FOTrue
  | b :: rest => FOAnd (minimum_translation b ψ t t)
      (branch_correspondents rest ψ t)
  end.

Definition correspondent (a : antecedent) (ψ : form) : fo_formula :=
  FOAll (branch_correspondents (antecedent_dnf a) ψ (FOVar 0)).

Lemma branch_correspondents_correct (F : frame)
    (P : nat -> @nodes F -> Prop) (rho : nat -> @nodes F)
    (bs : list branch) (ψ : form) (t : fo_term) :
  fo_eval F P rho (branch_correspondents bs ψ t) <->
  forall b, In b bs ->
    forces (vmodel (minimum_valuation F (term_eval rho t) b))
      (term_eval rho t) ψ.
Proof.
  induction bs as [|b bs IH].
  - cbn [branch_correspondents fo_eval]. split; [intros _ b Hb; inversion Hb | auto].
  - cbn [branch_correspondents fo_eval].
    rewrite minimum_translation_correct, IH. split.
    + intros [Hb Hbs] c [Hc | Hc]; [subst c; exact Hb | apply Hbs; exact Hc].
    + intro H. split; [apply H; left; reflexivity |].
      intros c Hc. apply H. right. exact Hc.
Qed.

(** * Correctness on frames

    The resulting sentence is pure and closed. For a positive consequent,
    the minimum-valuation theorem identifies its truth on a frame with
    validity of the original implication. *)

Theorem correspondent_pure (a : antecedent) (ψ : form) :
  fo_pure (correspondent a ψ).
Proof.
  unfold correspondent. cbn [fo_pure].
  induction (antecedent_dnf a) as [|b bs IH]; cbn [branch_correspondents fo_pure];
    auto using minimum_translation_pure.
Qed.

Theorem correspondent_closed (a : antecedent) (ψ : form) :
  fo_scoped 0 (correspondent a ψ).
Proof.
  unfold correspondent. cbn [fo_scoped].
  induction (antecedent_dnf a) as [|b bs IH]; cbn [branch_correspondents fo_scoped].
  - exact I.
  - split; [apply minimum_translation_scoped; cbn [term_scoped]; lia | exact IH].
Qed.

Theorem correspondent_correct (F : frame) (a : antecedent) (ψ : form) :
  positive ψ -> forall P rho,
  fo_eval F P rho (correspondent a ψ) <->
  fvalid F (antecedent_form a → ψ).
Proof.
  intros Hpositive P rho.
  rewrite (sahlqvist_fvalid_minimum F a ψ Hpositive).
  unfold correspondent. cbn [fo_eval]. split.
  - intros H w.
    exact (proj1 (branch_correspondents_correct F P (fo_push w rho)
      (antecedent_dnf a) ψ (FOVar 0)) (H w)).
  - intros H w.
    exact (proj2 (branch_correspondents_correct F P (fo_push w rho)
      (antecedent_dnf a) ψ (FOVar 0)) (H w)).
Qed.
