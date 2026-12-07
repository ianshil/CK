From Stdlib Require Import Arith.PeanoNat Lia.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import sahlqvist_semantics.

(** * First-order syntax for CK frames

    Terms name worlds. The language has a constant for the exploding world,
    symbols for the intuitionistic and modal relations, and a unary predicate
    for each proposition letter. World variables use de Bruijn indices, with
    zero naming the most recently bound world. Predicate indices are separate. *)

Inductive fo_term : Type :=
| FOVar (n : nat)
| FOExpl.

Inductive fo_formula : Type :=
| FOFalse
| FOTrue
| FOEq (s t : fo_term)
| FOLe (s t : fo_term)
| FORel (s t : fo_term)
| FOPred (p : nat) (t : fo_term)
| FOAnd (α β : fo_formula)
| FOOr (α β : fo_formula)
| FOImp (α β : fo_formula)
| FOAll (α : fo_formula)
| FOEx (α : fo_formula).

(** * Interpretation on a frame

    Evaluation takes an assignment of worlds to free variables and an
    interpretation of the unary predicates. Quantifying over a world
    extends the assignment by placing that world at index zero. *)

Definition fo_push {F : frame} (w : @nodes F)
    (rho : nat -> @nodes F) : nat -> @nodes F :=
  fun n => match n with O => w | S k => rho k end.

Definition term_eval {F : frame} (rho : nat -> @nodes F)
    (t : fo_term) : @nodes F :=
  match t with
  | FOVar n => rho n
  | FOExpl => @expl F
  end.

Fixpoint fo_eval (F : frame) (P : nat -> @nodes F -> Prop)
    (rho : nat -> @nodes F) (α : fo_formula) : Prop :=
  match α with
  | FOFalse => False
  | FOTrue => True
  | FOEq s t => term_eval rho s = term_eval rho t
  | FOLe s t => @ireachable F (term_eval rho s) (term_eval rho t)
  | FORel s t => @mreachable F (term_eval rho s) (term_eval rho t)
  | FOPred p t => P p (term_eval rho t)
  | FOAnd β γ => fo_eval F P rho β /\ fo_eval F P rho γ
  | FOOr β γ => fo_eval F P rho β \/ fo_eval F P rho γ
  | FOImp β γ => fo_eval F P rho β -> fo_eval F P rho γ
  | FOAll β => forall w, fo_eval F P (fo_push w rho) β
  | FOEx β => exists w, fo_eval F P (fo_push w rho) β
  end.

(** A default interpretation for closed, pure frame conditions.  The
    independence from the chosen predicates and environment is certified
    below by [fo_pure_eval] and [fo_eval_scoped]. *)
    
Definition frame_satisfies (F : frame) (α : fo_formula) : Prop :=
  fo_eval F (fun _ _ => False) (fun _ => @expl F) α.

(** * Scope and purity

    Scope records which free world variables a formula may use. Shifting
    a term preserves its denotation when we introduce a new bound world.
    Purity records whether a formula uses only the frame vocabulary. *)

Definition term_shift (t : fo_term) : fo_term :=
  match t with FOVar n => FOVar (S n) | FOExpl => FOExpl end.

Definition term_scoped (k : nat) (t : fo_term) : Prop :=
  match t with FOVar n => n < k | FOExpl => True end.

Fixpoint fo_scoped (k : nat) (α : fo_formula) : Prop :=
  match α with
  | FOFalse | FOTrue => True
  | FOEq s t | FOLe s t | FORel s t =>
      term_scoped k s /\ term_scoped k t
  | FOPred _ t => term_scoped k t
  | FOAnd β γ | FOOr β γ | FOImp β γ =>
      fo_scoped k β /\ fo_scoped k γ
  | FOAll β | FOEx β => fo_scoped (S k) β
  end.

Fixpoint fo_pure (α : fo_formula) : Prop :=
  match α with
  | FOFalse | FOTrue | FOEq _ _ | FOLe _ _ | FORel _ _ => True
  | FOPred _ _ => False
  | FOAnd β γ | FOOr β γ | FOImp β γ => fo_pure β /\ fo_pure γ
  | FOAll β | FOEx β => fo_pure β
  end.

Lemma term_shift_eval {F : frame} (w : @nodes F)
    (rho : nat -> @nodes F) (t : fo_term) :
  term_eval (fo_push w rho) (term_shift t) = term_eval rho t.
Proof.
  destruct t; reflexivity.
Qed.

Lemma term_shift_scoped (k : nat) (t : fo_term) :
  term_scoped k t -> term_scoped (S k) (term_shift t).
Proof.
  destruct t; cbn [term_scoped term_shift]; auto with arith.
Qed.

(** * Standard translation

    The translation expresses forcing of [φ] at the world named by [t].
    Proposition letters become unary predicates, and the clauses for
    implication and the modalities quantify over the worlds in their
    forcing clauses. *)

Fixpoint standard_translation (φ : form) (t : fo_term) : fo_formula :=
  match φ with
  | # p => FOPred p t
  | ⊥ => FOEq t FOExpl
  | ψ ∧ χ =>
      FOAnd (standard_translation ψ t) (standard_translation χ t)
  | ψ ∨ χ =>
      FOOr (standard_translation ψ t) (standard_translation χ t)
  | ψ → χ =>
      FOAll (FOImp (FOLe (term_shift t) (FOVar 0))
        (FOImp (standard_translation ψ (FOVar 0))
               (standard_translation χ (FOVar 0))))
  | □ ψ =>
      FOAll (FOImp (FOLe (term_shift t) (FOVar 0))
        (FOAll (FOImp (FORel (FOVar 1) (FOVar 0))
          (standard_translation ψ (FOVar 0)))))
  | ◊ ψ =>
      FOAll (FOImp (FOLe (term_shift t) (FOVar 0))
        (FOEx (FOAnd (FORel (FOVar 1) (FOVar 0))
          (standard_translation ψ (FOVar 0)))))
  end.

Theorem standard_translation_correct {F : frame} (V : valuation F)
    (φ : form) (rho : nat -> @nodes F) (t : fo_term) :
  fo_eval F (fun p w => vholds V w p) rho (standard_translation φ t)
  <-> forces (vmodel V) (term_eval rho t) φ.
Proof.
  revert rho t. induction φ; intros rho t.
  - reflexivity.
  - reflexivity.
  - cbn [standard_translation fo_eval forces].
    rewrite IHφ1, IHφ2. reflexivity.
  - cbn [standard_translation fo_eval forces].
    rewrite IHφ1, IHφ2. reflexivity.
  - cbn [standard_translation fo_eval forces].
    split; intros H y Hxy.
    + intros Hψ.
      apply (proj1 (IHφ2 (fo_push y rho) (FOVar 0))).
      apply H.
      * rewrite term_shift_eval. exact Hxy.
      * apply (proj2 (IHφ1 (fo_push y rho) (FOVar 0))).
        exact Hψ.
    + intros Hψ.
      apply (proj2 (IHφ2 (fo_push y rho) (FOVar 0))).
      apply H.
      * rewrite term_shift_eval in Hxy. exact Hxy.
      * apply (proj1 (IHφ1 (fo_push y rho) (FOVar 0))).
        exact Hψ.
  - cbn [standard_translation fo_eval forces].
    split; intros H y Hxy z Hyz.
    + apply (proj1 (IHφ (fo_push z (fo_push y rho)) (FOVar 0))).
      apply H; auto. rewrite term_shift_eval. exact Hxy.
    + apply (proj2 (IHφ (fo_push z (fo_push y rho)) (FOVar 0))).
      apply (H y).
      * rewrite term_shift_eval in Hxy. exact Hxy.
      * exact Hyz.
  - cbn [standard_translation fo_eval forces].
    split; intros H y Hxy.
    + assert (Hxy' : @ireachable F
          (term_eval (fo_push y rho) (term_shift t)) y).
      { rewrite term_shift_eval. exact Hxy. }
      destruct (H y Hxy') as [z [Hyz Hz]].
      exists z. split; auto.
      apply (proj1 (IHφ (fo_push z (fo_push y rho)) (FOVar 0))).
      exact Hz.
    + rewrite term_shift_eval in Hxy.
      destruct (H y Hxy) as [z [Hyz Hz]].
      exists z. split; auto.
      apply (proj2 (IHφ (fo_push z (fo_push y rho)) (FOVar 0))).
      exact Hz.
Qed.

Theorem standard_translation_scoped (φ : form) (k : nat) (t : fo_term) :
  term_scoped k t -> fo_scoped k (standard_translation φ t).
Proof.
  revert k t. induction φ; intros k t Ht;
    cbn [standard_translation fo_scoped].
  - exact Ht.
  - split; [exact Ht | exact I].
  - split; [apply IHφ1 | apply IHφ2]; exact Ht.
  - split; [apply IHφ1 | apply IHφ2]; exact Ht.
  - split.
    + split; [apply term_shift_scoped; exact Ht | cbn; lia].
    + split; [apply IHφ1 | apply IHφ2]; cbn; lia.
  - split.
    + split; [apply term_shift_scoped; exact Ht | cbn; lia].
    + split; [split; cbn; lia | apply IHφ; cbn; lia].
  - split.
    + split; [apply term_shift_scoped; exact Ht | cbn; lia].
    + split; [split; cbn; lia | apply IHφ; cbn; lia].
Qed.

(** * Why a closed, pure sentence is a frame condition

    Evaluation depends only on the world variables in scope. For a closed
    sentence the assignment therefore plays no role. If the sentence is
    also pure, its truth is independent of the predicate interpretation as
    well. This justifies the defaults used by [frame_satisfies]. *)

Lemma term_eval_scoped {F : frame} (k : nat) (t : fo_term)
    (rho sigma : nat -> @nodes F) :
  term_scoped k t ->
  (forall n, n < k -> rho n = sigma n) ->
  term_eval rho t = term_eval sigma t.
Proof.
  destruct t; cbn [term_scoped term_eval]; auto.
Qed.

Lemma fo_push_agree {F : frame} (k : nat) (w : @nodes F)
    (rho sigma : nat -> @nodes F) :
  (forall n, n < k -> rho n = sigma n) ->
  forall n, n < S k -> fo_push w rho n = fo_push w sigma n.
Proof.
  intros H [|n] Hn; cbn [fo_push]; auto.
  apply H. lia.
Qed.

Theorem fo_eval_scoped {F : frame} (k : nat) (α : fo_formula)
    (P : nat -> @nodes F -> Prop) (rho sigma : nat -> @nodes F) :
  fo_scoped k α ->
  (forall n, n < k -> rho n = sigma n) ->
  (fo_eval F P rho α <-> fo_eval F P sigma α).
Proof.
  revert k rho sigma. induction α; intros k rho sigma Hscope Hagree;
    cbn [fo_scoped] in Hscope; cbn [fo_eval].
  - reflexivity.
  - reflexivity.
  - destruct Hscope as [Hs Ht].
    rewrite (term_eval_scoped k s rho sigma Hs Hagree),
      (term_eval_scoped k t rho sigma Ht Hagree). reflexivity.
  - destruct Hscope as [Hs Ht].
    rewrite (term_eval_scoped k s rho sigma Hs Hagree),
      (term_eval_scoped k t rho sigma Ht Hagree). reflexivity.
  - destruct Hscope as [Hs Ht].
    rewrite (term_eval_scoped k s rho sigma Hs Hagree),
      (term_eval_scoped k t rho sigma Ht Hagree). reflexivity.
  - rewrite (term_eval_scoped k t rho sigma Hscope Hagree). reflexivity.
  - destruct Hscope as [H1 H2].
    rewrite (IHα1 k rho sigma H1 Hagree), (IHα2 k rho sigma H2 Hagree).
    reflexivity.
  - destruct Hscope as [H1 H2].
    rewrite (IHα1 k rho sigma H1 Hagree), (IHα2 k rho sigma H2 Hagree).
    reflexivity.
  - destruct Hscope as [H1 H2].
    rewrite (IHα1 k rho sigma H1 Hagree), (IHα2 k rho sigma H2 Hagree).
    reflexivity.
  - split; intros H w.
    + apply (proj1 (IHα (S k) (fo_push w rho) (fo_push w sigma)
        Hscope (fo_push_agree k w rho sigma Hagree))). apply H.
    + apply (proj2 (IHα (S k) (fo_push w rho) (fo_push w sigma)
        Hscope (fo_push_agree k w rho sigma Hagree))). apply H.
  - split; intros [w Hw]; exists w.
    + apply (proj1 (IHα (S k) (fo_push w rho) (fo_push w sigma)
        Hscope (fo_push_agree k w rho sigma Hagree))). exact Hw.
    + apply (proj2 (IHα (S k) (fo_push w rho) (fo_push w sigma)
        Hscope (fo_push_agree k w rho sigma Hagree))). exact Hw.
Qed.

Theorem fo_pure_eval {F : frame} (α : fo_formula)
    (P Q : nat -> @nodes F -> Prop) (rho : nat -> @nodes F) :
  fo_pure α -> (fo_eval F P rho α <-> fo_eval F Q rho α).
Proof.
  revert rho. induction α; intros rho Hpure; cbn [fo_pure] in Hpure;
    cbn [fo_eval]; try reflexivity.
  - contradiction.
  - destruct Hpure as [H1 H2].
    rewrite (IHα1 rho H1), (IHα2 rho H2). reflexivity.
  - destruct Hpure as [H1 H2].
    rewrite (IHα1 rho H1), (IHα2 rho H2). reflexivity.
  - destruct Hpure as [H1 H2].
    rewrite (IHα1 rho H1), (IHα2 rho H2). reflexivity.
  - split; intros H w.
    + apply (proj1 (IHα (fo_push w rho) Hpure)). apply H.
    + apply (proj2 (IHα (fo_push w rho) Hpure)). apply H.
  - split; intros [w Hw]; exists w.
    + apply (proj1 (IHα (fo_push w rho) Hpure)). exact Hw.
    + apply (proj2 (IHα (fo_push w rho) Hpure)). exact Hw.
Qed.
