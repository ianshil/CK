From Stdlib Require Import List Arith.PeanoNat Lia.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import
  sahlqvist_syntax sahlqvist_semantics minimum_valuation first_order.

Import ListNotations.

(** * First-order formulas for a branch's minimum valuation

    Each boxed atom gives a path condition on a root [s] and an endpoint
    [t]. Whenever the condition holds, the atom requires its proposition
    letter to hold at [t].
    Each box introduces two witnesses, an intuitionistic successor and
    its modal successor. The final intuitionistic step remains even at
    depth zero. *)

Fixpoint path_formula (n : nat) (s t : fo_term) : fo_formula :=
  match n with
  | 0 => FOLe s t
  | S k =>
      FOEx (FOEx
        (FOAnd (FOLe (term_shift (term_shift s)) (FOVar 1))
          (FOAnd (FORel (FOVar 1) (FOVar 0))
            (path_formula k (FOVar 0) (term_shift (term_shift t))))))
  end.

Fixpoint minimum_paths (b : branch) (s t : fo_term) (p : nat) : fo_formula :=
  match b with
  | [] => FOFalse
  | (n, q) :: rest =>
      if Nat.eqb q p
      then FOOr (path_formula n s t) (minimum_paths rest s t p)
      else minimum_paths rest s t p
  end.

(** Explosion is included even when a variable has no occurrence in b,
    or when the root has no path to the exploding world. *)

Definition minimum_atom (b : branch) (s t : fo_term) (p : nat) : fo_formula :=
  FOOr (FOEq t FOExpl) (minimum_paths b s t p).

(** * Agreement with the minimum valuation

    The path formula expresses [box_path]. Taking the disjunction of the
    paths for one letter and including the exploding world therefore
    recovers exactly the worlds assigned to that letter by [minimum_holds]. *)

Lemma path_formula_correct (F : frame) P rho (n : nat) (s t : fo_term) :
  fo_eval F P rho (path_formula n s t) <->
  box_path F n (term_eval rho s) (term_eval rho t).
Proof.
  revert rho s t.
  induction n as [|n IH]; intros rho s t.
  - reflexivity.
  - cbn [path_formula fo_eval box_path]. split.
    + intros [u [v [Hle [Hrel Hpath]]]].
      rewrite !term_shift_eval in Hle.
      apply (proj1 (IH (fo_push v (fo_push u rho))
        (FOVar 0) (term_shift (term_shift t)))) in Hpath.
      rewrite !term_shift_eval in Hpath.
      exists u, v. repeat split; assumption.
    + intros [u [v [Hle [Hrel Hpath]]]].
      exists u, v. split.
      * rewrite !term_shift_eval. exact Hle.
      * split; [exact Hrel |].
        apply (proj2 (IH (fo_push v (fo_push u rho))
          (FOVar 0) (term_shift (term_shift t)))).
        rewrite !term_shift_eval. exact Hpath.
Qed.

Lemma minimum_paths_correct (F : frame) P rho (b : branch)
    (s t : fo_term) (p : nat) :
  fo_eval F P rho (minimum_paths b s t p) <->
  exists n, List.In (n, p) b /\
    box_path F n (term_eval rho s) (term_eval rho t).
Proof.
  induction b as [|[n q] b IH].
  - cbn [minimum_paths fo_eval]. split.
    + contradiction.
    + intros [k [H _]]. inversion H.
  - cbn [minimum_paths]. destruct (Nat.eqb q p) eqn:Hqp.
    + apply Nat.eqb_eq in Hqp. subst q.
      cbn [fo_eval]. rewrite path_formula_correct, IH. split.
      * intros [Hpath | [k [Hin Hpath]]].
        -- exists n. split; [left; reflexivity | exact Hpath].
        -- exists k. split; [right; exact Hin | exact Hpath].
      * intros [k [[Heq | Hin] Hpath]].
        -- inversion Heq; subst. left. exact Hpath.
        -- right. exists k. auto.
    + apply Nat.eqb_neq in Hqp. rewrite IH. split.
      * intros [k [Hin Hpath]]. exists k.
        split; [right; exact Hin | exact Hpath].
      * intros [k [[Heq | Hin] Hpath]].
        -- inversion Heq. contradiction.
        -- exists k. auto.
Qed.

Lemma minimum_atom_correct (F : frame) P rho (b : branch)
    (s t : fo_term) (p : nat) :
  fo_eval F P rho (minimum_atom b s t p) <->
  minimum_holds F (term_eval rho s) b (term_eval rho t) p.
Proof.
  unfold minimum_atom, minimum_holds.
  cbn [fo_eval term_eval]. rewrite minimum_paths_correct. reflexivity.
Qed.

(** * Purity and scope of the path formulas

    The branch supplies all the information about proposition letters,
    so the generated formulas use only frame vocabulary. Their free
    world variables come from the two endpoint terms. *)

Lemma path_formula_pure (n : nat) (s t : fo_term) :
  fo_pure (path_formula n s t).
Proof.
  revert s t. induction n as [|n IH]; intros s t.
  - cbn [path_formula fo_pure]. auto.
  - cbn [path_formula fo_pure]. repeat split; auto.
Qed.

Lemma minimum_paths_pure (b : branch) (s t : fo_term) (p : nat) :
  fo_pure (minimum_paths b s t p).
Proof.
  induction b as [|[n q] b IH].
  - cbn [minimum_paths fo_pure]. auto.
  - cbn [minimum_paths]. destruct (Nat.eqb q p).
    + cbn [fo_pure]. split; [apply path_formula_pure | exact IH].
    + exact IH.
Qed.

Lemma minimum_atom_pure (b : branch) (s t : fo_term) (p : nat) :
  fo_pure (minimum_atom b s t p).
Proof.
  unfold minimum_atom. cbn [fo_pure].
  split; [auto | apply minimum_paths_pure].
Qed.

Lemma path_formula_scoped (k n : nat) (s t : fo_term) :
  term_scoped k s -> term_scoped k t -> fo_scoped k (path_formula n s t).
Proof.
  revert k s t. induction n as [|n IH]; intros k s t Hs Ht.
  - cbn [path_formula fo_scoped]. auto.
  - cbn [path_formula fo_scoped]. repeat split.
    + apply term_shift_scoped. apply term_shift_scoped. exact Hs.
    + cbn [term_scoped]. lia.
    + cbn [term_scoped]. lia.
    + cbn [term_scoped]. lia.
    + apply IH.
      * cbn [term_scoped]. lia.
      * apply term_shift_scoped. apply term_shift_scoped. exact Ht.
Qed.

Lemma minimum_paths_scoped (k : nat) (b : branch) (s t : fo_term) (p : nat) :
  term_scoped k s -> term_scoped k t ->
  fo_scoped k (minimum_paths b s t p).
Proof.
  intros Hs Ht. induction b as [|[n q] b IH].
  - cbn [minimum_paths fo_scoped]. auto.
  - cbn [minimum_paths]. destruct (Nat.eqb q p).
    + cbn [fo_scoped]. split; [apply path_formula_scoped; assumption | exact IH].
    + exact IH.
Qed.

Lemma minimum_atom_scoped (k : nat) (b : branch) (s t : fo_term) (p : nat) :
  term_scoped k s -> term_scoped k t ->
  fo_scoped k (minimum_atom b s t p).
Proof.
  intros Hs Ht. unfold minimum_atom. cbn [fo_scoped term_scoped].
  split; [split; auto | apply minimum_paths_scoped; assumption].
Qed.
