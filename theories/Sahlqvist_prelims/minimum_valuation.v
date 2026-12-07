From Stdlib Require Import List.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import sahlqvist_syntax sahlqvist_semantics.

Import ListNotations.

(** * The minimum valuation of a branch

    Fix a world [w] and a conjunction of boxed atoms. Each occurrence
    [(n,p)] requires [p] to hold at every endpoint of a box path of depth
    [n] from [w]. We also include the exploding world for every letter,
    since it may lie outside all these paths in an arbitrary CK frame. *)

Definition minimum_holds (F : frame) (w : @nodes F) (b : branch)
    (z : @nodes F) (p : nat) : Prop :=
  z = @expl F \/
  exists n, List.In (n, p) b /\ box_path F n w z.

Definition minimum_valuation (F : frame) (w : @nodes F) (b : branch)
    : valuation F.
Proof.
  refine {| vholds := minimum_holds F w b |}.
  - intros x y Hxy p [Hx | [n [Hin Hpath]]].
    + subst x. left. exact (@ireach_expl F y Hxy).
    + right. exists n. split; [exact Hin |].
      eapply box_path_up; eassumption.
  - intro p. left. reflexivity.
Defined.

Lemma minimum_valuation_absent (F : frame) (w z : @nodes F)
    (b : branch) (p : nat) :
  (forall n, ~ List.In (n, p) b) ->
  (vholds (minimum_valuation F w b) z p <-> z = @expl F).
Proof.
  intro Habsent. change (minimum_holds F w b z p <-> z = @expl F).
  unfold minimum_holds. split.
  - intros [He | [n [Hin _]]]; [exact He |].
    exfalso. exact (Habsent n Hin).
  - intro He. left. exact He.
Qed.

Lemma minimum_valuation_empty (F : frame) (w z : @nodes F) p :
  vholds (minimum_valuation F w []) z p <-> z = @expl F.
Proof.
  apply minimum_valuation_absent. intros n H. inversion H.
Qed.

(** * Valuations satisfying a branch

    The valuation just constructed satisfies every boxed atom in the
    branch. Any other valuation satisfies the branch at [w] exactly
    when it contains this minimum valuation pointwise. *)

Lemma minimum_valuation_satisfies (F : frame) (w : @nodes F) (b : branch) :
  forces (vmodel (minimum_valuation F w b)) w (branch_form b).
Proof.
  apply forces_branch_form. intros [n p] Hin.
  unfold boxed_atom_form; cbn [fst snd].
  apply iter_box_forces. intros z Hpath.
  change (minimum_holds F w b z p).
  right. exists n. split; assumption.
Qed.

Lemma minimum_valuation_least (F : frame) (w : @nodes F)
    (b : branch) (V : valuation F) :
  forces (vmodel V) w (branch_form b) ->
  valuation_le (minimum_valuation F w b) V.
Proof.
  intros Hbranch z p Hz.
  change (minimum_holds F w b z p) in Hz.
  destruct Hz as [He | [n [Hin Hpath]]].
  - subst z. apply vexpl.
  - pose proof (proj1 (forces_branch_form (vmodel V) w b) Hbranch (n, p) Hin)
      as Hatom.
    unfold boxed_atom_form in Hatom; cbn [fst snd] in Hatom.
    exact (proj1 (iter_box_forces V n (# p) w) Hatom z Hpath).
Qed.

Theorem minimum_valuation_characterisation (F : frame) (w : @nodes F)
    (b : branch) (V : valuation F) :
  forces (vmodel V) w (branch_form b) <->
  valuation_le (minimum_valuation F w b) V.
Proof.
  split; [apply minimum_valuation_least |].
  intro Hle. apply forces_branch_form. intros [n p] Hin.
  unfold boxed_atom_form; cbn [fst snd].
  apply iter_box_forces. intros z Hpath.
  apply Hle. change (minimum_holds F w b z p).
  right. exists n. split; assumption.
Qed.

(** * Testing positive consequents

    Truth of a positive consequent persists when a valuation grows. For
    one branch it therefore suffices to test that consequent under the
    minimum valuation. For an arbitrary antecedent we perform the test
    for each branch of its disjunctive normal form. *)

Theorem branch_minimum_test (F : frame) (w : @nodes F)
    (b : branch) (ψ : form) :
  positive ψ ->
  ((forall V : valuation F,
      forces (vmodel V) w (branch_form b) -> forces (vmodel V) w ψ) <->
    forces (vmodel (minimum_valuation F w b)) w ψ).
Proof.
  intro Hpositive. split.
  - intro H. apply H. apply minimum_valuation_satisfies.
  - intros Hminimum V Hbranch.
    eapply positive_monotone.
    + exact Hpositive.
    + apply minimum_valuation_least. exact Hbranch.
    + exact Hminimum.
Qed.

Lemma minimum_branch_satisfies_antecedent (F : frame) (w : @nodes F)
    (a : antecedent) (b : branch) :
  List.In b (antecedent_dnf a) ->
  forces (vmodel (minimum_valuation F w b)) w (antecedent_form a).
Proof.
  intro Hin. apply antecedent_dnf_correct. apply forces_dnf_form.
  right. exists b. split; [exact Hin | apply minimum_valuation_satisfies].
Qed.

Theorem antecedent_minimum_test (F : frame) (w : @nodes F)
    (a : antecedent) (ψ : form) :
  positive ψ ->
  ((forall V : valuation F,
      forces (vmodel V) w (antecedent_form a) -> forces (vmodel V) w ψ) <->
    (forall b, List.In b (antecedent_dnf a) ->
      forces (vmodel (minimum_valuation F w b)) w ψ)).
Proof.
  intro Hpositive. split.
  - intros H b Hin. apply H. apply minimum_branch_satisfies_antecedent. exact Hin.
  - intros H V Hantecedent.
    pose proof (proj1 (antecedent_dnf_correct a (vmodel V) w) Hantecedent)
      as Hdnf.
    pose proof (proj1 (forces_dnf_form (vmodel V) w (antecedent_dnf a)) Hdnf)
      as Hcases.
    destruct Hcases as [He | [b [Hin Hbranch]]].
    + subst w. apply Expl.
    + eapply positive_monotone.
      * exact Hpositive.
      * apply minimum_valuation_least. exact Hbranch.
      * exact (H b Hin).
Qed.

(** * Frame validity by minimum valuations

    Quantifying the branch tests over all worlds characterises validity
    on an arbitrary CK frame. This is the semantic predicate-elimination
    step used later to compute a first-order correspondent. *)

Lemma frame_valid_implication (F : frame) (φ ψ : form) :
  frame_valid F (φ → ψ) <->
  (forall (V : valuation F) w,
    forces (vmodel V) w φ -> forces (vmodel V) w ψ).
Proof.
  split.
  - intros H V w Hφ. exact (H V w w (@ireach_refl F w) Hφ).
  - intros H V x y Hxy Hφ. exact (H V y Hφ).
Qed.

Theorem sahlqvist_minimum_valuation (F : frame) (a : antecedent) (ψ : form) :
  positive ψ ->
  (frame_valid F (antecedent_form a → ψ) <->
    forall w b, List.In b (antecedent_dnf a) ->
      forces (vmodel (minimum_valuation F w b)) w ψ).
Proof.
  intro Hpositive. rewrite frame_valid_implication. split.
  - intros H w.
    apply (proj1 (antecedent_minimum_test F w a ψ Hpositive)).
    intros V Hantecedent. exact (H V w Hantecedent).
  - intros H V w Hantecedent.
    apply (proj2 (antecedent_minimum_test F w a ψ Hpositive) (H w) V).
    exact Hantecedent.
Qed.

Corollary sahlqvist_fvalid_minimum (F : frame) (a : antecedent) (ψ : form) :
  positive ψ ->
  (fvalid F (antecedent_form a → ψ) <->
    forall w b, List.In b (antecedent_dnf a) ->
      forces (vmodel (minimum_valuation F w b)) w ψ).
Proof.
  intro Hpositive. rewrite <- frame_valid_iff_fvalid.
  apply sahlqvist_minimum_valuation. exact Hpositive.
Qed.

Corollary boxed_atom_fvalid_minimum (F : frame) (n p : nat) (ψ : form) :
  positive ψ ->
  (fvalid F (iter_box n (# p) → ψ) <->
    forall w, forces (vmodel (minimum_valuation F w [(n, p)])) w ψ).
Proof.
  intro Hpositive.
  change (fvalid F (antecedent_form (AntAtom n p) → ψ) <->
    forall w, forces (vmodel (minimum_valuation F w [(n, p)])) w ψ).
  rewrite (sahlqvist_fvalid_minimum F (AntAtom n p) ψ Hpositive).
  cbn [antecedent_dnf]. split.
  - intros H w. apply H. left. reflexivity.
  - intros H w b [Hb | Hb].
    + subst b. apply H.
    + contradiction.
Qed.
