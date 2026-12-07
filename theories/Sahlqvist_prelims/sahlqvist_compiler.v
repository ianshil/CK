From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import
  sahlqvist_syntax sahlqvist_recognition
  first_order first_order_correspondence.

(** * Compiling a CK-Sahlqvist formula

    The compiler takes an ordinary CK formula. Once the recogniser has
    recovered its antecedent and positive consequent, [correspondent]
    computes their first-order frame condition. A result of [None] means
    the input falls outside this syntactic fragment. *)
    
Definition compile_correspondent (φ : form) : option fo_formula :=
  match recognise_sahlqvist φ with
  | Some (a, ψ) => Some (correspondent a ψ)
  | None => None
  end.

Lemma compile_correspondent_parsed (a : antecedent) (ψ : form) :
  positive ψ ->
  compile_correspondent (antecedent_form a → ψ) =
    Some (correspondent a ψ).
Proof.
  intro Hpositive. unfold compile_correspondent.
  rewrite (recognise_sahlqvist_complete a ψ Hpositive). reflexivity.
Qed.

(** * Soundness and domain of the compiler

    Every successful result is a closed, pure first-order sentence
    expressing validity of the input. Completeness of the recogniser
    ensures that the compiler succeeds on every CK-Sahlqvist formula. *)

Theorem compile_correspondent_sound (φ : form) (α : fo_formula) :
  compile_correspondent φ = Some α ->
  fo_pure α /\ fo_scoped 0 α /\
  forall (F : frame) P rho,
    fo_eval F P rho α <-> fvalid F φ.
Proof.
  unfold compile_correspondent.
  destruct (recognise_sahlqvist φ) as [[a ψ] |] eqn:Hrecognise;
    intro Hcompile; inversion Hcompile; subst α.
  destruct (recognise_sahlqvist_sound φ a ψ Hrecognise) as [Hφ Hpositive].
  subst φ. split; [apply correspondent_pure |].
  split; [apply correspondent_closed |].
  intros F P rho. apply correspondent_correct. exact Hpositive.
Qed.

Theorem compile_correspondent_complete (φ : form) :
  sahlqvist φ -> exists α, compile_correspondent φ = Some α.
Proof.
  intro H.
  destruct (proj1 (recognise_sahlqvist_correct φ) H) as [a [ψ Hrecognise]].
  exists (correspondent a ψ). unfold compile_correspondent.
  rewrite Hrecognise. reflexivity.
Qed.

Theorem compile_correspondent_domain (φ : form) :
  sahlqvist φ <-> exists α, compile_correspondent φ = Some α.
Proof.
  split; [apply compile_correspondent_complete |].
  intros [α Hcompile]. unfold compile_correspondent in Hcompile.
  destruct (recognise_sahlqvist φ) as [[a ψ] |] eqn:Hrecognise;
    [| discriminate].
  apply (proj2 (recognise_sahlqvist_correct φ)).
  exists a, ψ. exact Hrecognise.
Qed.

(** * First-order correspondence on frames

    A frame validates the modal input precisely when it satisfies the
    computed sentence. This gives a computable witness for the
    Sahlqvist correspondence theorem. *)

Corollary compile_correspondent_frame_correct (φ : form) (α : fo_formula) :
  compile_correspondent φ = Some α ->
  forall F : frame, frame_satisfies F α <-> fvalid F φ.
Proof.
  intros H F. unfold frame_satisfies.
  exact (proj2 (proj2 (compile_correspondent_sound φ α H)) F _ _).
Qed.

Theorem sahlqvist_first_order_correspondence (φ : form) :
  sahlqvist φ -> exists α,
    compile_correspondent φ = Some α /\
    fo_pure α /\ fo_scoped 0 α /\
    forall F : frame, fvalid F φ <-> frame_satisfies F α.
Proof.
  intro H. destruct (compile_correspondent_complete φ H) as [α Hcompile].
  exists α. split; [exact Hcompile |].
  destruct (compile_correspondent_sound φ α Hcompile) as [Hpure [Hclosed Hcorrect]].
  split; [exact Hpure |]. split; [exact Hclosed |].
  intro F. symmetry. apply compile_correspondent_frame_correct. exact Hcompile.
Qed.
