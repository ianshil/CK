From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import sahlqvist_semantics.

(** * Extending a box path at its endpoint

    [box_path] is defined by its first modal step. To prove that sets of
    endpoints are closed, we express the endpoints at the next depth as
    the upward closure of the modal image of the previous set. A path
    starting at the exploding world can return there at every depth. *)
    
Lemma box_path_last_step (F : frame) (n : nat) (w z : @nodes F) :
  box_path F (S n) w z <->
  exists x y, box_path F n w x /\
    @mreachable F x y /\ @ireachable F y z.
Proof.
  revert w z. induction n as [|n IH]; intros w z.
  - reflexivity.
  - split.
    + intros [u [v [Hwu [Huv Hvz]]]].
      apply IH in Hvz. destruct Hvz as [x [y [Hvx [Hxy Hyz]]]].
      exists x, y. split.
      * exists u, v. repeat split; assumption.
      * split; assumption.
    + intros [x [y [Hwx [Hxy Hyz]]]].
      destruct Hwx as [u [v [Hwu [Huv Hvx]]]].
      exists u, v. split; [exact Hwu |]. split; [exact Huv |].
      apply IH. exists x, y. repeat split; assumption.
Qed.

Lemma box_path_at_explosion (F : frame) (n : nat) :
  box_path F n (@expl F) (@expl F).
Proof.
  induction n as [|n IH].
  - apply ireach_refl.
  - exists (@expl F), (@expl F). split; [apply ireach_refl |].
    split; [apply mreach_expl; reflexivity | exact IH].
Qed.
