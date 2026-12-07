From Stdlib Require Import List Arith.PeanoNat.
From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Sahlqvist_prelims Require Import semi_descriptive.
From Sahlqvist_prelims Require Import
  sahlqvist_syntax sahlqvist_semantics minimum_valuation boxed_path_images.

Import ListNotations.

(** * Closed sets of box-path endpoints

    At depth zero the endpoints form the principal upset of the starting
    world, which includes every world in its preorder cluster. Each new
    modal step takes a modal image followed by upward closure. The
    semi-descriptive conditions preserve closedness through these steps. *)

Theorem box_path_closed_dagger {F : frame} (G : general_frame F)
    (Hsemi : semi_descriptive_dagger G) (n : nat) (w : @nodes F) :
  closed_admissible G (fun z => box_path F n w z).
Proof.
  induction n as [|n IH].
  - apply closed_admissible_principal_dagger. exact Hsemi.
  - eapply closed_admissible_ext.
    + intro z. symmetry. apply box_path_last_step.
    + apply closed_admissible_up_modal_image_dagger; assumption.
Qed.

(** * Closedness of the minimum valuation

    The value of a letter is the union of the exploding singleton and
    finitely many sets of endpoints, one per occurrence in the branch.
    For an absent letter, including every letter in the empty branch,
    only the exploding singleton remains. *)

Theorem minimum_valuation_closed_dagger {F : frame} (G : general_frame F)
    (Hsemi : semi_descriptive_dagger G) (w : @nodes F) (b : branch) :
  forall p, closed_admissible G
    (fun z => vholds (minimum_valuation F w b) z p).
Proof.
  induction b as [|[n q] b IH]; intro p.
  - eapply closed_admissible_ext.
    + intro z. symmetry. apply minimum_valuation_empty.
    + apply closed_admissible_bot.
  - destruct (Nat.eq_dec q p) as [Heq | Hneq].
    + subst q.
      eapply closed_admissible_ext with
        (C := fun z => box_path F n w z \/
          vholds (minimum_valuation F w b) z p).
      * intro z. change ((box_path F n w z \/ minimum_holds F w b z p) <->
          minimum_holds F w ((n, p) :: b) z p).
        unfold minimum_holds. cbn [List.In]. split.
        -- intros [Hpath | [He | [k [Hin Hpath]]]].
           ++ right. exists n. split; [left; reflexivity | exact Hpath].
           ++ left. exact He.
           ++ right. exists k. split; [right; exact Hin | exact Hpath].
        -- intros [He | [k [[Hpair | Hin] Hpath]]].
           ++ right. left. exact He.
           ++ inversion Hpair; subst k. left. exact Hpath.
           ++ right. right. exists k. split; assumption.
      * apply closed_admissible_join; [apply box_path_closed_dagger; exact Hsemi | apply IH].
    + eapply closed_admissible_ext with
        (C := fun z => vholds (minimum_valuation F w b) z p).
      * intro z. change (minimum_holds F w b z p <->
          minimum_holds F w ((n, q) :: b) z p).
        unfold minimum_holds. cbn [List.In]. split.
        -- intros [He | [k [Hin Hpath]]].
           ++ left. exact He.
           ++ right. exists k. split; [right; exact Hin | exact Hpath].
        -- intros [He | [k [[Hpair | Hin] Hpath]]].
           ++ left. exact He.
           ++ inversion Hpair. contradiction.
           ++ right. exists k. split; assumption.
      * apply IH.
Qed.

(** The same two results follow for semi-descriptive frames satisfying
    D4′ because that condition implies D4†. *)
    
Theorem box_path_closed {F : frame} (G : general_frame F)
    (Hsemi : semi_descriptive G) (n : nat) (w : @nodes F) :
  closed_admissible G (fun z => box_path F n w z).
Proof. exact (box_path_closed_dagger G (semi_descriptive_to_dagger G Hsemi) n w). Qed.

Theorem minimum_valuation_closed {F : frame} (G : general_frame F)
    (Hsemi : semi_descriptive G) (w : @nodes F) (b : branch) :
  forall p, closed_admissible G
    (fun z => vholds (minimum_valuation F w b) z p).
Proof. exact (minimum_valuation_closed_dagger G (semi_descriptive_to_dagger G Hsemi) w b). Qed.
