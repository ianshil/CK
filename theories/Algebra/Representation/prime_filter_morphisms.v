(** * Prime filters under algebra homomorphisms

    A homomorphism from [A] to [B] pulls prime filters on [B] back to
    prime filters on [A]. For a surjective homomorphism, this identifies
    the prime filters of [B] with the prime filters of [A] containing
    every element mapped to top. Both sides include the improper filter. *)

From Algebra.CK_algebras Require Import ck_algebra prime_filters.
From Algebra.Birkhoff Require Import equational_classes.

(** ** Pullback and inclusion

    Membership in the inverse image can be tested on each individual
    element. If [h] is surjective, every element of [B] occurs in one of
    these tests, so pullback reflects both equality and inclusion. *)

Lemma alg_hom_monotone {A B : ck_algebra} (h : alg_hom A B)
    (a b : alg_carrier A) :
  alg_le a b -> alg_le (hom_map h a) (hom_map h b).
Proof.
  intro Hab. rewrite <- (alg_meet_absorb a b Hab) at 1.
  rewrite hom_meet. apply alg_meet_le_r.
Qed.

Definition prime_filter_pullback {A B : ck_algebra} (h : alg_hom A B)
    (p : prime_filter B) : prime_filter A.
Proof.
  refine {| pf_holds := fun a => pf_holds p (hom_map h a) |}.
  - rewrite hom_top. apply pf_top.
  - intros a b Hab Ha. eapply pf_up; [apply alg_hom_monotone; exact Hab |exact Ha].
  - intros a b Ha Hb. rewrite hom_meet. apply pf_meet; assumption.
  - intros a b Hab. rewrite hom_join in Hab. apply pf_prime, Hab.
Defined.

Lemma prime_filter_pullback_holds {A B : ck_algebra} (h : alg_hom A B)
    (p : prime_filter B) (a : alg_carrier A) :
  pf_holds (prime_filter_pullback h p) a <-> pf_holds p (hom_map h a).
Proof. reflexivity. Qed.

Lemma prime_filter_pullback_improper {A B : ck_algebra} (h : alg_hom A B) :
  prime_filter_pullback h (improper_pf B) = improper_pf A.
Proof. apply pf_extensionality. intro a. reflexivity. Qed.

Lemma prime_filter_pullback_surjective_injective {A B : ck_algebra}
    (h : alg_hom A B) (Hsur : alg_hom_surjective h) (p q : prime_filter B) :
  prime_filter_pullback h p = prime_filter_pullback h q -> p = q.
Proof.
  intro Heq. apply pf_extensionality. intro b.
  destruct (Hsur b) as [a <-].
  change (pf_holds (prime_filter_pullback h p) a <->
    pf_holds (prime_filter_pullback h q) a).
  rewrite Heq. reflexivity.
Qed.

Lemma prime_filter_pullback_surjective_order {A B : ck_algebra}
    (h : alg_hom A B) (Hsur : alg_hom_surjective h) (p q : prime_filter B) :
  (forall a, pf_holds (prime_filter_pullback h p) a ->
    pf_holds (prime_filter_pullback h q) a) <->
  (forall b, pf_holds p b -> pf_holds q b).
Proof.
  split.
  - intros H b. destruct (Hsur b) as [a <-]. exact (H a).
  - intros H a. exact (H (hom_map h a)).
Qed.

(** ** The top kernel

    Every pullback contains the elements that [h] sends to top. These
    elements are closed under box, a fact used later to transport the
    kernel condition from a segment's head to its tail. *)

Definition hom_top_kernel {A B : ck_algebra} (h : alg_hom A B)
    (a : alg_carrier A) : Prop := hom_map h a = alg_top.

Definition pf_contains_kernel {A B : ck_algebra} (h : alg_hom A B)
    (p : prime_filter A) : Prop :=
  forall a, hom_top_kernel h a -> pf_holds p a.

Lemma prime_filter_pullback_kernel {A B : ck_algebra} (h : alg_hom A B)
    (p : prime_filter B) : pf_contains_kernel h (prime_filter_pullback h p).
Proof.
  intros a Ha. change (pf_holds p (hom_map h a)).
  rewrite Ha. apply pf_top.
Qed.

Lemma hom_top_kernel_box {A B : ck_algebra} (h : alg_hom A B)
    (a : alg_carrier A) :
  hom_top_kernel h a -> hom_top_kernel h (alg_box a).
Proof.
  unfold hom_top_kernel. intro Ha. rewrite hom_box, Ha, alg_box_top.
  reflexivity.
Qed.

(** Containing the top kernel makes membership depend only on the image.
    Implication supplies this fact without selecting representatives. *)

Lemma pf_kernel_image_order {A B : ck_algebra} (h : alg_hom A B)
    (p : prime_filter A) (Hkernel : pf_contains_kernel h p)
    (a b : alg_carrier A) :
  alg_le (hom_map h a) (hom_map h b) -> pf_holds p a -> pf_holds p b.
Proof.
  intros Hab Ha. apply (pf_imp_elim p a b); [|exact Ha].
  apply Hkernel. unfold hom_top_kernel. rewrite hom_imp.
  apply alg_imp_top_iff, Hab.
Qed.

Lemma pf_kernel_image_equal {A B : ck_algebra} (h : alg_hom A B)
    (p : prime_filter A) (Hkernel : pf_contains_kernel h p)
    (a b : alg_carrier A) :
  hom_map h a = hom_map h b -> (pf_holds p a <-> pf_holds p b).
Proof.
  intro Heq. split; apply (pf_kernel_image_order h p Hkernel);
    rewrite Heq; apply alg_le_refl.
Qed.

(** ** Lifting a filter through a quotient

    For a filter [p] containing the top kernel, take its direct image.
    Membership is independent of the choice of preimage, and surjectivity
    lets us verify primeness on every join in [B]. The two inverse laws
    below give [surjective_prime_filter_correspondence]. *)

Definition surjective_pf_lift {A B : ck_algebra} (h : alg_hom A B)
    (Hsur : alg_hom_surjective h) (p : prime_filter A)
    (Hkernel : pf_contains_kernel h p) : prime_filter B.
Proof.
  refine {| pf_holds := fun b => exists a, pf_holds p a /\ hom_map h a = b |}.
  - exists alg_top. split; [apply pf_top |apply hom_top].
  - intros b c Hbc [a [Ha Hab]]. destruct (Hsur c) as [d Hd].
    exists d. split; [|exact Hd].
    apply (pf_kernel_image_order h p Hkernel a d); [rewrite Hab, Hd; exact Hbc |exact Ha].
  - intros b c [a [Ha Hab]] [d [Hd Hdc]].
    exists (alg_meet a d). split; [apply pf_meet; assumption |].
    rewrite hom_meet, Hab, Hdc. reflexivity.
  - intros b c [a [Ha Habc]].
    destruct (Hsur b) as [d Hd], (Hsur c) as [e He].
    assert (Hde : pf_holds p (alg_join d e)).
    { apply (pf_kernel_image_order h p Hkernel a (alg_join d e)); [|exact Ha].
      rewrite hom_join, Hd, He, Habc. apply alg_le_refl. }
    destruct (pf_prime p d e Hde) as [Hpd |Hpe].
    + left. exists d. split; assumption.
    + right. exists e. split; assumption.
Defined.

Lemma surjective_pf_lift_holds {A B : ck_algebra} (h : alg_hom A B)
    (Hsur : alg_hom_surjective h) (p : prime_filter A)
    (Hkernel : pf_contains_kernel h p) (b : alg_carrier B) :
  pf_holds (surjective_pf_lift h Hsur p Hkernel) b <->
  exists a, pf_holds p a /\ hom_map h a = b.
Proof. reflexivity. Qed.

Lemma surjective_pf_lift_image_holds {A B : ck_algebra} (h : alg_hom A B)
    (Hsur : alg_hom_surjective h) (p : prime_filter A)
    (Hkernel : pf_contains_kernel h p) (a : alg_carrier A) :
  pf_holds (surjective_pf_lift h Hsur p Hkernel) (hom_map h a) <-> pf_holds p a.
Proof.
  change ((exists b, pf_holds p b /\ hom_map h b = hom_map h a) <-> pf_holds p a).
  split.
  - intros [b [Hb Hba]]. apply (proj1 (pf_kernel_image_equal h p Hkernel b a Hba)), Hb.
  - intro Ha. exists a. split; [exact Ha |reflexivity].
Qed.

Lemma surjective_pf_lift_pullback {A B : ck_algebra} (h : alg_hom A B)
    (Hsur : alg_hom_surjective h) (p : prime_filter A)
    (Hkernel : pf_contains_kernel h p) :
  prime_filter_pullback h (surjective_pf_lift h Hsur p Hkernel) = p.
Proof.
  apply pf_extensionality. intro a.
  apply surjective_pf_lift_image_holds.
Qed.

Lemma surjective_pf_lift_of_pullback {A B : ck_algebra} (h : alg_hom A B)
    (Hsur : alg_hom_surjective h) (p : prime_filter B) :
  surjective_pf_lift h Hsur (prime_filter_pullback h p)
    (prime_filter_pullback_kernel h p) = p.
Proof.
  apply (prime_filter_pullback_surjective_injective h Hsur).
  apply surjective_pf_lift_pullback.
Qed.

Theorem surjective_prime_filter_correspondence {A B : ck_algebra}
    (h : alg_hom A B) (Hsur : alg_hom_surjective h) (p : prime_filter A) :
  pf_contains_kernel h p <-> exists q, prime_filter_pullback h q = p.
Proof.
  split.
  - intro Hkernel. exists (surjective_pf_lift h Hsur p Hkernel).
    apply surjective_pf_lift_pullback.
  - intros [q <-]. apply prime_filter_pullback_kernel.
Qed.

Print Assumptions pf_kernel_image_order.
Print Assumptions surjective_pf_lift.
Print Assumptions surjective_prime_filter_correspondence.
