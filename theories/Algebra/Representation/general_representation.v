(** * Recovering a descriptive frame from its algebra of admissible sets

    Each world determines a segment of the frame's own algebra. For a
    descriptive frame, [descriptive_object_representation] shows that
    this evaluation map is a bijection and recovers the exploding world,
    both accessibility relations, and the admissible sets. *)

From Stdlib Require Import List Classical_Prop.
From Kripke Require Import kripke_sem.
From Algebra.CK_algebras Require Import ck_algebra prime_filters.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Algebra.Representation Require Import algebra_segments.

Import ListNotations.

(** ** Evaluation at a world

    The admissible sets containing [x] form a prime filter. This is the
    head of the evaluation segment at [x]. Its tail consists of the
    evaluation filters of the modal successors of [x]. *)

Definition evaluation_filter {F : frame} (G : general_frame F) (x : @nodes F) :
    prime_filter (general_algebra G).
Proof.
  refine (@Build_prime_filter (general_algebra G) (fun a => aset_holds a x) _ _ _ _).
  - exact I.
  - intros a b Hab Ha. exact (Hab x Ha).
  - intros a b Ha Hb. split; assumption.
  - intros a b H. exact H.
Defined.

Lemma evaluation_cluster {F : frame} (G : general_frame F) (x y : @nodes F) :
  cluster x y -> evaluation_filter G x = evaluation_filter G y.
Proof.
  intros [Hxy Hyx]. apply pf_extensionality. intro a.
  change (aset_holds a x <-> aset_holds a y). split; intro Ha.
  - exact (adm_up G _ (aset_admissible a) x y Hxy Ha).
  - exact (adm_up G _ (aset_admissible a) y x Hyx Ha).
Qed.

Definition evaluation_segment {F : frame} (G : general_frame F) (x : @nodes F) :
    alg_segment (general_algebra G).
Proof.
  refine {| seg_head := evaluation_filter G x;
    seg_tail := fun p => exists y, @mreachable F x y /\ evaluation_filter G y = p |}.
  - intros a Ha p [y [Hxy Hp]]. subst p. exact (Ha x (@ireach_refl F x) y Hxy).
  - intros a Ha. destruct (Ha x (@ireach_refl F x)) as [y [Hxy Hy]].
    exists (evaluation_filter G y). split; [exists y; split; [exact Hxy | reflexivity] | exact Hy].
Defined.

(** ** Realising prime filters by compactness

    To realise a given prime filter, ask for a world belonging to every
    admissible set in the filter and to the complement of each omitted
    set. Finite subfamilies reduce to a meet and a join. D3 then gives
    a world satisfying all tests for a proper filter. The exploding
    world realises the improper filter. *)

Definition prime_tests {F : frame} (G : general_frame F)
    (p : prime_filter (general_algebra G)) (t : signed_set F) : Prop :=
  exists a : admissible_set G, fst t = aset_holds a /\
    (if snd t then pf_holds p a else ~ pf_holds p a).

(* Finite signed tests reduce to a positive meet and a negative join.
   The proper-filter premise is used only for the empty negative join. *)

Lemma prime_tests_finite_bounds {F : frame} (G : general_frame F)
    (p : prime_filter (general_algebra G)) :
  ~ pf_holds p alg_bot ->
  forall ts : list (signed_set F),
    (forall t, In t ts -> prime_tests G p t) ->
    exists a b : admissible_set G,
      pf_holds p a /\ ~ pf_holds p b /\
      forall x, aset_holds a x -> ~ aset_holds b x ->
        forall t, In t ts -> test_holds t x.
Proof.
  intros Hproper ts. induction ts as [|[U sign] ts IH]; intro Htests.
  - exists (aset_top G), (aset_bot G). split; [exact (pf_top p) |].
    split; [exact Hproper | intros x Ha Hb t Ht; inversion Ht].
  - destruct (IH (fun t Ht => Htests t (or_intror Ht)))
      as [a [b [Ha [Hb Hab]]]].
    destruct (Htests (U, sign) (or_introl eq_refl)) as [c [HU Hc]].
    cbn in HU, Hc. subst U. destruct sign.
    + exists (aset_meet c a), b. split; [exact (pf_meet p c a Hc Ha) |].
      split; [exact Hb |]. intros x [Hcx Hax] Hbx t [Ht | Ht].
      * subst t. exact Hcx.
      * apply Hab; assumption.
    + exists a, (aset_join b c). split; [exact Ha |]. split.
      * intro Hjoin. destruct (pf_prime p b c Hjoin); contradiction.
      * intros x Hax Hbc t [Ht | Ht].
        -- subst t. intro Hcx. apply Hbc. right. exact Hcx.
        -- apply Hab; [exact Hax | intro Hbx; apply Hbc; left; exact Hbx | exact Ht].
Qed.

Theorem compact_prime_realisation {F : frame} (G : general_frame F) :
  condition_D3 G -> forall p : prime_filter (general_algebra G),
    exists x, evaluation_filter G x = p.
Proof.
  intros HD3 p. destruct (classic (pf_holds p alg_bot)) as [Hbot | Hproper].
  - exists (@expl F). apply pf_extensionality. intro a. split.
    + intro H. eapply pf_up; [apply alg_bot_le | exact Hbot].
    + intro H. apply (adm_expl G _ (aset_admissible a)).
  - assert (Hfinite : finite_satisfiable (prime_tests G p)).
    { intros ts Hts.
      destruct (prime_tests_finite_bounds G p Hproper ts Hts)
        as [a [b [Ha [Hb Hab]]]].
      assert (Hex : exists x, aset_holds a x /\ ~ aset_holds b x).
      { apply NNPP. intro Hnone. apply Hb. eapply pf_up; [| exact Ha].
        intros x Hax. apply NNPP. intro Hnbx.
        apply Hnone. exists x. split; assumption. }
      destruct Hex as [x [Hax Hbx]]. exists x. apply Hab; assumption. }
    destruct (HD3 (prime_tests G p)) as [x Hx].
    + intros t [a [Ht Hp]]. rewrite Ht. apply aset_admissible.
    + exact Hfinite.
    + exists x. apply pf_extensionality. intro a. split.
      * intro Hax. apply NNPP. intro Hna.
        apply (Hx (aset_holds a, false)); [exists a; split; [reflexivity | exact Hna] | exact Hax].
      * intro Ha. apply (Hx (aset_holds a, true)).
        exists a. split; [reflexivity | exact Ha].
Qed.

(** ** Reading the frame relations from evaluation

    D1 recovers the intuitionistic order from inclusion of evaluation
    filters. Worlds with the same evaluation filter therefore share a
    cluster. By D2, if one is a modal successor, every world in that
    cluster is also a successor. *)

Lemma evaluation_order {F : frame} (G : general_frame F) :
  condition_D1 G -> forall x y,
  @ireachable F x y <-> segment_le (evaluation_segment G x) (evaluation_segment G y).
Proof.
  intros HD1 x y. rewrite (D1_order_characterisation G HD1 x y). split.
  - intros H a Ha. apply H; [apply aset_admissible | exact Ha].
  - intros H U HU Hx. exact (H (exist _ U HU) Hx).
Qed.

Lemma evaluation_modal {F : frame} (G : general_frame F) :
  condition_D1 G -> condition_D2 F -> forall x y,
  @mreachable F x y <-> segment_rel (evaluation_segment G x) (evaluation_segment G y).
Proof.
  intros HD1 HD2 x y. split.
  - intro Hxy. exists y. split; [exact Hxy | reflexivity].
  - intros [z [Hxz Heq]].
    change (evaluation_filter G z = evaluation_filter G y) in Heq.
    apply (HD2 x z y Hxz). split;
      apply (proj2 (evaluation_order G HD1 _ _)); intros a Ha.
    + change (pf_holds (evaluation_filter G y) a). rewrite <- Heq. exact Ha.
    + change (pf_holds (evaluation_filter G z) a). rewrite Heq. exact Ha.
Qed.

Lemma evaluation_explosion {F : frame} (G : general_frame F) (x : @nodes F) :
  evaluation_segment G x = exploding_segment (general_algebra G) <-> x = @expl F.
Proof.
  split.
  - intro H. pose proof (f_equal (@seg_head (general_algebra G)) H) as Hhead.
    change (evaluation_filter G x = improper_pf (general_algebra G)) in Hhead.
    change (pf_holds (evaluation_filter G x) (aset_bot G)). rewrite Hhead. exact I.
  - intro H. subst x. apply segment_improper_expl, pf_extensionality.
    intro a. split; [intro H; exact I | intro H; apply (adm_expl G _ (aset_admissible a))].
Qed.

(** ** The bijection on worlds

    Equal evaluation segments give worlds in the same cluster with the
    same successors, so D4 identifies them. Conversely, to realise a
    prescribed segment, use D3 to realise its head and use D4 within
    that cluster to prescribe the successor set encoded by its tail. *)

Theorem evaluation_injective {F : frame} (G : general_frame F) :
  descriptive G -> forall x y,
    evaluation_segment G x = evaluation_segment G y -> x = y.
Proof.
  intros [HD1 HD2 HD3 HD4] x y H.
  apply (D4_extensionality G HD2 HD4 x y).
  - split; apply (proj2 (evaluation_order G HD1 _ _));
      [rewrite H | rewrite <- H]; intros a Ha; exact Ha.
  - intro z. rewrite (evaluation_modal G HD1 HD2 x z),
      (evaluation_modal G HD1 HD2 y z), H. reflexivity.
Qed.

Theorem evaluation_surjective {F : frame} (G : general_frame F) :
  descriptive G -> forall s : alg_segment (general_algebra G),
    exists x, evaluation_segment G x = s.
Proof.
  intros [HD1 HD2 HD3 HD4] s.
  destruct (compact_prime_realisation G HD3 (seg_head s)) as [x Hx].
  set (U := fun y => seg_tail s (evaluation_filter G y)).
  assert (Hsat : saturated U).
  { intros y z Hy Hyz. unfold U in *. rewrite <- (evaluation_cluster G y z Hyz). exact Hy. }
  assert (Hcompat : compatible_tail G x U).
  { split.
    - intros V HV Hbox y Hy.
      change (pf_holds (evaluation_filter G y) (exist _ V HV)).
      apply (seg_box s (exist _ V HV)); [| exact Hy].
      rewrite <- Hx. exact Hbox.
    - intros V HV Hdia.
      assert (Hd : pf_holds (seg_head s)
        (@alg_diamond (general_algebra G) (exist _ V HV)))
        by (rewrite <- Hx; exact Hdia).
      destruct (seg_diamond s _ Hd) as [p [Hp Hpv]].
      destruct (compact_prime_realisation G HD3 p) as [y Hy].
      exists y. split.
      + unfold U. rewrite Hy. exact Hp.
      + change (pf_holds (evaluation_filter G y) (exist _ V HV)). rewrite Hy. exact Hpv. }
  destruct (HD4 x U Hsat Hcompat) as [y [[Hxy Htail] Hunique]].
  exists y. apply segment_extensionality.
  - change (evaluation_filter G y = seg_head s).
    rewrite <- (evaluation_cluster G x y Hxy). exact Hx.
  - intro p. split.
    + intros [z [Hyz Hz]]. apply Htail in Hyz. unfold U in Hyz. rewrite Hz in Hyz. exact Hyz.
    + intro Hp. destruct (compact_prime_realisation G HD3 p) as [z Hz].
      exists z. split; [apply Htail; unfold U; rewrite Hz; exact Hp | exact Hz].
Qed.

(** ** Recovering admissible sets

    Evaluating [theta a] at a world tests whether that world belongs
    to the admissible set [a]. Thus the admissible sets of the original
    frame are exactly the inverse images of the represented sets. *)

Theorem evaluation_admissible {F : frame} (G : general_frame F)
    (U : @nodes F -> Prop) :
  admissible G U <->
  exists a : alg_carrier (general_algebra G),
    forall x, U x <-> theta a (evaluation_segment G x).
Proof.
  split.
  - intro HU. exists (exist _ U HU). intro x. reflexivity.
  - intros [a Ha]. eapply adm_ext; [| apply aset_admissible].
    intro x. symmetry. exact (Ha x).
Qed.

(* The object representation records all the concrete isomorphism facts.
   It imposes no claim about dual maps induced by algebra homomorphisms. *)

Theorem descriptive_object_representation {F : frame} (G : general_frame F) :
  descriptive G ->
  (forall x y, evaluation_segment G x = evaluation_segment G y -> x = y) /\
  (forall s, exists x, evaluation_segment G x = s) /\
  (forall x, evaluation_segment G x = exploding_segment (general_algebra G) <-> x = @expl F) /\
  (forall x y, @ireachable F x y <-> segment_le (evaluation_segment G x) (evaluation_segment G y)) /\
  (forall x y, @mreachable F x y <-> segment_rel (evaluation_segment G x) (evaluation_segment G y)) /\
  (forall U, admissible G U <-> exists a, forall x, U x <-> theta a (evaluation_segment G x)).
Proof.
  intro HD. split; [apply evaluation_injective; exact HD |].
  split; [apply evaluation_surjective; exact HD |].
  split; [apply evaluation_explosion |].
  split; [apply evaluation_order; exact (descriptive_D1 G HD) |].
  split; [apply evaluation_modal; [exact (descriptive_D1 G HD) | exact (descriptive_D2 G HD)] |].
  apply evaluation_admissible.
Qed.
