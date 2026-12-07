From Stdlib Require Import Arith Classical_Prop.
From Syntax Require Import im_syntax.
From Kripke Require Import kripke_sem.
From Sahlqvist_prelims Require Import sahlqvist_syntax sahlqvist_semantics.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Sahlqvist_prelims Require Import semi_descriptive.

(** * Admissible and closed valuations

    For each proposition letter, an admissible valuation gives an
    admissible set of worlds, and a closed valuation gives an intersection
    of admissible sets. An admissible valuation on the underlying frame
    can also be used as a valuation of the general frame. The two models
    agree on forcing, and each formula then has an admissible truth set. *)

Definition admissible_valuation {F : frame} (G : general_frame F)
    (V : valuation F) : Prop :=
  forall p, admissible G (fun x => vholds V x p).

Definition admissible_over {F : frame} (G : general_frame F)
    (V U : valuation F) : Prop :=
  valuation_le V U /\ admissible_valuation G U.

Definition closed_valuation {F : frame} (G : general_frame F)
    (V : valuation F) : Prop :=
  forall p, closed_admissible G (fun x => vholds V x p).

Definition general_as_valuation {F : frame} (G : general_frame F)
    (U : general_valuation G) : valuation F.
Proof.
  refine {| vholds := fun x p => aset_holds (U p) x |}.
  - intros x y Hxy p Hx.
    exact (adm_up G _ (aset_admissible (U p)) x y Hxy Hx).
  - intro p. exact (adm_expl G _ (aset_admissible (U p))).
Defined.

Definition valuation_as_general {F : frame} (G : general_frame F)
    (U : valuation F) (HU : admissible_valuation G U) : general_valuation G :=
  fun p => exist _ (fun x => vholds U x p) (HU p).

Lemma general_as_valuation_model {F : frame} (G : general_frame F)
    (U : general_valuation G) : vmodel (general_as_valuation G U) = general_model U.
Proof. reflexivity. Qed.

Lemma valuation_as_general_truth {F : frame} (G : general_frame F)
    (U : valuation F) (HU : admissible_valuation G U) (φ : form) :
  forall x, forces (general_model (valuation_as_general G U HU)) x φ <->
    forces (vmodel U) x φ.
Proof.
  induction φ; cbn; intros x; try reflexivity.
  - rewrite IHφ1, IHφ2. reflexivity.
  - rewrite IHφ1, IHφ2. reflexivity.
  - split; intros H y Hxy Hy.
    + apply (proj1 (IHφ2 y)), (H y Hxy), (proj2 (IHφ1 y)), Hy.
    + apply (proj2 (IHφ2 y)), (H y Hxy), (proj1 (IHφ1 y)), Hy.
  - split; intros H y Hxy z Hyz.
    + apply (proj1 (IHφ z)), (H y Hxy z Hyz).
    + apply (proj2 (IHφ z)), (H y Hxy z Hyz).
  - split; intros H y Hxy; destruct (H y Hxy) as [z [Hyz Hz]];
      exists z; split; [exact Hyz | | exact Hyz |].
    + apply (proj1 (IHφ z)), Hz.
    + apply (proj2 (IHφ z)), Hz.
Qed.

Lemma admissible_valuation_truth {F : frame} (G : general_frame F)
    (U : valuation F) :
  admissible_valuation G U -> forall φ,
    admissible G (fun x => forces (vmodel U) x φ).
Proof.
  intros HU φ. induction φ; cbn [forces].
  - apply HU.
  - apply adm_bot.
  - apply adm_meet; assumption.
  - apply adm_join; assumption.
  - apply adm_imp; assumption.
  - apply adm_box; assumption.
  - apply adm_diamond; assumption.
Qed.

(** * Admissible valuations above a fixed valuation

    The top valuation lies above every valuation. Pointwise intersection
    gives a common lower bound for two admissible valuations above [V]
    that still contains [V]. To test a single letter, we prescribe an
    admissible superset of its value and assign all worlds to every other
    letter. *)

Definition top_valuation (F : frame) : valuation F.
Proof.
  refine {| vholds := fun _ _ => True |}; intros; exact I.
Defined.

Lemma top_admissible_over {F : frame} (G : general_frame F) (V : valuation F) :
  admissible_over G V (top_valuation F).
Proof.
  split; [intros x p Hx; exact I | intro p; apply adm_top].
Qed.

Definition meet_valuation {F : frame} (U W : valuation F) : valuation F.
Proof.
  refine {| vholds := fun x p => vholds U x p /\ vholds W x p |}.
  - intros x y Hxy p [HU HW]. split; eapply vup; eassumption.
  - intro p. split; apply vexpl.
Defined.

Lemma meet_valuation_le_l {F : frame} (U W : valuation F) :
  valuation_le (meet_valuation U W) U.
Proof. intros x p H. exact (proj1 H). Qed.

Lemma meet_valuation_le_r {F : frame} (U W : valuation F) :
  valuation_le (meet_valuation U W) W.
Proof. intros x p H. exact (proj2 H). Qed.

Lemma meet_admissible_over {F : frame} (G : general_frame F)
    (V U W : valuation F) :
  admissible_over G V U -> admissible_over G V W ->
  admissible_over G V (meet_valuation U W).
Proof.
  intros [HVU HU] [HVW HW]. split.
  - intros x p Hx. split; [apply HVU | apply HVW]; exact Hx.
  - intro p. apply adm_meet; [apply HU | apply HW].
Qed.

Definition single_admissible_valuation {F : frame} (G : general_frame F)
    (p : nat) (U : @nodes F -> Prop) (HU : admissible G U) : valuation F.
Proof.
  refine {| vholds := fun x q => if Nat.eq_dec q p then U x else True |}.
  - intros x y Hxy q Hx. destruct (Nat.eq_dec q p); [| exact I].
    exact (adm_up G U HU x y Hxy Hx).
  - intro q. destruct (Nat.eq_dec q p); [exact (adm_expl G U HU) | exact I].
Defined.

Lemma single_admissible_over {F : frame} (G : general_frame F)
    (V : valuation F) (p : nat) (U : @nodes F -> Prop) (HU : admissible G U) :
  (forall x, vholds V x p -> U x) ->
  admissible_over G V (single_admissible_valuation G p U HU).
Proof.
  intro Hsup. split.
  - intros x q Hx. cbn. destruct (Nat.eq_dec q p) as [-> | Hne];
      [apply Hsup; exact Hx | exact I].
  - intro q. cbn. destruct (Nat.eq_dec q p); [exact HU | apply adm_top].
Qed.

(** * Positive formulas at a closed valuation

    A positive formula holds under a closed valuation [V] exactly when
    it holds under every admissible valuation above [V]. Monotonicity
    gives the forward direction. For the converse, the diamond case
    uses compactness of the set of modal successors to obtain one
    successor witnessing the subformula for all these valuations. *)

Lemma positive_closed_reflection_dagger {F : frame} (G : general_frame F)
    (HS : semi_descriptive_dagger G) (V : valuation F) :
  closed_valuation G V -> forall φ, positive φ -> forall w,
  (forall U : valuation F, admissible_over G V U -> forces (vmodel U) w φ) ->
  forces (vmodel V) w φ.
Proof.
  intros HC φ Hpos.
  induction Hpos as
    [p | | |φ ψ Hp IHp Hq IHq |φ ψ Hp IHp Hq IHq
       |φ Hp IHp |φ Hp IHp]; intros w H.
  - apply (proj2 (HC p w)). intros U HU Hsup.
    pose proof (H (single_admissible_valuation G p U HU)
      (single_admissible_over G V p U HU Hsup)) as Hsingle.
    cbn in Hsingle. destruct (Nat.eq_dec p p); [exact Hsingle | contradiction].
  - exact (H (top_valuation F) (top_admissible_over G V)).
  - intros y Hwy Hy. exact Hy.
  - split.
    + apply IHp. intros U HU. exact (proj1 (H U HU)).
    + apply IHq. intros U HU. exact (proj2 (H U HU)).
  - destruct (classic (forces (vmodel V) w φ)) as [Hφ | Hnφ];
      [left; exact Hφ | right].
    apply IHq. intros U HU. apply NNPP. intro Hnψ.
    apply Hnφ, IHp. intros W HW.
    destruct (H (meet_valuation U W) (meet_admissible_over G V U W HU HW))
      as [Hφ | Hψ].
    + exact (positive_monotone (meet_valuation U W) W φ Hp
        (meet_valuation_le_r U W) w Hφ).
    + exfalso. apply Hnψ.
      exact (positive_monotone (meet_valuation U W) U ψ Hq
        (meet_valuation_le_l U W) w Hψ).
  - intros y Hwy z Hyz. apply IHp. intros U HU.
    exact (H U HU y Hwy z Hyz).
  - intros y Hwy.
    set (J := {U : valuation F | admissible_over G V U}).
    set (tests := fun j : J =>
      ((fun z => forces (vmodel (proj1_sig j)) z φ), true)).
    assert (HJ : exists j : J, True).
    { exists (exist _ (top_valuation F) (top_admissible_over G V)). exact I. }
    assert (Htests : forall j : J, admissible G (fst (tests j))).
    { intros [U HU]. apply admissible_valuation_truth. exact (proj2 HU). }
    assert (Hdir : forall i j : J, exists k : J, forall z,
      test_holds (tests k) z -> test_holds (tests i) z /\ test_holds (tests j) z).
    { intros [U HU] [W HW].
      exists (exist _ (meet_valuation U W) (meet_admissible_over G V U W HU HW)).
      intros z Hz. split.
      - exact (positive_monotone (meet_valuation U W) U φ Hp
          (meet_valuation_le_l U W) z Hz).
      - exact (positive_monotone (meet_valuation U W) W φ Hp
          (meet_valuation_le_r U W) z Hz). }
    assert (Hnonempty : forall j : J, exists z,
      @mreachable F y z /\ test_holds (tests j) z).
    { intros [U HU]. exact (H U HU y Hwy). }
    destruct (signed_closed_directed_compact G (@mreachable F y) J tests
      (dagger_D3 G HS) (dagger_D2p G HS y) HJ Htests Hdir Hnonempty)
      as [z [Hyz Hz]].
    exists z. split; [exact Hyz |]. apply IHp. intros U HU.
    exact (Hz (exist _ U HU)).
Qed.

Theorem positive_closed_continuity_dagger {F : frame} (G : general_frame F)
    (HS : semi_descriptive_dagger G) (V : valuation F) (HC : closed_valuation G V)
    (φ : form) (Hpos : positive φ) (w : @nodes F) :
  forces (vmodel V) w φ <->
  forall U : valuation F, admissible_over G V U -> forces (vmodel U) w φ.
Proof.
  split.
  - intros H U HU. exact (positive_monotone V U φ Hpos (proj1 HU) w H).
  - apply (positive_closed_reflection_dagger G HS V HC φ Hpos w).
Qed.

(** The same reflection and continuity statements hold on semi-descriptive
    frames satisfying D4′ because that condition implies D4†. *)

Lemma positive_closed_reflection {F : frame} (G : general_frame F)
    (HS : semi_descriptive G) (V : valuation F) :
  closed_valuation G V -> forall φ, positive φ -> forall w,
  (forall U : valuation F, admissible_over G V U -> forces (vmodel U) w φ) ->
  forces (vmodel V) w φ.
Proof. exact (positive_closed_reflection_dagger G (semi_descriptive_to_dagger G HS) V). Qed.

Theorem positive_closed_continuity {F : frame} (G : general_frame F)
    (HS : semi_descriptive G) (V : valuation F) (HC : closed_valuation G V)
    (φ : form) (Hpos : positive φ) (w : @nodes F) :
  forces (vmodel V) w φ <->
  forall U : valuation F, admissible_over G V U -> forces (vmodel U) w φ.
Proof. exact (positive_closed_continuity_dagger G (semi_descriptive_to_dagger G HS) V HC φ Hpos w). Qed.
