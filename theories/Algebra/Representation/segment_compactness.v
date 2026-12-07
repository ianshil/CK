(** * Compactness of the segment general frame

    Condition D3 asks for a single segment satisfying a family of signed
    admissible sets whenever each finite subfamily has a witness. Since
    admissible sets are represented by algebra elements, we first prove
    compactness for membership and nonmembership in prime filters. *)

From Stdlib Require Import List Classical_Prop.
From Algebra.CK_algebras Require Import ck_algebra prime_filters.

Import ListNotations.

(** ** Generating a filter and an ideal from finite lists

    A finite meet collects requirements that a filter contain its factors.
    A finite join collects elements to be excluded. Closing the positive
    meets upwards and the negative joins downwards generates the filter
    and the ideal to which prime-filter extension will apply. *)

Fixpoint finite_meet {A : ck_algebra} (xs : list (alg_carrier A)) : alg_carrier A :=
  match xs with
  | [] => alg_top
  | x :: rest => alg_meet x (finite_meet rest)
  end.

Fixpoint finite_join {A : ck_algebra} (xs : list (alg_carrier A)) : alg_carrier A :=
  match xs with
  | [] => alg_bot
  | x :: rest => alg_join x (finite_join rest)
  end.

Lemma finite_meet_member {A : ck_algebra} (xs : list (alg_carrier A)) a :
  In a xs -> alg_le (finite_meet xs) a.
Proof.
  induction xs as [|x xs IH]; cbn [finite_meet]; intro Hin.
  - inversion Hin.
  - destruct Hin as [<- | Hin]; [apply alg_meet_le_l |].
    eapply alg_le_trans; [apply alg_meet_le_r | apply IH; exact Hin].
Qed.

Lemma finite_meet_lower_bound {A : ck_algebra} (xs : list (alg_carrier A)) a :
  (forall x, In x xs -> alg_le a x) -> alg_le a (finite_meet xs).
Proof.
  induction xs as [|x xs IH]; cbn [finite_meet]; intro H.
  - apply alg_le_top.
  - apply alg_le_meet.
    + apply H. left. reflexivity.
    + apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma finite_join_member {A : ck_algebra} (xs : list (alg_carrier A)) a :
  In a xs -> alg_le a (finite_join xs).
Proof.
  induction xs as [|x xs IH]; cbn [finite_join]; intro Hin.
  - inversion Hin.
  - destruct Hin as [<- | Hin]; [apply alg_le_join_l |].
    eapply alg_le_trans; [apply IH; exact Hin | apply alg_le_join_r].
Qed.

Lemma finite_join_upper_bound {A : ck_algebra} (xs : list (alg_carrier A)) a :
  (forall x, In x xs -> alg_le x a) -> alg_le (finite_join xs) a.
Proof.
  induction xs as [|x xs IH]; cbn [finite_join]; intro H.
  - apply alg_bot_le.
  - apply alg_join_le.
    + apply H. left. reflexivity.
    + apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Definition generated_filter {A : ck_algebra} (P : alg_carrier A -> Prop)
    (a : alg_carrier A) : Prop :=
  exists xs, (forall x, In x xs -> P x) /\ alg_le (finite_meet xs) a.

Definition generated_ideal {A : ck_algebra} (N : alg_carrier A -> Prop)
    (a : alg_carrier A) : Prop :=
  exists xs, (forall x, In x xs -> N x) /\ alg_le a (finite_join xs).

Lemma generated_filter_is_filter {A : ck_algebra} (P : alg_carrier A -> Prop) :
  alg_filter (generated_filter P).
Proof.
  constructor.
  - exists []. split; [intros x H; inversion H | apply alg_le_refl].
  - intros a b Hab [xs [Hxs Hxa]]. exists xs. split; [exact Hxs |].
    eapply alg_le_trans; eassumption.
  - intros a b [xs [Hxs Hxa]] [ys [Hys Hyb]]. exists (xs ++ ys). split.
    + intros x Hx. apply in_app_or in Hx. destruct Hx; auto.
    + apply alg_le_meet.
      * eapply alg_le_trans; [|exact Hxa]. apply finite_meet_lower_bound.
        intros x Hx. apply finite_meet_member, in_or_app. left. exact Hx.
      * eapply alg_le_trans; [|exact Hyb]. apply finite_meet_lower_bound.
        intros y Hy. apply finite_meet_member, in_or_app. right. exact Hy.
Qed.

Lemma generated_ideal_is_ideal {A : ck_algebra} (N : alg_carrier A -> Prop) :
  alg_ideal (generated_ideal N).
Proof.
  constructor.
  - exists []. split; [intros x H; inversion H | apply alg_le_refl].
  - intros a b Hab [xs [Hxs Hbx]]. exists xs. split; [exact Hxs |].
    eapply alg_le_trans; eassumption.
  - intros a b [xs [Hxs Hax]] [ys [Hys Hby]]. exists (xs ++ ys). split.
    + intros x Hx. apply in_app_or in Hx. destruct Hx; auto.
    + apply alg_join_le.
      * eapply alg_le_trans; [exact Hax |]. apply finite_join_upper_bound.
        intros x Hx. apply finite_join_member, in_or_app. left. exact Hx.
      * eapply alg_le_trans; [exact Hby |]. apply finite_join_upper_bound.
        intros y Hy. apply finite_join_member, in_or_app. right. exact Hy.
Qed.

Lemma generated_filter_contains {A : ck_algebra} (P : alg_carrier A -> Prop) a :
  P a -> generated_filter P a.
Proof.
  intro Ha. exists [a]. split.
  - intros x [<- | H]; [exact Ha | inversion H].
  - apply alg_meet_le_l.
Qed.

Lemma generated_ideal_contains {A : ck_algebra} (N : alg_carrier A -> Prop) a :
  N a -> generated_ideal N a.
Proof.
  intro Ha. exists [a]. split.
  - intros x [<- | H]; [exact Ha | inversion H].
  - apply alg_le_join_l.
Qed.

Lemma pf_finite_meet {A : ck_algebra} (p : prime_filter A)
    (xs : list (alg_carrier A)) :
  (forall a, In a xs -> pf_holds p a) -> pf_holds p (finite_meet xs).
Proof.
  induction xs as [|x xs IH]; cbn [finite_meet]; intro H.
  - apply pf_top.
  - apply pf_meet.
    + apply H. left. reflexivity.
    + apply IH. intros a Ha. apply H. right. exact Ha.
Qed.

Lemma pf_finite_join_not {A : ck_algebra} (p : prime_filter A)
    (xs : list (alg_carrier A)) :
  ~ pf_holds p alg_bot ->
  (forall a, In a xs -> ~ pf_holds p a) -> ~ pf_holds p (finite_join xs).
Proof.
  induction xs as [|x xs IH]; cbn [finite_join]; intros Hbot Hxs Hjoin.
  - exact (Hbot Hjoin).
  - destruct (pf_prime p _ _ Hjoin) as [Hx | Hrest].
    + apply (Hxs x); [left; reflexivity | exact Hx].
    + apply (IH Hbot); [intros a Ha; apply Hxs; right; exact Ha | exact Hrest].
Qed.

(** ** From finite witnesses to one prime filter

    With no negative requirements the improper prime filter is a witness.
    Otherwise, adding one fixed negative to each finite test ensures that
    its witness omits bottom, even when the original negative list is
    empty. An intersection of the generated filter and ideal would then
    contradict a finite test. Prime-filter extension gives a witness for
    the whole family. *)

Theorem prime_filter_compactness_from_extension {A : ck_algebra}
    (extend : forall (F I : alg_carrier A -> Prop),
      alg_filter F -> alg_ideal I ->
      (forall a, F a -> I a -> False) ->
      exists p : prime_filter A,
        (forall a, F a -> pf_holds p a) /\
        (forall a, I a -> ~ pf_holds p a))
    (P N : alg_carrier A -> Prop) :
  (forall ps ns : list (alg_carrier A),
    (forall a, In a ps -> P a) ->
    (forall a, In a ns -> N a) ->
    exists p : prime_filter A,
      (forall a, In a ps -> pf_holds p a) /\
      (forall a, In a ns -> ~ pf_holds p a)) ->
  exists p : prime_filter A,
    (forall a, P a -> pf_holds p a) /\
    (forall a, N a -> ~ pf_holds p a).
Proof.
  intro Hfinite. destruct (classic (exists a, N a)) as [[a0 Ha0] | Hnone].
  - assert (Hdisjoint : forall a, generated_filter P a -> generated_ideal N a -> False).
    { intros a [ps [Hps Hpa]] [ns [Hns Han]].
      assert (Hns' : forall b, In b (a0 :: ns) -> N b).
      { intros b [<- | Hb]; [exact Ha0 | apply Hns; exact Hb]. }
      destruct (Hfinite ps (a0 :: ns) Hps Hns') as [q [Hqpos Hqneg]].
      apply (pf_finite_join_not q ns).
      - intro Hbot. apply (Hqneg a0); [left; reflexivity |].
        eapply pf_up; [apply alg_bot_le | exact Hbot].
      - intros b Hb. apply Hqneg. right. exact Hb.
      - eapply pf_up.
        + eapply alg_le_trans; [exact Hpa | exact Han].
        + apply pf_finite_meet. exact Hqpos. }
    destruct (extend (generated_filter P) (generated_ideal N)
      (generated_filter_is_filter P) (generated_ideal_is_ideal N) Hdisjoint)
      as [p [Hpos Hneg]].
    exists p. split.
    + intros a Ha. apply Hpos, generated_filter_contains. exact Ha.
    + intros a Ha. apply Hneg, generated_ideal_contains. exact Ha.
  - exists (improper_pf A). split.
    + intros a Ha. exact I.
    + intros a Ha. exfalso. apply Hnone. exists a. exact Ha.
Qed.

From Kripke Require Import kripke_sem.
From Algebra.General_frames Require Import general_frames descriptive_frames.
From Algebra.Representation Require Import algebra_segments.

(** ** From prime filters to segments

    A positive test for an admissible set represented by [a] requires
    [a] in the head, and a negative test excludes it. We translate finite
    lists of these tests, so a world witnessing a list supplies a prime
    filter witnessing the corresponding membership requirements. *)

Definition signed_element (A : ck_algebra) := (alg_carrier A * bool)%type.

Definition element_test_holds {A : ck_algebra}
    (t : signed_element A) (p : prime_filter A) : Prop :=
  if snd t then pf_holds p (fst t) else ~ pf_holds p (fst t).

Definition represented_test {A : ck_algebra}
    (T : signed_set (segment_frame A) -> Prop) (t : signed_element A) : Prop :=
  exists U : alg_segment A -> Prop,
    T (U, snd t) /\ forall s, U s <-> theta (fst t) s.

(** Representatives are selected only for a finite list.  In particular,
    this transfer does not invoke a choice function for every admissible
    set in the original family. *)

Lemma finite_theta_representatives {A : ck_algebra}
    (T : signed_set (segment_frame A) -> Prop) (ts : list (signed_element A)) :
  (forall t, In t ts -> represented_test T t) ->
  exists us : list (signed_set (segment_frame A)),
    (forall u, In u us -> T u) /\
    forall s : alg_segment A,
      (forall u, In u us -> test_holds u s) ->
      forall t, In t ts -> element_test_holds t (seg_head s).
Proof.
  induction ts as [|[a sign] ts IH]; intro Hrep.
  - exists []. split; [intros u H; inversion H |].
    intros s H u Hu. inversion Hu.
  - destruct (Hrep (a, sign) (or_introl eq_refl)) as [U [HT HU]].
    assert (Hrest : forall t, In t ts -> represented_test T t).
    { intros t Ht. apply Hrep. right. exact Ht. }
    destruct (IH Hrest) as [us [Hus Htranslate]].
    exists ((U, sign) :: us). split.
    + intros u [<- | Hin]; [exact HT | apply Hus; exact Hin].
    + intros s Hsat t [Ht | Ht].
      * subst t. specialize (Hsat (U, sign) (or_introl eq_refl)).
        destruct sign; cbn [test_holds element_test_holds] in Hsat |- *.
        -- apply (proj1 (HU s)). exact Hsat.
        -- intro Ha. apply Hsat. apply (proj2 (HU s)). exact Ha.
      * apply (Htranslate s); [|exact Ht].
        intros u Hu. apply Hsat. right. exact Hu.
Qed.

Lemma finite_signed_prime_witness {A : ck_algebra}
    (T : signed_set (segment_frame A) -> Prop) :
  finite_satisfiable T ->
  forall ps ns : list (alg_carrier A),
    (forall a, In a ps -> represented_test T (a, true)) ->
    (forall a, In a ns -> represented_test T (a, false)) ->
    exists p : prime_filter A,
      (forall a, In a ps -> pf_holds p a) /\
      (forall a, In a ns -> ~ pf_holds p a).
Proof.
  intros Hfinite ps ns Hps Hns.
  set (ts := map (fun a => (a, true)) ps ++ map (fun a => (a, false)) ns).
  assert (Hrep : forall t, In t ts -> represented_test T t).
  { intros t Ht. unfold ts in Ht. apply in_app_or in Ht.
    destruct Ht as [Ht | Ht]; apply in_map_iff in Ht;
      destruct Ht as [a [<- Ha]]; [apply Hps | apply Hns]; exact Ha. }
  destruct (finite_theta_representatives T ts Hrep) as [us [Hus Htranslate]].
  destruct (Hfinite us Hus) as [s Hsat].
  exists (seg_head s). split.
  - intros a Ha. change (element_test_holds (a, true) (seg_head s)).
    apply (Htranslate s Hsat). unfold ts. apply in_or_app. left.
    apply in_map_iff. exists a. split; [reflexivity | exact Ha].
  - intros a Ha. change (element_test_holds (a, false) (seg_head s)).
    apply (Htranslate s Hsat). unfold ts. apply in_or_app. right.
    apply in_map_iff. exists a. split; [reflexivity | exact Ha].
Qed.

(** A single prime filter now meets all the requirements. Any segment
    with that head has the same membership in every admissible set, so
    the trivial segment on this filter witnesses D3. *)

Theorem segment_D3 (A : ck_algebra) : condition_D3 (segment_general_frame A).
Proof.
  intros T Hadmissible Hfinite.
  destruct (prime_filter_compactness_from_extension (@prime_filter_extension A)
    (fun a => represented_test T (a, true))
    (fun a => represented_test T (a, false))
    (finite_signed_prime_witness T Hfinite)) as [p [Hpos Hneg]].
  exists (trivial_segment p). intros [U sign] HT.
  destruct (Hadmissible (U, sign) HT) as [a Ha].
  destruct sign; cbn [test_holds].
  - apply (proj2 (Ha (trivial_segment p))).
    apply Hpos. exists U. split; assumption.
  - intro HU. apply (Hneg a).
    + exists U. split; assumption.
    + apply (proj1 (Ha (trivial_segment p))). exact HU.
Qed.
