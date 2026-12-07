(** * Prime filters of a CK-algebra

    The main result is [prime_filter_extension]. Given a filter [F] and an
    ideal [I] disjoint from it, we construct a prime filter containing [F]
    and still disjoint from [I]. Choosing [F] and [I] appropriately gives
    order separation and the witnesses for implication, box and diamond
    used in the segment representation. *)

From Stdlib Require Import Logic.Classical_Prop Logic.FunctionalExtensionality
  Logic.PropExtensionality.
From Algebra.CK_algebras Require Import ck_algebra set_maximality.

Record alg_filter {A : ck_algebra} (P : alg_carrier A -> Prop) : Prop := {
  filter_top : P alg_top;
  filter_up : forall x y, alg_le x y -> P x -> P y;
  filter_meet : forall x y, P x -> P y -> P (alg_meet x y)
}.

Record alg_ideal {A : ck_algebra} (P : alg_carrier A -> Prop) : Prop := {
  ideal_bot : P alg_bot;
  ideal_down : forall x y, alg_le x y -> P y -> P x;
  ideal_join : forall x y, P x -> P y -> P (alg_join x y)
}.

Arguments filter_top {A P} _.
Arguments filter_up {A P} _ _ _ _ _.
Arguments filter_meet {A P} _ _ _ _ _.
Arguments ideal_bot {A P} _.
Arguments ideal_down {A P} _ _ _ _ _.
Arguments ideal_join {A P} _ _ _ _ _.

(** We allow the improper prime filter, which contains every element.
    The segment representation uses it to construct the exploding world. *)

Record prime_filter (A : ck_algebra) := {
  pf_holds : alg_carrier A -> Prop;
  pf_top : pf_holds alg_top;
  pf_up : forall x y, alg_le x y -> pf_holds x -> pf_holds y;
  pf_meet : forall x y, pf_holds x -> pf_holds y -> pf_holds (alg_meet x y);
  pf_prime : forall x y, pf_holds (alg_join x y) -> pf_holds x \/ pf_holds y
}.

Arguments pf_holds {A} _ _.
Arguments pf_top {A} _.
Arguments pf_up {A} _ _ _ _ _.
Arguments pf_meet {A} _ _ _ _ _.
Arguments pf_prime {A} _ _ _ _.

Definition improper_pf (A : ck_algebra) : prime_filter A.
Proof.
  refine {| pf_holds := fun _ => True |}; intros; auto.
Defined.

(** To rewrite one prime filter as another, we turn agreement on membership
    into equality of records. Propositional and functional extensionality
    identify the two membership predicates. Proof irrelevance then identifies
    the proofs of the filter laws. *)

Lemma pf_extensionality {A : ck_algebra} (p q : prime_filter A) :
  (forall a, pf_holds p a <-> pf_holds q a) -> p = q.
Proof.
  destruct p as [P Pt Pu Pm Pp], q as [Q Qt Qu Qm Qp]; cbn.
  intro H. assert (P = Q) as HPQ.
  { apply functional_extensionality. intro a.
    apply propositional_extensionality, H. }
  subst Q. f_equal; apply PropExtensionality.proof_irrelevance.
Qed.

Lemma prime_filter_is_filter {A : ck_algebra} (p : prime_filter A) :
  alg_filter (pf_holds p).
Proof.
  constructor; [apply pf_top | apply pf_up | apply pf_meet].
Qed.

Lemma pf_bot_improper {A : ck_algebra} (p : prime_filter A) :
  pf_holds p alg_bot -> p = improper_pf A.
Proof.
  intro Hbot. apply pf_extensionality. intro a.
  change (pf_holds p a <-> True). split; [auto |].
  intros _. eapply pf_up; [apply alg_bot_le | exact Hbot].
Qed.

Lemma pf_meet_iff {A : ck_algebra} (p : prime_filter A) (a b : alg_carrier A) :
  pf_holds p (alg_meet a b) <-> pf_holds p a /\ pf_holds p b.
Proof.
  split.
  - intro H. split; eapply pf_up;
      [apply alg_meet_le_l | exact H | apply alg_meet_le_r | exact H].
  - intros [Ha Hb]. apply pf_meet; assumption.
Qed.

Lemma pf_join_iff {A : ck_algebra} (p : prime_filter A) (a b : alg_carrier A) :
  pf_holds p (alg_join a b) <-> pf_holds p a \/ pf_holds p b.
Proof.
  split; [apply pf_prime |]. intros [Ha | Hb]; eapply pf_up;
    [apply alg_le_join_l | exact Ha | apply alg_le_join_r | exact Hb].
Qed.

Lemma pf_imp_elim {A : ck_algebra} (p : prime_filter A) (a b : alg_carrier A) :
  pf_holds p (alg_imp a b) -> pf_holds p a -> pf_holds p b.
Proof.
  intros Himp Ha. eapply pf_up; [exact (alg_imp_elim a b) |].
  apply pf_meet; assumption.
Qed.

(** ** Filters and ideals used for extension

    The principal filter above [a] forces an extension to contain [a].
    Avoiding the principal ideal below [b] forces it to omit [b]. To add
    [a] to an existing filter [F], we take all elements above a meet of
    [a] with some element of [F]. *)

Lemma principal_filter_is_filter {A : ck_algebra} (a : alg_carrier A) :
  alg_filter (fun x => alg_le a x).
Proof.
  constructor.
  - apply alg_le_top.
  - intros x y Hxy Hax. eapply alg_le_trans; eassumption.
  - intros x y Hax Hay. apply alg_le_meet; assumption.
Qed.

Lemma principal_ideal_is_ideal {A : ck_algebra} (a : alg_carrier A) :
  alg_ideal (fun x => alg_le x a).
Proof.
  constructor.
  - apply alg_bot_le.
  - intros x y Hxy Hya. eapply alg_le_trans; eassumption.
  - intros x y Hxa Hya. apply alg_join_le; assumption.
Qed.

Definition adjoin_filter {A : ck_algebra} (F : alg_carrier A -> Prop)
    (a x : alg_carrier A) : Prop :=
  exists f, F f /\ alg_le (alg_meet f a) x.

Lemma adjoin_filter_is_filter {A : ck_algebra}
    (F : alg_carrier A -> Prop) (a : alg_carrier A) :
  alg_filter F -> alg_filter (adjoin_filter F a).
Proof.
  intro HF. constructor.
  - exists alg_top. split; [apply (filter_top HF) | apply alg_le_top].
  - intros x y Hxy [f [Hf Hfx]]. exists f. split; [exact Hf |].
    eapply alg_le_trans; eassumption.
  - intros x y [f [Hf Hfx]] [g [Hg Hgy]].
    exists (alg_meet f g). split; [apply (filter_meet HF); assumption |].
    apply alg_le_meet.
    + eapply alg_le_trans; [| exact Hfx].
      apply alg_meet_mono; [apply alg_meet_le_l | apply alg_le_refl].
    + eapply alg_le_trans; [| exact Hgy].
      apply alg_meet_mono; [apply alg_meet_le_r | apply alg_le_refl].
Qed.

Lemma adjoin_filter_contains {A : ck_algebra}
    (F : alg_carrier A -> Prop) (a x : alg_carrier A) :
  F x -> adjoin_filter F a x.
Proof.
  intro Hx. exists x. split; [exact Hx | apply alg_meet_le_l].
Qed.

Lemma adjoin_filter_self {A : ck_algebra}
    (F : alg_carrier A -> Prop) (a : alg_carrier A) :
  alg_filter F -> adjoin_filter F a a.
Proof.
  intro HF. exists alg_top.
  split; [apply (filter_top HF) | apply alg_meet_le_r].
Qed.

Lemma box_preimage_filter {A : ck_algebra} (p : prime_filter A) :
  alg_filter (fun a => pf_holds p (alg_box a)).
Proof.
  constructor.
  - rewrite alg_box_top. apply pf_top.
  - intros x y Hxy Hx. eapply pf_up; [apply alg_box_monotone; exact Hxy | exact Hx].
  - intros x y Hx Hy. rewrite alg_box_meet. apply pf_meet; assumption.
Qed.

(** ** Why a maximal disjoint filter is prime

    Order the filters disjoint from [I] by inclusion. If [a] lies outside
    a maximal such filter [G], adjoining [a] must produce a filter that
    meets [I]. We use excluded middle to obtain a witness to this
    intersection. *)

Definition filter_maximal_avoiding {A : ck_algebra}
    (G I : alg_carrier A -> Prop) : Prop :=
  forall H, alg_filter H ->
    (forall x, G x -> H x) ->
    (forall x, H x -> I x -> False) ->
    forall x, H x -> G x.

Lemma maximal_filter_adjoin_obstruction {A : ck_algebra}
    (G I : alg_carrier A -> Prop) (a : alg_carrier A) :
  alg_filter G -> filter_maximal_avoiding G I -> ~ G a ->
  exists f i, G f /\ I i /\ alg_le (alg_meet f a) i.
Proof.
  intros HG Hmax Hna.
  destruct (classic (exists x, adjoin_filter G a x /\ I x)) as [Hex | Hnone].
  - destruct Hex as [i [[f [Hf Hfi]] Hi]].
    exists f, i. repeat split; assumption.
  - exfalso. apply Hna.
    apply (Hmax (adjoin_filter G a)).
    + apply adjoin_filter_is_filter. exact HG.
    + intros x Hx. apply adjoin_filter_contains. exact Hx.
    + intros x Hx HIx. apply Hnone. exists x. split; assumption.
    + apply adjoin_filter_self. exact HG.
Qed.

(** Suppose [G] contains the join of [a] and [b]. If both were absent,
    adjoining either one would give a witness as above. Distributivity
    combines the two witnesses to produce an element of both [G] and [I]. *)

Lemma maximal_disjoint_filter_prime {A : ck_algebra}
    (G I : alg_carrier A -> Prop) :
  alg_filter G -> alg_ideal I ->
  (forall x, G x -> I x -> False) -> filter_maximal_avoiding G I ->
  forall a b, G (alg_join a b) -> G a \/ G b.
Proof.
  intros HG HI Hdisjoint Hmax a b Hjoin.
  destruct (classic (G a)) as [Ha | Hna]; [left; exact Ha |].
  destruct (classic (G b)) as [Hb | Hnb]; [right; exact Hb |].
  destruct (maximal_filter_adjoin_obstruction G I a HG Hmax Hna)
    as [f [i [Hf [Hi Hfi]]]].
  destruct (maximal_filter_adjoin_obstruction G I b HG Hmax Hnb)
    as [g [j [Hg [Hj Hgj]]]].
  exfalso.
  apply (Hdisjoint (alg_meet (alg_meet f g) (alg_join a b))).
  - apply (filter_meet HG); [apply (filter_meet HG); assumption | exact Hjoin].
  - apply (ideal_down HI _ (alg_join i j)).
    + rewrite alg_meet_join_distrib. apply alg_join_le.
      * eapply alg_le_trans.
        -- apply alg_meet_mono; [apply alg_meet_le_l | apply alg_le_refl].
        -- eapply alg_le_trans; [exact Hfi | apply alg_le_join_l].
      * eapply alg_le_trans.
        -- apply alg_meet_mono; [apply alg_meet_le_r | apply alg_le_refl].
        -- eapply alg_le_trans; [exact Hgj | apply alg_le_join_r].
    + apply (ideal_join HI); assumption.
Qed.

(** ** Disjointness for the implication and modal witnesses

    If [p] omits [alg_imp a b], we can adjoin [a] to [p] while avoiding
    the ideal below [b]. For box and diamond the starting filter is the
    inverse image of [p] under box. In the diamond case we also adjoin
    the element that the witness must contain. *)

Lemma implication_adjoin_disjoint {A : ck_algebra}
    (p : prime_filter A) (a b : alg_carrier A) :
  ~ pf_holds p (alg_imp a b) ->
  forall x, adjoin_filter (pf_holds p) a x -> alg_le x b -> False.
Proof.
  intros Hnot x [f [Hf Hfx]] Hxb. apply Hnot.
  apply (pf_up p f (alg_imp a b)); [| exact Hf].
  apply (proj1 (alg_imp_adjoint _ _ _)).
  eapply alg_le_trans; eassumption.
Qed.

Lemma box_preimage_disjoint {A : ck_algebra}
    (p : prime_filter A) (a : alg_carrier A) :
  ~ pf_holds p (alg_box a) ->
  forall x, pf_holds p (alg_box x) -> alg_le x a -> False.
Proof.
  intros Hnot x Hx Hxa. apply Hnot.
  eapply pf_up; [apply alg_box_monotone; exact Hxa | exact Hx].
Qed.

Lemma diamond_adjoin_disjoint {A : ck_algebra}
    (p : prime_filter A) (a b : alg_carrier A) :
  pf_holds p (alg_diamond b) -> ~ pf_holds p (alg_diamond a) ->
  forall x, adjoin_filter (fun c => pf_holds p (alg_box c)) b x ->
    alg_le x a -> False.
Proof.
  intros Hb Hnot x [f [Hf Hfx]] Hxa. apply Hnot.
  apply (pf_up p (alg_diamond (alg_meet f b)) (alg_diamond a)).
  - apply alg_diamond_monotone. eapply alg_le_trans; eassumption.
  - eapply pf_up; [exact (alg_box_diamond f b) |].
    apply pf_meet; assumption.
Qed.

(** ** Constructing the prime extension

    Consider all filters containing [F] and disjoint from [I]. The family
    contains [F] and is closed under unions of nonempty chains. The
    maximality principle therefore supplies a member [G] to which
    [maximal_disjoint_filter_prime] applies. *)

Lemma prime_filter_extension_from_maximality {A : ck_algebra}
    (maximal_family : forall Q : (alg_carrier A -> Prop) -> Prop,
      (exists P, Q P) ->
      (forall C : (alg_carrier A -> Prop) -> Prop,
        (exists P, C P) ->
        (forall P, C P -> Q P) ->
        (forall P S, C P -> C S ->
          (forall x, P x -> S x) \/ (forall x, S x -> P x)) ->
        Q (fun x => exists P, C P /\ P x)) ->
      exists M, Q M /\ forall N, Q N ->
        (forall x, M x -> N x) -> forall x, N x -> M x)
    (F I : alg_carrier A -> Prop) :
  alg_filter F -> alg_ideal I ->
  (forall a, F a -> I a -> False) ->
  exists p : prime_filter A,
    (forall a, F a -> pf_holds p a) /\
    (forall a, I a -> ~ pf_holds p a).
Proof.
  intros HF HI Hdisjoint.
  set (Q := fun G : alg_carrier A -> Prop =>
    alg_filter G /\ (forall x, F x -> G x) /\ (forall x, G x -> I x -> False)).
  assert (Hinitial : exists G, Q G).
  { exists F. split; [exact HF |]. split; [auto | exact Hdisjoint]. }
  (* For meet closure of a chain union, the two elements may come from
     different filters. The larger of those two filters contains both. *)
  assert (Hunions : forall C : (alg_carrier A -> Prop) -> Prop,
    (exists P, C P) -> (forall P, C P -> Q P) ->
    (forall P S, C P -> C S ->
      (forall x, P x -> S x) \/ (forall x, S x -> P x)) ->
    Q (fun x => exists P, C P /\ P x)).
  { intros C [G HG] HC Hchain.
    destruct (HC G HG) as [HGF [HFG HGI]]. split.
    - constructor.
      + exists G. split; [exact HG | exact (filter_top HGF)].
      + intros x y Hxy [P [HP HPx]]. exists P. split; [exact HP |].
        apply (filter_up (proj1 (HC P HP)) x y Hxy HPx).
      + intros x y [P [HP HPx]] [S [HS HSy]].
        destruct (Hchain P S HP HS) as [HPS | HSP].
        * exists S. split; [exact HS |].
          apply (filter_meet (proj1 (HC S HS))); [apply HPS; exact HPx | exact HSy].
        * exists P. split; [exact HP |].
          apply (filter_meet (proj1 (HC P HP))); [exact HPx | apply HSP; exact HSy].
    - split.
      + intros x Hx. exists G. split; [exact HG | apply HFG; exact Hx].
      + intros x [P [HP HPx]] HIx. exact (proj2 (proj2 (HC P HP)) x HPx HIx). }
  destruct (maximal_family Q Hinitial Hunions) as [G [[HG [HFG HGI]] HGmax]].
  assert (Hmax : filter_maximal_avoiding G I).
  { intros H HH Hcontains Havoids.
    apply (HGmax H); [| exact Hcontains]. split; [exact HH |].
    split; [intros x Hx; apply Hcontains, HFG, Hx | exact Havoids]. }
  exists {| pf_holds := G; pf_top := filter_top HG;
    pf_up := filter_up HG; pf_meet := filter_meet HG;
    pf_prime := maximal_disjoint_filter_prime G I HG HI HGI Hmax |}.
  split; [exact HFG |]. intros x HIx HGx. exact (HGI x HGx HIx).
Qed.





(** ** Consequences of extension

    Here we take extension as a premise. For instance, when [a] is not
    below [b], the principal filter above [a] is disjoint from the ideal
    below [b]. Extension then gives a prime filter that separates them.
    The implication and modal witnesses use the disjointness lemmas above
    in the same way. *)

Section ExtensionConsequences.

  Context {A : ck_algebra}.
  Variable extend_prime_filter : forall (F I : alg_carrier A -> Prop),
    alg_filter F -> alg_ideal I ->
    (forall a, F a -> I a -> False) ->
    exists p : prime_filter A,
      (forall a, F a -> pf_holds p a) /\
      (forall a, I a -> ~ pf_holds p a).

  Lemma separation_from_extension (a b : alg_carrier A) :
    ~ alg_le a b -> exists p : prime_filter A, pf_holds p a /\ ~ pf_holds p b.
  Proof.
    intro Hnot.
    assert (Hd : forall x, alg_le a x -> alg_le x b -> False).
    { intros x Hax Hxb. apply Hnot. eapply alg_le_trans; eassumption. }
    destruct (extend_prime_filter (fun x => alg_le a x) (fun x => alg_le x b)
      (principal_filter_is_filter a) (principal_ideal_is_ideal b) Hd)
      as [p [Hcontains Havoids]].
    exists p. split.
    - apply Hcontains, alg_le_refl.
    - apply Havoids, alg_le_refl.
  Qed.

  Lemma implication_witness_from_extension (p : prime_filter A) (a b : alg_carrier A) :
    ~ pf_holds p (alg_imp a b) ->
    exists q : prime_filter A,
      (forall c, pf_holds p c -> pf_holds q c) /\
      pf_holds q a /\ ~ pf_holds q b.
  Proof.
    intro Hnot.
    destruct (extend_prime_filter (adjoin_filter (pf_holds p) a)
      (fun x => alg_le x b)
      (adjoin_filter_is_filter _ _ (prime_filter_is_filter p))
      (principal_ideal_is_ideal b) (implication_adjoin_disjoint p a b Hnot))
      as [q [Hcontains Havoids]].
    exists q. split.
    - intros c Hc. apply Hcontains, adjoin_filter_contains. exact Hc.
    - split.
      + apply Hcontains, adjoin_filter_self, prime_filter_is_filter.
      + apply Havoids, alg_le_refl.
  Qed.

  Lemma box_witness_from_extension (p : prime_filter A) (a : alg_carrier A) :
    ~ pf_holds p (alg_box a) ->
    exists q : prime_filter A,
      (forall c, pf_holds p (alg_box c) -> pf_holds q c) /\ ~ pf_holds q a.
  Proof.
    intro Hnot.
    destruct (extend_prime_filter (fun x => pf_holds p (alg_box x))
      (fun x => alg_le x a) (box_preimage_filter p)
      (principal_ideal_is_ideal a) (box_preimage_disjoint p a Hnot))
      as [q [Hcontains Havoids]].
    exists q. split; [exact Hcontains | apply Havoids, alg_le_refl].
  Qed.

  Lemma diamond_witness_from_extension (p : prime_filter A) (a b : alg_carrier A) :
    pf_holds p (alg_diamond b) -> ~ pf_holds p (alg_diamond a) ->
    exists q : prime_filter A,
      (forall c, pf_holds p (alg_box c) -> pf_holds q c) /\
      pf_holds q b /\ ~ pf_holds q a.
  Proof.
    intros Hb Hnot.
    destruct (extend_prime_filter
      (adjoin_filter (fun x => pf_holds p (alg_box x)) b)
      (fun x => alg_le x a)
      (adjoin_filter_is_filter _ _ (box_preimage_filter p))
      (principal_ideal_is_ideal a) (diamond_adjoin_disjoint p a b Hb Hnot))
      as [q [Hcontains Havoids]].
    exists q. split.
    - intros c Hc. apply Hcontains, adjoin_filter_contains. exact Hc.
    - split.
      + apply Hcontains, adjoin_filter_self, box_preimage_filter.
      + apply Havoids, alg_le_refl.
  Qed.

End ExtensionConsequences.

(** ** Prime filter extension theorem

    Every filter [F] disjoint from an ideal [I] extends to a prime filter
    disjoint from [I]. In particular, the extension is proper since [I]
    contains the bottom element. Here [set_family_maximality] supplies
    the instance of Zorn's lemma needed by the construction. The four
    corollaries below use this theorem to discharge the extension premise. *)

Theorem prime_filter_extension {A : ck_algebra} (F I : alg_carrier A -> Prop) :
  alg_filter F -> alg_ideal I ->
  (forall a, F a -> I a -> False) ->
  exists p : prime_filter A,
    (forall a, F a -> pf_holds p a) /\
    (forall a, I a -> ~ pf_holds p a).
Proof.
  exact (@prime_filter_extension_from_maximality A
    (@set_family_maximality (alg_carrier A)) F I).
Qed.

Theorem prime_filter_separation {A : ck_algebra} (a b : alg_carrier A) :
  ~ alg_le a b -> exists p : prime_filter A, pf_holds p a /\ ~ pf_holds p b.
Proof.
  exact (@separation_from_extension A (@prime_filter_extension A) a b).
Qed.

Theorem prime_filter_implication_witness {A : ck_algebra}
    (p : prime_filter A) (a b : alg_carrier A) :
  ~ pf_holds p (alg_imp a b) ->
  exists q : prime_filter A,
    (forall c, pf_holds p c -> pf_holds q c) /\
    pf_holds q a /\ ~ pf_holds q b.
Proof.
  exact (@implication_witness_from_extension A (@prime_filter_extension A) p a b).
Qed.

Theorem box_prime_witness {A : ck_algebra}
    (p : prime_filter A) (a : alg_carrier A) :
  ~ pf_holds p (alg_box a) ->
  exists q : prime_filter A,
    (forall c, pf_holds p (alg_box c) -> pf_holds q c) /\ ~ pf_holds q a.
Proof.
  exact (@box_witness_from_extension A (@prime_filter_extension A) p a).
Qed.

Theorem diamond_prime_witness {A : ck_algebra}
    (p : prime_filter A) (a b : alg_carrier A) :
  pf_holds p (alg_diamond b) -> ~ pf_holds p (alg_diamond a) ->
  exists q : prime_filter A,
    (forall c, pf_holds p (alg_box c) -> pf_holds q c) /\
    pf_holds q b /\ ~ pf_holds q a.
Proof.
  exact (@diamond_witness_from_extension A (@prime_filter_extension A) p a b).
Qed.
