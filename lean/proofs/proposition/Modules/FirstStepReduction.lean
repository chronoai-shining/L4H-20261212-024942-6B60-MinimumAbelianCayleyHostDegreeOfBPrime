import CayleyFrontier
import InvolutionObstruction
import OneInversePair

open CayleyRelations CayleySearch CayleyFrontier

def bPrimeWingRoot (pairs involutions : ℕ) : CayleyFrontier.State (pairs + involutions) :=
  ⟨involutionRows pairs involutions, [(1, 0)],
    [2, 3, 4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩

theorem initialWingRealizes {A : Type} [AddCommGroup A] (pairs involutions : ℕ)
    (model : CayleyConstraintModel (n := pairs + involutions) A)
    (anchor : model.point 1 = 0)
    (fixed : ∀ i : Fin (pairs + involutions), pairs ≤ i.val →
      (2 : ℤ) • model.generators i = 0) :
    Realizes model (bPrimeWingRoot pairs involutions) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ∀ row ∈ involutionRows pairs involutions, evaluate model.generators row.2 = 0
    intro row member
    obtain ⟨i, selected, same⟩ := List.mem_map.mp member
    rw [← same]
    change evaluate model.generators ((2 : ℤ) • unit i) = 0
    have chosen : pairs ≤ i.val := of_decide_eq_true (List.mem_filter.mp selected).2
    rw [evaluate_smul, evaluate_unit, fixed i chosen]
  · change ∀ point ∈ ([(1, 0)] : List (CayleyPlaced (pairs + involutions))),
      model.point point.1 = evaluate model.generators point.2
    intro point member
    rw [List.mem_singleton.mp member]
    exact anchor.trans (evaluate_zero model.generators).symm
  · change ([1, 2, 3, 4, 5, 0, 11, 10, 12, 8, 6, 7, 9] : List (Fin 13)).Nodup
    decide

theorem cayleySymmetricPartitionWithFirst {A : Type} [AddCommGroup A] [Finite A] [DecidableEq A]
    (connections : Finset A) (first : A) (symmetric : ∀ a ∈ connections, -a ∈ connections) :
    ∃ paired fixed : Finset A,
      connections = (paired ∪ paired.map (Equiv.neg A).toEmbedding) ∪ fixed ∧
      Disjoint paired (paired.map (Equiv.neg A).toEmbedding) ∧
      Disjoint (paired ∪ paired.map (Equiv.neg A).toEmbedding) fixed ∧
      (∀ a ∈ fixed, -a = a) ∧
      connections.card = 2 * paired.card + fixed.card ∧
      (first ∈ connections → (-first = first → first ∈ fixed) ∧
        (-first ≠ first → first ∈ paired)) := by
  classical
  let finite : Fintype A := Fintype.ofFinite A
  let original := Fintype.equivFin A
  let minimum : Fin (Fintype.card A) := ⟨0, Fintype.card_pos_iff.mpr ⟨first⟩⟩
  let order := original.trans (Equiv.swap (original first) minimum)
  have firstMinimal : order first = minimum := by
    simp [order, Equiv.swap_apply_left]
  let paired := connections.filter fun a => order a < order (-a)
  let fixed := connections.filter fun a => -a = a
  have reflected (a : A) : a ∈ paired.map (Equiv.neg A).toEmbedding ↔ -a ∈ paired := by
    constructor
    · intro membership
      obtain ⟨b, inPaired, equation⟩ := Finset.mem_map.mp membership
      change -b = a at equation
      simpa only [← equation, neg_neg] using inPaired
    · intro member
      exact Finset.mem_map.mpr ⟨-a, member, neg_neg a⟩
  have shape : connections = (paired ∪ paired.map (Equiv.neg A).toEmbedding) ∪ fixed := by
    ext a
    simp only [Finset.mem_union, reflected, paired, fixed, Finset.mem_filter, neg_neg]
    constructor
    · intro m
      rcases lt_trichotomy (order a) (order (-a)) with lower | equal | greater
      · exact Or.inl (Or.inl ⟨m, lower⟩)
      · exact Or.inr ⟨m, (order.injective equal).symm⟩
      · exact Or.inl (Or.inr ⟨symmetric a m, greater⟩)
    · rintro ((⟨m, _⟩ | ⟨m, _⟩) | ⟨m, _⟩)
      · exact m
      · simpa only [neg_neg] using symmetric (-a) m
      · exact m
  have pairDisjoint : Disjoint paired (paired.map (Equiv.neg A).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro a member reflectedMember
    have forward := (Finset.mem_filter.mp member).2
    have backward := (Finset.mem_filter.mp ((reflected a).mp reflectedMember)).2
    exact lt_asymm forward (by simpa only [neg_neg] using backward)
  have fixedDisjoint : Disjoint (paired ∪ paired.map (Equiv.neg A).toEmbedding) fixed := by
    rw [Finset.disjoint_left]
    intro a member inFixed
    have eq := (Finset.mem_filter.mp inFixed).2
    rw [Finset.mem_union, reflected] at member
    rcases member with inPaired | inPaired
    · have bad := (Finset.mem_filter.mp inPaired).2
      rw [eq] at bad
      exact (lt_irrefl _ bad)
    · have bad : order (-a) < order (-(-a)) := (Finset.mem_filter.mp inPaired).2
      rw [neg_neg, eq] at bad
      exact (lt_irrefl _ bad)
  refine ⟨paired, fixed, shape, pairDisjoint, fixedDisjoint,
    fun a h => (Finset.mem_filter.mp h).2, ?_, ?_⟩
  · rw [shape, Finset.card_union_of_disjoint fixedDisjoint,
      Finset.card_union_of_disjoint pairDisjoint, Finset.card_map]
    omega
  · intro firstMem
    refine ⟨fun self => Finset.mem_filter.mpr ⟨firstMem, self⟩, ?_⟩
    intro different
    apply Finset.mem_filter.mpr
    refine ⟨firstMem, ?_⟩
    have neq : order (-first) ≠ order first := fun same => different (order.injective same)
    rw [firstMinimal] at neq ⊢
    apply Fin.lt_def.mpr
    change 0 < (order (-first)).val
    by_contra! bound
    apply neq
    apply Fin.ext
    change (order (-first)).val = 0
    omega

noncomputable def cayleyEquivFirst {n : ℕ} {α : Type*} (e : Fin n ≃ α)
    (selected : Option α) : Fin n ≃ α :=
  if h : 0 < n then
    match selected with
    | none => e
    | some first => (Equiv.swap ⟨0, h⟩ (e.symm first)).trans e
  else e

theorem cayleyEquivFirst_apply {n : ℕ} {α : Type*} (e : Fin n ≃ α)
    (first : α) (h : 0 < n) :
    cayleyEquivFirst e (some first) ⟨0,h⟩ = first := by
  simp [cayleyEquivFirst, h, Equiv.swap_apply_left]

def bPrimeWingFromStep (p t : ℕ) (index : Fin (p+t)) : CayleyFrontier.State (p+t) :=
  ⟨involutionRows p t, [(2, unit index), (1, 0)], [3, 4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩

theorem initialWingStepRealizes {A : Type} [AddCommGroup A] (p t : ℕ)
    (model : CayleyConstraintModel (n := p + t) A) (index : Fin (p+t))
    (initial : Realizes model (bPrimeWingRoot p t))
    (firstStep : model.point 2 = model.generators index) :
    Realizes model (bPrimeWingFromStep p t index) := by
  refine ⟨⟨initial.1.1, ?_⟩, ?_⟩
  · intro vertex member
    rcases List.mem_cons.mp member with rfl | tail
    · simpa only [evaluate_unit] using firstStep
    · exact initial.1.2 vertex tail
  · change ([2, 1, 3, 4, 5, 0, 11, 10, 12, 8, 6, 7, 9] : List (Fin 13)).Nodup
    decide

theorem bPrimeNoSix_of_firstWingCertificates
    (excludePaired : ∀ (A : Type) [AddCommGroup A] (p t : ℕ),
      (p = 2 ∧ t = 2) ∨ (p = 3 ∧ t = 0) →
      ∀ (index : Fin (p+t)), index.val = 0 →
      ∀ (model : CayleyConstraintModel (n := p + t) A),
        model.steps = steps p t → ¬ Realizes model (bPrimeWingFromStep p t index))
    (excludeFixed : ∀ (A : Type) [AddCommGroup A] (p t : ℕ),
      p = 2 ∧ t = 2 →
      ∀ (index : Fin (p+t)), index.val = p →
      ∀ (model : CayleyConstraintModel (n := p + t) A),
        model.steps = steps p t → ¬ Realizes model (bPrimeWingFromStep p t index)) :
    ¬ bPrimeHasHostOfDegree 6 := by
  intro host
  classical
  obtain ⟨A, group, finite, S, label, nonzero, symmetric, size, injective, induced⟩ := host
  let : AddCommGroup A := group
  let : Finite A := finite
  let connections := (Set.toFinite S).toFinset
  have connectionMembership (a : A) : a ∈ connections ↔ a ∈ S := by simp [connections]
  have symmetric' (a : A) (h : a ∈ connections) : -a ∈ connections :=
    (connectionMembership (-a)).mpr (symmetric a ((connectionMembership a).mp h))
  let first := label 2 - label 1
  have firstMem : first ∈ connections := (connectionMembership first).mpr
    ((induced 2 1 (by decide)).mp (by decide))
  obtain ⟨paired, fixed, shape, pairDisjoint, fixedDisjoint, fixedSym, card, firstSeen⟩ :=
    cayleySymmetricPartitionWithFirst connections first symmetric'
  obtain ⟨firstFixed, firstPaired⟩ := firstSeen firstMem
  let p := paired.card
  let t := fixed.card
  let ePair : Fin p ≃ ↥paired := (Fintype.equivFinOfCardEq (Fintype.card_coe paired)).symm
  let eFixed : Fin t ≃ ↥fixed := (Fintype.equivFinOfCardEq (Fintype.card_coe fixed)).symm
  let ep := cayleyEquivFirst ePair (if h : first ∈ paired then some ⟨first,h⟩ else none)
  let et := cayleyEquivFirst eFixed (if h : first ∈ fixed then some ⟨first,h⟩ else none)
  let positive (i : Fin p) : A := ep i
  let involutive (i : Fin t) : A := et i
  let generators : Fin (p + t) → A := Fin.addCases positive involutive
  let plus := List.ofFn positive
  let self := List.ofFn involutive
  let minus := plus.map (fun a => -a)
  have plus_mem (a : A) : a ∈ plus ↔ a ∈ paired := by
    change a ∈ List.ofFn positive ↔ _
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact (ep i).property
    · intro member
      exact ⟨ep.symm ⟨a, member⟩, congrArg Subtype.val (ep.apply_symm_apply ⟨a, member⟩)⟩
  have self_mem (a : A) : a ∈ self ↔ a ∈ fixed := by
    change a ∈ List.ofFn involutive ↔ _
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact (et i).property
    · intro member
      exact ⟨et.symm ⟨a, member⟩, congrArg Subtype.val (et.apply_symm_apply ⟨a, member⟩)⟩
  have minus_mem (a : A) : a ∈ minus ↔ a ∈ paired.map (Equiv.neg A).toEmbedding := by
    change a ∈ plus.map (fun x => -x) ↔ _
    rw [List.mem_map, Finset.mem_map]
    exact exists_congr fun x => and_congr (plus_mem x) Iff.rfl
  have duplicateFree : (plus ++ self ++ minus).Nodup := by
    have plusUnique : plus.Nodup := List.nodup_ofFn.mpr fun i j h =>
      ep.injective (Subtype.ext h)
    have selfUnique : self.Nodup := List.nodup_ofFn.mpr fun i j h =>
      et.injective (Subtype.ext h)
    have minusUnique : minus.Nodup := plusUnique.map neg_injective
    refine (plusUnique.append selfUnique ?_).append minusUnique ?_
    · intro a pMem tMem
      exact (Finset.disjoint_left.mp fixedDisjoint)
        (Finset.mem_union_left _ ((plus_mem a).mp pMem)) ((self_mem a).mp tMem)
    · intro a before after
      have reflected := (minus_mem a).mp after
      rcases List.mem_append.mp before with pMem | tMem
      · exact (Finset.disjoint_left.mp pairDisjoint) ((plus_mem a).mp pMem) reflected
      · exact (Finset.disjoint_left.mp fixedDisjoint) (Finset.mem_union_right _ reflected)
          ((self_mem a).mp tMem)
  have evaluated :
      (CayleySearch.steps p t).map (CayleyRelations.evaluate generators) = plus ++ self ++ minus := by
    rw [CayleySearch.evaluate_steps]
    have left (i : Fin p) : generators (i.castLE (Nat.le_add_right p t)) = positive i :=
      Fin.addCases_left i
    have right (i : Fin t) : generators (i.natAdd p) = involutive i := Fin.addCases_right i
    simp only [left, right, plus, self, minus, List.map_ofFn, Function.comp_def]
  let model : CayleyConstraintModel (n := p + t) A :=
    { generators := generators
      steps := CayleySearch.steps p t
      connection := S
      point := fun v => label v - label 1
      zero_invalid := nonzero
      injective := fun u v equality => injective (sub_left_injective equality)
      induced := fun u v different => by
        rw [show (label u - label 1) - (label v - label 1) = label u - label v by abel]
        exact induced u v different
      step_spec := fun a => by
        have membership : a ∈ plus ++ self ++ minus ↔
            a ∈ (paired ∪ paired.map (Equiv.neg A).toEmbedding) ∪ fixed := by
          simp only [List.mem_append, Finset.mem_union, plus_mem, minus_mem, self_mem]
          tauto
        rw [← connectionMembership a, shape, ← membership, ← evaluated, List.mem_map]
        exact exists_congr fun x => and_congr Iff.rfl eq_comm
      step_injective := by rw [evaluated]; exact duplicateFree }
  have pSize : 2 * p + t = 6 := by
    have setSize : connections.card = 6 := by
      rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
      simpa [connections] using size
    exact card.symm.trans setSize
  have fixedGenerators (i : Fin (p+t)) (bound : p ≤ i.val) :
      (2 : ℤ) • model.generators i = 0 := by
    let j : Fin t := ⟨i.val - p, by omega⟩
    have equals : i = j.natAdd p := by
      apply Fin.ext
      change i.val = p + (i.val - p)
      omega
    rw [equals]
    change (2 : ℤ) • generators (j.natAdd p) = 0
    have fixedGroup := fixedSym (involutive j) (et j).property
    rw [show generators (j.natAdd p) = involutive j from Fin.addCases_right j]
    rw [two_zsmul]
    nth_rw 1 [← fixedGroup]
    exact neg_add_cancel _
  have realized := initialWingRealizes p t model (sub_self _) fixedGenerators
  have solveFirst (allowed : (p = 2 ∧ t = 2) ∨ (p = 3 ∧ t = 0)) : False := by
    by_cases self : -first = first
    · have member := firstFixed self
      have tPos : 0 < t := Finset.card_pos.mpr ⟨first, member⟩
      have onlyTwo : p = 2 ∧ t = 2 := by
        rcases allowed with h | h
        · exact h
        · omega
      let index := (⟨0, tPos⟩ : Fin t).natAdd p
      have atIndex : model.generators index = first := by
        change generators (Fin.natAdd p ⟨0,tPos⟩) = first
        rw [show generators (Fin.natAdd p ⟨0,tPos⟩) = involutive ⟨0,tPos⟩ from Fin.addCases_right _]
        change (et ⟨0,tPos⟩ : A) = first
        have same : et ⟨0,tPos⟩ = ⟨first,member⟩ := by
          simp only [et, dite_eq_left member]
          exact cayleyEquivFirst_apply eFixed _ tPos
        exact congrArg Subtype.val same
      exact excludeFixed A p t onlyTwo index rfl model rfl
        (initialWingStepRealizes p t model index realized atIndex.symm)
    · have member := firstPaired self
      have pPos : 0 < p := Finset.card_pos.mpr ⟨first,member⟩
      let index := (⟨0,pPos⟩ : Fin p).castLE (Nat.le_add_right p t)
      have atIndex : model.generators index = first := by
        change generators ((⟨0,pPos⟩ : Fin p).castLE (Nat.le_add_right p t)) = first
        rw [show generators ((⟨0,pPos⟩ : Fin p).castLE (Nat.le_add_right p t)) = positive ⟨0,pPos⟩ from Fin.addCases_left _]
        change (ep ⟨0,pPos⟩ : A) = first
        have same : ep ⟨0,pPos⟩ = ⟨first,member⟩ := by
          simp only [ep, dite_eq_left member]
          exact cayleyEquivFirst_apply ePair _ pPos
        exact congrArg Subtype.val same
      exact excludePaired A p t allowed index rfl model rfl
        (initialWingStepRealizes p t model index realized atIndex.symm)
  have profile : (p = 0 ∧ t = 6) ∨ (p = 1 ∧ t = 4) ∨ (p = 2 ∧ t = 2) ∨
      (p = 3 ∧ t = 0) := by omega
  rcases profile with ⟨pZero, _⟩ | ⟨pOne, _⟩ | two | three
  · apply bPrime_no_all_involutions S label nonzero size injective _ induced
    have pairedEmpty : paired = ∅ := Finset.card_eq_zero.mp pZero
    intro a aStep
    apply fixedSym
    have member := (connectionMembership a).mpr aStep
    simpa only [shape, pairedEmpty, Finset.map_empty, Finset.empty_union] using member
  · obtain ⟨g, pairedSingleton⟩ := Finset.card_eq_one.mp pOne
    have gInPair : g ∈ paired := by simp [pairedSingleton]
    have negInPair : -g ∈ paired.map (Equiv.neg A).toEmbedding :=
      Finset.mem_map.mpr ⟨g, gInPair, rfl⟩
    have gIn : g ∈ S := (connectionMembership g).mp (shape.symm ▸
      Finset.mem_union_left fixed (Finset.mem_union_left _ gInPair))
    have negGIn : -g ∈ S := (connectionMembership (-g)).mp (shape.symm ▸
      Finset.mem_union_left fixed (Finset.mem_union_right _ negInPair))
    have gNot : g + g ≠ 0 := by
      intro eq
      have self : -g = g := neg_eq_iff_add_eq_zero.mpr eq
      apply (Finset.disjoint_left.mp pairDisjoint gInPair)
      exact self ▸ negInPair
    apply bPrime_no_one_inverse_pair S label g nonzero size injective gIn negGIn gNot _ induced
    intro a aStep nonSelf
    have member := (connectionMembership a).mpr aStep
    rw [shape] at member
    rcases Finset.mem_union.mp member with pairedEither | inFixed
    · rcases Finset.mem_union.mp pairedEither with inPaired | negative
      · exact Or.inl (by simpa [pairedSingleton] using inPaired)
      · obtain ⟨b, bMem, eq⟩ := Finset.mem_map.mp negative
        have bIsG : b = g := by simpa [pairedSingleton] using bMem
        change -b = a at eq
        exact Or.inr (by simpa only [bIsG] using eq.symm)
    · exact (nonSelf (neg_eq_iff_add_eq_zero.mp (fixedSym a inFixed))).elim
  · exact solveFirst (Or.inl two)
  · exact solveFirst (Or.inr three)
