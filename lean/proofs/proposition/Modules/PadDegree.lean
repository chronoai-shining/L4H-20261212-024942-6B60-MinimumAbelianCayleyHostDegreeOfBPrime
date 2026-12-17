import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

theorem bPrimeDegreeSix_of_le {degree : ℕ} (bound : degree ≤ 6)
    (host : bPrimeHasHostOfDegree degree) : bPrimeHasHostOfDegree 6 := by
  classical
  obtain ⟨A, group, finite, S, label, nonzero, symmetric, size, injective, induced⟩ := host
  let : AddCommGroup A := group
  let : Finite A := finite
  let : Fintype A := Fintype.ofFinite A
  let k := 6 - degree
  let V := Fin k → ZMod 2
  let base : A ↪ A × V := ⟨fun a => (a, 0), fun _ _ h => congrArg Prod.fst h⟩
  let unitVec (i : Fin k) : V := Pi.single i 1
  let extra : Fin k ↪ A × V :=
    ⟨fun i => (0, unitVec i), by
      intro i j h
      by_contra different
      have coordinate := congrArg (fun p : A × V => p.2 i) h
      change unitVec i i = unitVec j i at coordinate
      simp [unitVec, Pi.single_eq_of_ne different] at coordinate⟩
  let old : Finset (A × V) := (Set.toFinite S).toFinset.map base
  let new : Finset (A × V) := Finset.univ.map extra
  have base_mem (a : A) : (a, (0 : V)) ∈ old ↔ a ∈ S := by
    constructor
    · intro membership
      obtain ⟨b, inside, image⟩ := Finset.mem_map.mp membership
      have h : b = a := congrArg Prod.fst image
      subst b
      simpa using inside
    · intro membership
      exact Finset.mem_map.mpr ⟨a, by simpa using membership, rfl⟩
  have extra_nonzero (i : Fin k) : (extra i).2 ≠ 0 := by
    intro h
    have coordinate := congrFun h i
    change unitVec i i = 0 at coordinate
    simp [unitVec] at coordinate
  have disjoint : Disjoint old new := by
    rw [Finset.disjoint_left]
    intro p inOld inNew
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp inOld
    obtain ⟨i, _, identity⟩ := Finset.mem_map.mp inNew
    exact extra_nonzero i (congrArg Prod.snd identity)
  have extra_neg (i : Fin k) : -(extra i) = extra i := by
    apply Prod.ext
    · change -(0 : A) = 0
      exact neg_zero
    · funext j
      by_cases h : j = i
      · subst j
        change -(unitVec i i) = unitVec i i
        simp only [unitVec, Pi.single_eq_same]
        decide
      · change -(unitVec i j) = unitVec i j
        simp [unitVec, Pi.single_eq_of_ne h]
  have old_card : old.card = degree := by
    simpa [old, ← Nat.card_coe_set_eq] using size
  have new_card : new.card = k := by simp [new]
  have base_union (a : A) : (a, (0 : V)) ∈ old ∪ new ↔ a ∈ S := by
    rw [Finset.mem_union, base_mem]
    constructor
    · rintro (inOld | inNew)
      · exact inOld
      · obtain ⟨i, _, identity⟩ := Finset.mem_map.mp inNew
        exact (extra_nonzero i (congrArg Prod.snd identity)).elim
    · exact Or.inl
  refine ⟨A × V, inferInstance, inferInstance, (old ∪ new : Finset (A × V)),
    fun v => (label v, 0), ?_, ?_, ?_, ?_, ?_⟩
  · change (0, (0 : V)) ∉ old ∪ new
    exact fun h => nonzero ((base_union 0).mp h)
  · intro s member
    change s ∈ old ∪ new at member
    change -s ∈ old ∪ new
    rcases Finset.mem_union.mp member with fromOld | fromNew
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp fromOld
      have inS : a ∈ S := by simpa using ha
      change (-a, -(0 : V)) ∈ old ∪ new
      rw [neg_zero]
      exact (base_union (-a)).mpr (symmetric a inS)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp fromNew
      rw [extra_neg i]
      exact Finset.mem_union_right old fromNew
  · rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint disjoint,
      old_card, new_card]
    omega
  · intro u v equal
    exact injective (congrArg Prod.fst equal)
  · intro u v different
    change (_ ↔ (label u - label v, (0 : V)) ∈ old ∪ new)
    rw [base_union]
    exact induced u v different
