import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

def bPrimeRel (u v : Fin 13) : Prop :=
  (u, v) ∈ bPrimeEdges ∨ (v, u) ∈ bPrimeEdges

private instance (u v : Fin 13) : Decidable (bPrimeRel u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A subgroup containing all steps also contains all translated labels and
the five external neighbors of the leaf. -/
theorem bPrimeComponentOrder {A : Type} [AddCommGroup A] [Finite A]
    (H : AddSubgroup A) (S : Set A) (label : Fin 13 → A)
    (steps : S ⊆ H) (zeroOutside : 0 ∉ S) (size : Nat.card S = 6) (injective : Function.Injective label)
    (induced : ∀ u v : Fin 13, u ≠ v → (bPrimeRel u v ↔ label u - label v ∈ S)) :
    18 ≤ Nat.card H := by
  classical
  let p (v : Fin 13) := label v - label 0
  have difference (u v : Fin 13) : p u - p v = label u - label v := by dsimp [p]; abel
  have pinj : Function.Injective p := fun u v h => injective (sub_left_injective h)
  have connect (u v : Fin 13) (different : u ≠ v) (edge : bPrimeRel u v) (hp : p v ∈ H) :
      p u ∈ H := by
    have delta : p u - p v ∈ H := by rw [difference]; exact steps ((induced _ _ different).mp edge)
    simpa only [sub_add_cancel] using H.add_mem delta hp
  have at0 : p 0 ∈ H := by simp [p]
  have at5 := connect 5 0 (by decide) (by decide) at0
  have at3 := connect 3 5 (by decide) (by decide) at5
  have at1 := connect 1 3 (by decide) (by decide) at3
  have at2 := connect 2 3 (by decide) (by decide) at3
  have at4 := connect 4 5 (by decide) (by decide) at5
  have at10 := connect 10 0 (by decide) (by decide) at0
  have at8 := connect 8 10 (by decide) (by decide) at10
  have at6 := connect 6 8 (by decide) (by decide) at8
  have at7 := connect 7 8 (by decide) (by decide) at8
  have at9 := connect 9 10 (by decide) (by decide) at10
  have at11 := connect 11 0 (by decide) (by decide) at0
  have at12 := connect 12 11 (by decide) (by decide) at11
  have allIn (v : Fin 13) : p v ∈ H := by fin_cases v <;> assumption
  let e : Fin 13 ↪ A := ⟨p, pinj⟩
  let vertices := Finset.univ.map e
  let conn := (Set.toFinite S).toFinset
  have stepMem (a : A) : a ∈ conn ↔ a ∈ S := Set.Finite.mem_toFinset _
  let towardLeaf := p 11 - p 12
  have towardLeafMem : towardLeaf ∈ conn := by
    rw [stepMem]
    change p 11 - p 12 ∈ S
    rw [difference]
    exact (induced 11 12 (by decide)).mp (by decide)
  let addLeaf : A ↪ A := ⟨fun s => s + p 12, fun _ _ => add_right_cancel⟩
  let outside := (conn.erase towardLeaf).map addLeaf
  have degree : conn.card = 6 := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    simpa [conn] using size
  have verticesCard : vertices.card = 13 := by simp [vertices]
  have outsideCard : outside.card = 5 := by
    change ((conn.erase towardLeaf).map addLeaf).card = 5
    rw [Finset.card_map, Finset.card_erase_of_mem towardLeafMem, degree]
  have disjoint : Disjoint vertices outside := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨v, _, same⟩ := Finset.mem_map.mp ha
    obtain ⟨s, hs, image⟩ := Finset.mem_map.mp hb
    have eq : p v = s + p 12 := same.trans image.symm
    have different : v ≠ 12 := by
      intro h
      subst v
      have zero : s = 0 := add_right_cancel (eq.symm.trans (zero_add _).symm)
      rcases Finset.mem_erase.mp hs with ⟨_, belongs⟩
      have inside := (stepMem s).mp belongs
      subst s
      exact zeroOutside inside
    have stepeq : s = p v - p 12 := by rw [eq, add_sub_cancel_right]
    have edge : bPrimeRel v 12 := (induced v 12 different).mpr (by
      rw [← difference, ← stepeq]
      exact (stepMem s).mp (Finset.mem_of_mem_erase hs))
    have test : ∀ v : Fin 13, bPrimeRel v 12 → v = 11 := by decide
    have onlyNeighbor := test v edge
    subst v
    exact (Finset.mem_erase.mp hs).1 stepeq
  let points := vertices ∪ outside
  have inside (a : A) (ha : a ∈ points) : a ∈ H := by
    rcases Finset.mem_union.mp ha with old | new
    · obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp old
      exact allIn v
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp new
      exact H.add_mem (steps ((stepMem s).mp (Finset.mem_of_mem_erase hs))) at12
  let f : points ↪ H := ⟨fun a => ⟨a.val, inside a.val a.property⟩,
    fun a b h => Subtype.ext (congrArg (fun x : H => (x : A)) h)⟩
  have card := Nat.card_le_card_of_injective f f.injective
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at card
  change (vertices ∪ outside).card ≤ Nat.card H at card
  rwa [Finset.card_union_of_disjoint disjoint, verticesCard, outsideCard] at card
