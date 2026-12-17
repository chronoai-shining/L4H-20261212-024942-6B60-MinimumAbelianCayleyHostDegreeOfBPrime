import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

def bPrimeDegreeSevenConnections : Finset (ZMod 34) := {1, 33, 2, 32, 4, 30, 17}

def bPrimeDegreeSevenLabels : Fin 13 → ZMod 34 :=
  ![0, 5, 7, 3, 6, 2, 27, 25, 29, 26, 30, 17, 18]

theorem bPrimeDegreeSeven : bPrimeHasHostOfDegree 7 := by
  refine ⟨ZMod 34, inferInstance, inferInstance, bPrimeDegreeSevenConnections,
    bPrimeDegreeSevenLabels, ?_, ?_, ?_, ?_, ?_⟩
  · change (0 : ZMod 34) ∉ bPrimeDegreeSevenConnections
    decide
  · change ∀ s : ZMod 34, s ∈ bPrimeDegreeSevenConnections → -s ∈ bPrimeDegreeSevenConnections
    decide
  · rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  · change ∀ u v : Fin 13, bPrimeDegreeSevenLabels u = bPrimeDegreeSevenLabels v → u = v
    decide
  · change ∀ u v : Fin 13, u ≠ v →
      (((u, v) ∈ bPrimeEdges ∨ (v, u) ∈ bPrimeEdges) ↔
        bPrimeDegreeSevenLabels u - bPrimeDegreeSevenLabels v ∈ bPrimeDegreeSevenConnections)
    decide
