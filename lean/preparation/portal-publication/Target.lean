import Mathlib.Algebra.Group.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-- The edges of B prime, with one orientation per edge.
    Vertex 0 is z. Vertices 1 through 5 are a₁, b₁, c₁, d₁, s₁.
    Vertices 6 through 10 are a₂, b₂, c₂, d₂, s₂. Vertices 11 and 12 are ℓ₁ and ℓ₂. -/
def bPrimeEdges : List (Fin 13 × Fin 13) :=
  [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (4, 5),
   (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 10), (9, 10),
   (0, 5), (0, 10), (0, 11), (11, 12)]

/-- The connection set and induced labelling over a given additive abelian group. -/
def bPrimeHasHostOfDegreeOver (A : Type) [AddCommGroup A] (degree : ℕ) : Prop :=
  ∃ (S : Set A) (label : Fin 13 → A),
    0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ Nat.card S = degree ∧
    Function.Injective label ∧
    ∀ u v : Fin 13, u ≠ v →
      (((u, v) ∈ bPrimeEdges ∨ (v, u) ∈ bPrimeEdges) ↔ label u - label v ∈ S)

/-- Feasibility at the specified degree over finite additive abelian groups of any order. -/
def bPrimeHasHostOfDegree (degree : ℕ) : Prop :=
  ∃ (A : Type) (group : AddCommGroup A) (_ : Finite A),
    @bPrimeHasHostOfDegreeOver A group degree

/-- Problem 1 for B prime. The minimum is attained and bounds every feasible degree. -/
def wishpool_target_prop : Prop :=
  ∃ degree : ℕ,
    (degree = 6 ∨ degree = 7 ∨ degree = 8) ∧
    bPrimeHasHostOfDegree degree ∧
    ∀ otherDegree : ℕ, bPrimeHasHostOfDegree otherDegree → degree ≤ otherDegree
