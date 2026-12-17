import Target
import QuotientRelations

open CayleyRelations

abbrev CayleyProofRow (n : ℕ) := Fin n × CayleyRelations.Vector n
abbrev CayleyPlaced (n : ℕ) := Fin 13 × CayleyRelations.Vector n

def bPrimeAdjacent (u v : Fin 13) : Prop :=
  (u, v) ∈ bPrimeEdges ∨ (v, u) ∈ bPrimeEdges

instance (u v : Fin 13) : Decidable (bPrimeAdjacent u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

structure CayleyConstraintModel {n : ℕ} (A : Type) [AddCommGroup A] where
  generators : Fin n → A
  steps : List (CayleyRelations.Vector n)
  connection : Set A
  point : Fin 13 → A
  zero_invalid : 0 ∉ connection
  injective : Function.Injective point
  induced : ∀ u v : Fin 13, u ≠ v →
    (bPrimeAdjacent u v ↔ point u - point v ∈ connection)
  step_spec : ∀ a : A, a ∈ connection ↔
    ∃ c ∈ steps, a = evaluate generators c
  step_injective : (steps.map (evaluate generators)).Nodup

def CayleyConstraintModel.Realizes {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    (basis : List (CayleyProofRow n)) (placed : List (CayleyPlaced n)) : Prop :=
  (∀ row ∈ basis, evaluate model.generators row.2 = 0) ∧
  ∀ vertex ∈ placed, model.point vertex.1 = evaluate model.generators vertex.2

theorem CayleyConstraintModel.place_after_edge {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    {basis : List (CayleyProofRow n)} {placed : List (CayleyPlaced n)}
    (realizes : model.Realizes basis placed) (parent : CayleyPlaced n)
    (parent_mem : parent ∈ placed) (vertex : Fin 13) (different : vertex ≠ parent.1)
    (edge : bPrimeAdjacent vertex parent.1) :
    ∃ step ∈ model.steps,
      model.Realizes basis ((vertex, parent.2 + step) :: placed) := by
  have inConnection := (model.induced vertex parent.1 different).mp edge
  obtain ⟨step, member, equation⟩ := (model.step_spec _).mp inConnection
  refine ⟨step, member, realizes.1, ?_⟩
  intro entry membership
  rcases List.mem_cons.mp membership with same | previously
  · rw [same]
    change model.point vertex = evaluate model.generators (parent.2 + step)
    rw [evaluate_add, ← realizes.2 parent parent_mem, ← equation]
    abel
  · exact realizes.2 entry previously

theorem CayleyConstraintModel.edge_relation {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    {basis : List (CayleyProofRow n)} {placed : List (CayleyPlaced n)}
    (realizes : model.Realizes basis placed) (a b : CayleyPlaced n)
    (a_mem : a ∈ placed) (b_mem : b ∈ placed) (different : a.1 ≠ b.1)
    (edge : bPrimeAdjacent a.1 b.1) :
    ∃ step ∈ model.steps, evaluate model.generators (a.2 - b.2 - step) = 0 := by
  have inConnection := (model.induced a.1 b.1 different).mp edge
  obtain ⟨step, member, equation⟩ := (model.step_spec _).mp inConnection
  refine ⟨step, member, ?_⟩
  rw [evaluate_sub, evaluate_sub, ← realizes.2 a a_mem, ← realizes.2 b b_mem,
    equation, sub_self]

theorem CayleyConstraintModel.reject_collision {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    {basis : List (CayleyProofRow n)} {placed : List (CayleyPlaced n)}
    (realizes : model.Realizes basis placed) (a b : CayleyPlaced n)
    (a_mem : a ∈ placed) (b_mem : b ∈ placed) (different : a.1 ≠ b.1)
    (collision : reduce basis (a.2 - b.2) = 0) : False := by
  have equation := evaluate_reduce model.generators basis realizes.1 (a.2 - b.2)
  rw [collision, evaluate_zero, evaluate_sub, ← realizes.2 a a_mem,
    ← realizes.2 b b_mem] at equation
  exact different (model.injective (sub_eq_zero.mp equation.symm))

theorem CayleyConstraintModel.reject_nonedge {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    {basis : List (CayleyProofRow n)} {placed : List (CayleyPlaced n)}
    (realizes : model.Realizes basis placed) (a b : CayleyPlaced n)
    (a_mem : a ∈ placed) (b_mem : b ∈ placed) (different : a.1 ≠ b.1)
    (nonedge : ¬ bPrimeAdjacent a.1 b.1) (step : CayleyRelations.Vector n)
    (step_mem : step ∈ model.steps)
    (collision : reduce basis (a.2 - b.2) = reduce basis step) : False := by
  apply nonedge
  apply (model.induced a.1 b.1 different).mpr
  apply (model.step_spec _).mpr
  refine ⟨step, step_mem, ?_⟩
  have same := congrArg (evaluate model.generators) collision
  rw [evaluate_reduce _ _ realizes.1, evaluate_reduce _ _ realizes.1,
    evaluate_sub, ← realizes.2 a a_mem, ← realizes.2 b b_mem] at same
  exact same
