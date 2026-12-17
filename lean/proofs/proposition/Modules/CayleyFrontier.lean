import CayleySearch

open CayleyRelations CayleySearch

structure CayleyFrontier.State (n : ℕ) where
  rows : List (CayleyProofRow n)
  placed : List (CayleyPlaced n)
  remaining : List (Fin 13)

def CayleyFrontier.Realizes {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A) (state : State n) : Prop :=
  model.Realizes state.rows state.placed ∧
    (state.placed.map Prod.fst ++ state.remaining).Nodup

def CayleyFrontier.refined {n : ℕ}
    (state : State n) (left right : CayleyPlaced n) (step : CayleyRelations.Vector n) : State n :=
  let nextRows := basis (List.finRange n) ((left.2 - right.2 - step) :: state.rows.map Prod.snd)
  ⟨nextRows, state.placed.map fun (v, word) => (v, reduce nextRows word), state.remaining⟩

def CayleyFrontier.extended {n : ℕ} (state : State n)
    (vertex : Fin 13) (later : List (Fin 13)) (parent : CayleyPlaced n)
    (step : CayleyRelations.Vector n) : State n :=
  ⟨state.rows, (vertex, reduce state.rows (parent.2 + step)) :: state.placed, later⟩

def CayleyFrontier.children {n : ℕ} (steps : List (CayleyRelations.Vector n))
    (state : State n) : List (State n) :=
  if stepConflict steps state.rows then []
  else match checkPlaced steps state.rows state.placed with
    | .clash => []
    | .missingEdge left right => steps.map (refined state left right)
    | .clear =>
      match state.remaining with
      | [] => [state]
      | vertex :: later =>
        match state.placed.reverse.find? (fun site => decide (bPrimeAdjacent vertex site.1)) with
        | none => [state]
        | some parent => steps.map (extended state vertex later parent)

theorem CayleyFrontier.refined_realizes {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A) {state : State n} (actual : Realizes model state)
    {left right : CayleyPlaced n} :
    (left, right) ∈ distinctPairs state.placed → bPrimeAdjacent left.1 right.1 →
    ∃ step ∈ model.steps, Realizes model (refined state left right step) := by
  intro membership edge
  have hasLabels := distinctPairs_members membership
  have different := distinctPairs_ne Prod.fst actual.2.of_append_left membership
  obtain ⟨step, stepMem, vanishing⟩ :=
    model.edge_relation actual.1 left right hasLabels.1 hasLabels.2 different edge
  refine ⟨step, stepMem, normalize_realizes model actual.1 ?_, ?_⟩
  · apply basis_sound
    intro row rowMem
    rcases List.mem_cons.mp rowMem with same | previous
    · rwa [same]
    · obtain ⟨pair, pairMem, same⟩ := List.mem_map.mp previous
      rw [← same]
      exact actual.1.1 pair pairMem
  · simpa only [refined, List.map_map, Function.comp_def] using actual.2

theorem CayleyFrontier.extended_realizes {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A) {state : State n} (actual : Realizes model state)
    {vertex : Fin 13} {later : List (Fin 13)} {parent : CayleyPlaced n}
    (next : state.remaining = vertex :: later)
    (parentMem : parent ∈ state.placed) (edge : bPrimeAdjacent vertex parent.1) :
    ∃ step ∈ model.steps, Realizes model (extended state vertex later parent step) := by
  have front : (vertex :: (state.placed.map Prod.fst ++ later)).Nodup :=
    List.nodup_middle.mp (next ▸ actual.2)
  have different : vertex ≠ parent.1 := by
    intro same
    apply (List.nodup_cons.mp front).1
    exact List.mem_append_left _ (same ▸ List.mem_map_of_mem parentMem)
  obtain ⟨step, stepMem, realized⟩ :=
    model.place_after_edge actual.1 parent parentMem vertex different edge
  refine ⟨step, stepMem, ⟨realized.1, ?_⟩, front⟩
  intro entry membership
  rcases List.mem_cons.mp membership with same | previous
  · rw [same]
    change model.point vertex = evaluate model.generators (reduce state.rows (parent.2 + step))
    rw [evaluate_reduce _ _ actual.1.1]
    exact realized.2 (vertex, parent.2 + step) (by simp)
  · exact actual.1.2 entry previous

theorem CayleyFrontier.children_realizes {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A) {state : State n} (actual : Realizes model state) :
    ∃ child ∈ children model.steps state, Realizes model child := by
  unfold children
  split
  · rename_i conflict
    exact (stepConflict_invalid model actual.1 conflict).elim
  · cases observed : checkPlaced model.steps state.rows state.placed with
    | clash => exact (placedClash_invalid model actual.1 actual.2.of_append_left observed).elim
    | missingEdge left right =>
      have needed := missingEdge_valid model.steps state.rows state.placed observed
      obtain ⟨step, stepMem, possible⟩ := refined_realizes model actual needed.1 needed.2
      exact ⟨_, List.mem_map_of_mem stepMem, possible⟩
    | clear =>
      cases next : state.remaining with
      | nil => exact ⟨state, by simp, actual⟩
      | cons vertex later =>
        cases found : state.placed.reverse.find? (fun site => decide (bPrimeAdjacent vertex site.1)) with
        | none => simp only [found]; exact ⟨state, by simp, actual⟩
        | some parent =>
          simp only [found]
          have parentMem := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
          have selected : decide (bPrimeAdjacent vertex parent.1) = true :=
            List.find?_some (p := fun site : CayleyPlaced n => decide (bPrimeAdjacent vertex site.1)) found
          have edge := of_decide_eq_true selected
          obtain ⟨step, stepMem, possible⟩ := extended_realizes model actual next parentMem edge
          exact ⟨_, List.mem_map_of_mem stepMem, possible⟩

def CayleyFrontier.possible {n : ℕ} (steps : List (CayleyRelations.Vector n)) (state : State n) :
    Bool :=
  !stepConflict steps state.rows &&
    match checkPlaced steps state.rows state.placed with
    | .clash => false
    | _ => true

theorem CayleyFrontier.possible_of_realizes {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A) {state : State n} (actual : Realizes model state) :
    possible model.steps state = true := by
  have stepsOkay : stepConflict model.steps state.rows = false := by
    cases eq : stepConflict model.steps state.rows
    · rfl
    · exact (stepConflict_invalid model actual.1 eq).elim
  unfold possible
  rw [stepsOkay]
  cases eq : checkPlaced model.steps state.rows state.placed
  · exact (placedClash_invalid model actual.1 actual.2.of_append_left eq).elim
  · rfl
  · rfl

def CayleyFrontier.frontier {n : ℕ} (steps : List (CayleyRelations.Vector n)) :
    ℕ → State n → List (State n)
  | 0, state => if possible steps state then [state] else []
  | fuel + 1, state => (children steps state).flatMap (frontier steps fuel)

theorem CayleyFrontier.frontier_realizes {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A) (fuel : ℕ) {state : State n}
    (actual : Realizes model state) :
    ∃ child ∈ frontier model.steps fuel state, Realizes model child := by
  induction fuel generalizing state with
  | zero => exact ⟨state, by simp [frontier, possible_of_realizes model actual], actual⟩
  | succ fuel ih =>
    obtain ⟨child, childMem, childActual⟩ := children_realizes model actual
    obtain ⟨leaf, leafMem, leafActual⟩ := ih childActual
    exact ⟨leaf, List.mem_flatMap.mpr ⟨child, childMem, leafMem⟩, leafActual⟩

theorem CayleyFrontier.refute_frontier {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    {steps : List (CayleyRelations.Vector n)} (stepList : model.steps = steps)
    (fuel : ℕ) (state : State n) (leaves : List (State n))
    (computed : frontier steps fuel state = leaves)
    (closed : ∀ leaf ∈ leaves, ¬ Realizes model leaf) :
    ¬ Realizes model state := by
  intro actual
  obtain ⟨leaf, member, realized⟩ := frontier_realizes model fuel actual
  rw [stepList, computed] at member
  exact closed leaf member realized
