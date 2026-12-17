import CayleyConstraints

open CayleyRelations

def CayleySearch.same {n : ℕ} (a b : CayleyRelations.Vector n) : Bool :=
  (List.finRange n).all fun i => a i == b i

theorem CayleySearch.same_iff {n : ℕ} (a b : CayleyRelations.Vector n) :
    same a b = true ↔ a = b := by
  constructor
  · intro h
    apply CayleyRelations.ext
    simpa [same] using h
  · rintro rfl
    simp [same]

def CayleySearch.checkStep {n : ℕ} (steps : List (CayleyRelations.Vector n))
    (word : CayleyRelations.Vector n) : Bool :=
  steps.any (same word)

theorem CayleySearch.checkStep_iff {n : ℕ} (steps : List (CayleyRelations.Vector n))
    (word : CayleyRelations.Vector n) :
    checkStep steps word = true ↔ word ∈ steps := by
  rw [checkStep, List.any_eq_true]
  constructor
  · rintro ⟨step, member, sameStep⟩
    rwa [(same_iff word step).mp sameStep]
  · intro member
    exact ⟨word, member, (same_iff word word).mpr rfl⟩

def CayleySearch.distinctPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ distinctPairs xs

theorem CayleySearch.distinctPairs_members {α : Type*} {a b : α} {xs : List α}
    (membership : (a, b) ∈ distinctPairs xs) : a ∈ xs ∧ b ∈ xs := by
  induction xs with
  | nil => simp [distinctPairs] at membership
  | cons x xs ih =>
    rw [distinctPairs, List.mem_append, List.mem_map] at membership
    rcases membership with ⟨y, hy, equality⟩ | tail
    · cases equality
      exact ⟨by simp, List.mem_cons_of_mem _ hy⟩
    · exact ⟨List.mem_cons_of_mem _ (ih tail).1, List.mem_cons_of_mem _ (ih tail).2⟩

theorem CayleySearch.distinctPairs_ne {α β : Type*} {a b : α} {xs : List α} (f : α → β)
    (unique : (xs.map f).Nodup)
    (membership : (a, b) ∈ distinctPairs xs) : f a ≠ f b := by
  induction xs with
  | nil => simp [distinctPairs] at membership
  | cons x xs ih =>
    rw [distinctPairs, List.mem_append, List.mem_map] at membership
    rcases List.nodup_cons.mp unique with ⟨firstDistinct, tailNodup⟩
    rcases membership with ⟨y, hy, equality⟩ | tail
    · cases equality
      intro equals
      exact firstDistinct (equals ▸ List.mem_map_of_mem hy)
    · exact ih tailNodup tail

inductive CayleySearch.Check (n : ℕ)
  | clash
  | missingEdge (left right : CayleyPlaced n)
  | clear

def CayleySearch.checkPlaced {n : ℕ} (steps : List (CayleyRelations.Vector n))
    (rows : List (CayleyProofRow n)) (placed : List (CayleyPlaced n)) : Check n :=
  let reducedSteps := steps.map (reduce rows)
  let pairs := distinctPairs placed
  if pairs.any (fun (left, right) =>
      let difference := reduce rows (left.2 - right.2)
      same difference 0 || (!(decide (bPrimeAdjacent left.1 right.1)) &&
        checkStep reducedSteps difference)) then
    .clash
  else
    match pairs.find? (fun (left, right) =>
      decide (bPrimeAdjacent left.1 right.1) &&
        !(checkStep reducedSteps (reduce rows (left.2 - right.2)))) with
    | some (left, right) => .missingEdge left right
    | none => .clear

def CayleySearch.stepConflict {n : ℕ} (steps : List (CayleyRelations.Vector n))
    (rows : List (CayleyProofRow n)) : Bool :=
  let reduced := steps.map (reduce rows)
  checkStep reduced 0 || (distinctPairs reduced).any (fun (a, b) => same a b)

def CayleySearch.unit {n : ℕ} (i : Fin n) : CayleyRelations.Vector n :=
  _root_.Vector.ofFn fun coordinate => if coordinate = i then 1 else 0

theorem CayleySearch.evaluate_unit {n : ℕ} {A : Type} [AddCommGroup A]
    (generators : Fin n → A) (i : Fin n) :
    evaluate generators (unit i) = generators i := by
  classical
  have coordinate (j : Fin n) : unit i j = if j = i then 1 else 0 := by
    change (_root_.Vector.ofFn (fun k : Fin n => if k = i then (1 : ℤ) else 0)).get j = _
    simp [_root_.Vector.get] <;> rfl
  simp [evaluate, coordinate, ite_smul]

def CayleySearch.steps (pairs involutions : ℕ) :
    List (CayleyRelations.Vector (pairs + involutions)) :=
  List.ofFn unit ++ List.ofFn fun i : Fin pairs => -unit (i.castLE (Nat.le_add_right _ _))

theorem CayleySearch.evaluate_steps {A : Type} [AddCommGroup A] (pairs involutions : ℕ)
    (generators : Fin (pairs + involutions) → A) :
    (steps pairs involutions).map (evaluate generators) =
      (List.ofFn fun i : Fin pairs => generators (i.castLE (Nat.le_add_right _ _))) ++
      (List.ofFn fun i : Fin involutions => generators (i.natAdd pairs)) ++
      (List.ofFn fun i : Fin pairs => -generators (i.castLE (Nat.le_add_right _ _))) := by
  have negUnit (i : Fin (pairs + involutions)) :
      evaluate generators (-unit i) = -generators i := by
    rw [CayleyRelations.neg_eq_smul, evaluate_smul, evaluate_unit, neg_one_zsmul]
  simp only [steps, List.map_append, List.map_ofFn, Function.comp_def, evaluate_unit, negUnit]
  rw [List.ofFn_add]

def CayleySearch.involutionRows (pairs involutions : ℕ) :
    List (CayleyProofRow (pairs + involutions)) :=
  let indices := (List.finRange (pairs + involutions)).filter fun i => pairs ≤ i.val
  indices.map fun i => (i, (2 : ℤ) • unit i)

theorem CayleySearch.stepConflict_invalid {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    {rows : List (CayleyProofRow n)} {placed : List (CayleyPlaced n)}
    (realizes : model.Realizes rows placed)
    (conflict : stepConflict model.steps rows = true) : False := by
  simp only [stepConflict, Bool.or_eq_true] at conflict
  rcases conflict with zero | repeated
  · obtain ⟨step, member, equality⟩ := List.mem_map.mp ((checkStep_iff _ _).mp zero)
    apply model.zero_invalid
    refine (model.step_spec 0).mpr ⟨step, member, ?_⟩
    have evaluated := congrArg (evaluate model.generators) equality
    rw [evaluate_reduce _ _ realizes.1, evaluate_zero] at evaluated
    exact evaluated.symm
  · obtain ⟨⟨a, b⟩, membership, equality⟩ := List.any_eq_true.mp repeated
    have maps :
        ((model.steps.map (reduce rows)).map (evaluate model.generators)) =
          model.steps.map (evaluate model.generators) := by
      simp only [List.map_map, Function.comp_def, evaluate_reduce _ _ realizes.1]
    have distinct := distinctPairs_ne (evaluate model.generators)
      (maps ▸ model.step_injective) membership
    exact distinct (congrArg (evaluate model.generators) ((same_iff a b).mp equality))

theorem CayleySearch.placedClash_invalid {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    {rows : List (CayleyProofRow n)} {placed : List (CayleyPlaced n)}
    (realizes : model.Realizes rows placed) (unique : (placed.map Prod.fst).Nodup)
    (clash : checkPlaced model.steps rows placed = .clash) : False := by
  unfold checkPlaced at clash
  dsimp only at clash
  split at clash
  · rename_i conflict
    obtain ⟨⟨a, b⟩, membership, condition⟩ := List.any_eq_true.mp conflict
    have members := distinctPairs_members membership
    have different := distinctPairs_ne Prod.fst unique membership
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at condition
    rcases condition with zero | ⟨nonedge, occupied⟩
    · exact model.reject_collision realizes a b members.1 members.2 different
        ((same_iff _ _).mp zero)
    · obtain ⟨step, member, equality⟩ := List.mem_map.mp ((checkStep_iff _ _).mp occupied)
      exact model.reject_nonedge realizes a b members.1 members.2 different
        nonedge step member equality.symm
  · split at clash <;> contradiction

theorem CayleySearch.missingEdge_valid {n : ℕ} (steps : List (CayleyRelations.Vector n))
    (rows : List (CayleyProofRow n)) (placed : List (CayleyPlaced n))
    {left right : CayleyPlaced n} (pending : checkPlaced steps rows placed = .missingEdge left right) :
    (left, right) ∈ distinctPairs placed ∧ bPrimeAdjacent left.1 right.1 := by
  unfold checkPlaced at pending
  dsimp only at pending
  split at pending
  · contradiction
  · split at pending
    · rename_i pair found
      obtain ⟨a, b⟩ := pair
      cases pending
      have membership := List.mem_of_find?_eq_some found
      have matched := List.find?_some found
      simp only [Bool.and_eq_true] at matched
      exact ⟨membership, of_decide_eq_true matched.1⟩
    · contradiction

theorem CayleySearch.normalize_realizes {n : ℕ} {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := n) A)
    {old new : List (CayleyProofRow n)} {placed : List (CayleyPlaced n)}
    (realizes : model.Realizes old placed)
    (vanishes : ∀ row ∈ new, evaluate model.generators row.2 = 0) :
    model.Realizes new (placed.map fun (vertex, word) => (vertex, reduce new word)) := by
  refine ⟨vanishes, ?_⟩
  intro entry membership
  obtain ⟨⟨vertex, word⟩, oldMem, same⟩ := List.mem_map.mp membership
  rw [← same]
  change model.point vertex = evaluate model.generators (reduce new word)
  rw [evaluate_reduce _ _ vanishes]
  exact realizes.2 (vertex, word) oldMem
