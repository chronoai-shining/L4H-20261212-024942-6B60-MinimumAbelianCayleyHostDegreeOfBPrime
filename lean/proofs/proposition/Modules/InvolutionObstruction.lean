import SmallComponent

private def fourBitSum {A : Type} [AddCommGroup A] (generators : Fin 4 → A)
    (coefficient : Fin 4 → Bool) : A :=
  ∑ i, if coefficient i then generators i else 0

private def involutionSpan {A : Type} [AddCommGroup A] (generators : Fin 4 → A)
    (selfNeg : ∀ i, -generators i = generators i) : AddSubgroup A where
  carrier := Set.range (fourBitSum generators)
  zero_mem' := ⟨fun _ => false, by simp [fourBitSum]⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨fun i => a i != b i, ?_⟩
    rw [fourBitSum, fourBitSum, fourBitSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have twice : generators i + generators i = 0 := by
      nth_rw 1 [← selfNeg i]
      exact neg_add_cancel _
    cases a i <;> cases b i <;> simp [twice]
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    rw [fourBitSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases a i <;> simp [selfNeg]

private lemma generator_mem {A : Type} [AddCommGroup A] (generators : Fin 4 → A)
    (selfNeg : ∀ i, -generators i = generators i) (i : Fin 4) :
    generators i ∈ involutionSpan generators selfNeg := by
  refine ⟨fun j => decide (j = i), ?_⟩
  simp [fourBitSum]

private lemma span_card {A : Type} [AddCommGroup A] (generators : Fin 4 → A)
    (selfNeg : ∀ i, -generators i = generators i) :
    Nat.card (involutionSpan generators selfNeg) ≤ 16 := by
  let f : (Fin 4 → Bool) → involutionSpan generators selfNeg :=
    fun a => ⟨fourBitSum generators a, ⟨a, rfl⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨a, c, rfl⟩
    exact ⟨c, rfl⟩
  have card := Nat.card_le_card_of_surjective f onto
  have domainCard : Nat.card (Fin 4 → Bool) = 16 := by simp [Nat.card_eq_fintype_card]
  rw [domainCard] at card
  simpa using card

/-- No six-step host of (B') can have every step equal to its inverse. -/
theorem bPrime_no_all_involutions {A : Type} [AddCommGroup A] [Finite A]
    (S : Set A) (label : Fin 13 → A)
    (zeroOutside : 0 ∉ S) (size : Nat.card S = 6) (injective : Function.Injective label)
    (selfNeg : ∀ a ∈ S, -a = a)
    (induced : ∀ u v : Fin 13, u ≠ v → (bPrimeRel u v ↔ label u - label v ∈ S)) :
    False := by
  classical
  let s := label 2 - label 1
  let u := label 3 - label 1
  let v := label 4 - label 1
  have sIn : s ∈ S := (induced 2 1 (by decide)).mp (by decide)
  have uIn : u ∈ S := (induced 3 1 (by decide)).mp (by decide)
  have vIn : v ∈ S := (induced 4 1 (by decide)).mp (by decide)
  have sNeg := selfNeg s sIn
  have uNeg := selfNeg u uIn
  have vNeg := selfNeg v vIn
  have shiftU : u + s = label 3 - label 2 := by rw [← sNeg]; dsimp [u, s]; abel
  have shiftV : v + s = label 4 - label 2 := by rw [← sNeg]; dsimp [v, s]; abel
  have shiftUIn : u + s ∈ S := shiftU ▸ (induced 3 2 (by decide)).mp (by decide)
  have shiftVIn : v + s ∈ S := shiftV ▸ (induced 4 2 (by decide)).mp (by decide)
  have sU : s ≠ u := fun same =>
    (by decide : (2 : Fin 13) ≠ 3) (injective (sub_left_injective same))
  have sV : s ≠ v := fun same =>
    (by decide : (2 : Fin 13) ≠ 4) (injective (sub_left_injective same))
  have uV : u ≠ v := fun same =>
    (by decide : (3 : Fin 13) ≠ 4) (injective (sub_left_injective same))
  have sShiftU : s ≠ u + s := fun same =>
    zeroOutside ((add_right_cancel (same.symm.trans (zero_add _).symm) : u = 0) ▸ uIn)
  have sShiftV : s ≠ v + s := fun same =>
    zeroOutside ((add_right_cancel (same.symm.trans (zero_add _).symm) : v = 0) ▸ vIn)
  have uShiftU : u ≠ u + s := fun same =>
    zeroOutside ((add_left_cancel (same.symm.trans (add_zero _).symm) : s = 0) ▸ sIn)
  have vShiftV : v ≠ v + s := fun same =>
    zeroOutside ((add_left_cancel (same.symm.trans (add_zero _).symm) : s = 0) ▸ sIn)
  have uShiftV : u ≠ v + s := by
    intro same
    have eq : label 3 - label 4 = s := by
      calc
        label 3 - label 4 = u - v := by dsimp [u, v]; abel
        _ = s := by rw [same]; abel
    exact (by decide : ¬bPrimeRel 3 4) ((induced 3 4 (by decide)).mpr (eq ▸ sIn))
  have vShiftU : v ≠ u + s := by
    intro same
    have eq : label 4 - label 3 = s := by
      calc
        label 4 - label 3 = v - u := by dsimp [u, v]; abel
        _ = s := by rw [same]; abel
    exact (by decide : ¬bPrimeRel 4 3) ((induced 4 3 (by decide)).mpr (eq ▸ sIn))
  let used : Finset A := {s, u, v, u + s, v + s}
  have cardFive : used.card = 5 := by
    simp [used, sU, sV, uV, sShiftU, sShiftV, uShiftU, vShiftV, uShiftV, vShiftU]
  let conn := (Set.toFinite S).toFinset
  have connMember (a : A) : a ∈ conn ↔ a ∈ S := Set.Finite.mem_toFinset _
  have connCard : conn.card = 6 := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    simpa [conn] using size
  have included : used ⊆ conn := by
    intro a ha
    simp only [used, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact (connMember _).mpr sIn
    · exact (connMember _).mpr uIn
    · exact (connMember _).mpr vIn
    · exact (connMember _).mpr shiftUIn
    · exact (connMember _).mpr shiftVIn
  obtain ⟨g, gIn, known⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show used.card < conn.card by rw [cardFive, connCard]; decide)
  have connExact : insert g used = conn :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset gIn included) (by
      rw [Finset.card_insert_of_notMem known, cardFive, connCard])
  let generators : Fin 4 → A := ![s, u, v, g]
  have selfNegative (i : Fin 4) : -generators i = generators i := by
    fin_cases i
    · exact sNeg
    · exact uNeg
    · exact vNeg
    · exact selfNeg g ((connMember _).mp gIn)
  let H := involutionSpan generators selfNegative
  have sH : s ∈ H := generator_mem generators selfNegative 0
  have uH : u ∈ H := generator_mem generators selfNegative 1
  have vH : v ∈ H := generator_mem generators selfNegative 2
  have gH : g ∈ H := generator_mem generators selfNegative 3
  have allSteps : S ⊆ H := by
    intro a ha
    have fromConn := (connMember a).mpr ha
    rw [← connExact] at fromConn
    simp only [used, Finset.mem_insert, Finset.mem_singleton] at fromConn
    rcases fromConn with rfl | rfl | rfl | rfl | rfl | rfl
    · exact gH
    · exact sH
    · exact uH
    · exact vH
    · exact H.add_mem uH sH
    · exact H.add_mem vH sH
  have lower := bPrimeComponentOrder H S label allSteps zeroOutside size injective induced
  have upper : Nat.card H ≤ 16 := span_card generators selfNegative
  omega
