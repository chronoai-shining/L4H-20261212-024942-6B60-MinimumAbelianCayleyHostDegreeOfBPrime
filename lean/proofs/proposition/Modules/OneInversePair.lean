import SmallComponent
import Mathlib.Data.ZMod.QuotientGroup

private def doublesToZero {A : Type} [AddCommGroup A] (a : A) : Prop := a + a = 0

private lemma double_sub {A : Type} [AddCommGroup A] (a b : A) :
    (a - b) + (a - b) = (a + a) - (b + b) := by abel

private lemma double_neg {A : Type} [AddCommGroup A] {a : A}
    (self : doublesToZero a) : -a = a := neg_eq_iff_add_eq_zero.mpr self

private lemma same_inverse_pair {A : Type} [AddCommGroup A] {g a b : A}
    (ha : a = g ∨ a = -g) (hb : b = g ∨ b = -g) (distinct : a ≠ b) :
    b = -a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private lemma subgroup_sup_card {A : Type} [AddCommGroup A] [Finite A]
    (U V : AddSubgroup A) : Nat.card (U ⊔ V : AddSubgroup A) ≤ Nat.card U * Nat.card V := by
  let f : U × V → (U ⊔ V : AddSubgroup A) := fun (u, v) =>
    ⟨u.val + v.val, AddSubgroup.mem_sup'.mpr ⟨u, v, rfl⟩⟩
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨u, v, eq⟩ := AddSubgroup.mem_sup'.mp x.property
    exact ⟨(u,v), Subtype.ext eq⟩
  simpa only [Nat.card_prod] using Nat.card_le_card_of_surjective f onto

private lemma shift_distincts {A : Type} [AddCommGroup A] [DecidableEq A]
    {S : Set A} {s u v : A} (zeroOutside : 0 ∉ S) (sIn : s ∈ S) (uIn : u ∈ S)
    (vIn : v ∈ S) (different : s ≠ u ∧ s ≠ v ∧ u ≠ v)
    (nonedgeUV : u - v ∉ S) (nonedgeVU : v - u ∉ S) :
    ({s, u, v, u + s, v + s} : Finset A).card = 5 := by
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
    have eq : u - v = s := by rw [same]; abel
    exact nonedgeUV (eq ▸ sIn)
  have vShiftU : v ≠ u + s := by
    intro same
    have eq : v - u = s := by rw [same]; abel
    exact nonedgeVU (eq ▸ sIn)
  simp [different.1, different.2.1, different.2.2, sShiftU, sShiftV,
    uShiftU, vShiftV, uShiftV, vShiftU]

private lemma central_involution {A : Type} [AddCommGroup A] {S : Set A} {g s u v : A}
    (zeroOutside : 0 ∉ S)
    (onePair : ∀ a ∈ S, ¬ doublesToZero a → a = g ∨ a = -g)
    (steps : s ∈ S ∧ u ∈ S ∧ v ∈ S ∧ u - s ∈ S ∧ v - s ∈ S)
    (different : s ≠ u ∧ s ≠ v ∧ u ≠ v)
    (nonedgeUV : u - v ∉ S) (nonedgeVU : v - u ∉ S) :
    doublesToZero s := by
  by_contra sNot
  have common (a : A) (aIn : a ∈ S) (shiftIn : a - s ∈ S) (neS : s ≠ a) :
      a = s + s ∧ doublesToZero a ∨ a = -s := by
    by_cases aInv : doublesToZero a
    · have shiftNot : ¬ doublesToZero (a - s) := by
        intro h
        unfold doublesToZero at aInv sNot h
        rw [double_sub, aInv, zero_sub, neg_eq_zero] at h
        exact sNot h
      -- The same inverse pair gives either the central step or its negative.
      by_cases same : s = a - s
      · refine Or.inl ⟨?_, aInv⟩
        calc
          a = (a - s) + s := by abel
          _ = s + s := congrArg (· + s) same.symm
      · have opp := same_inverse_pair (onePair s steps.1 sNot)
          (onePair (a - s) shiftIn shiftNot) same
        have eq : a = 0 := by calc
          a = (a - s) + s := by abel
          _ = 0 := by rw [opp, neg_add_cancel]
        exact (zeroOutside (eq ▸ aIn)).elim
    · exact Or.inr (same_inverse_pair (onePair s steps.1 sNot) (onePair a aIn aInv) neS)
  rcases common u steps.2.1 steps.2.2.2.1 different.1 with ⟨hu, uInv⟩ | hu <;>
    rcases common v steps.2.2.1 steps.2.2.2.2 different.2.1 with ⟨hv, vInv⟩ | hv
  · exact different.2.2 (hu.trans hv.symm)
  · have eq : u - v = -s := by
      have twice : u + u = 0 := uInv
      rw [hu] at twice
      calc
        u - v = (s + s) + s := by rw [hu, hv]; abel
        _ = (s + s + (s + s)) - s := by abel
        _ = -s := by rw [twice, zero_sub]
    apply nonedgeVU
    have rev : v - u = s := by rw [← neg_neg s, ← eq]; abel
    exact rev ▸ steps.1
  · have eq : v - u = -s := by
      have twice : v + v = 0 := vInv
      rw [hv] at twice
      calc
        v - u = (s + s) + s := by rw [hu, hv]; abel
        _ = (s + s + (s + s)) - s := by abel
        _ = -s := by rw [twice, zero_sub]
    apply nonedgeUV
    have rev : u - v = s := by rw [← neg_neg s, ← eq]; abel
    exact rev ▸ steps.1
  · exact different.2.2 (hu.trans hv.symm)

/-- The diamond forces the component to have at most sixteen elements
when the connection set has only one pair of non-involutive steps. -/
theorem bPrime_no_one_inverse_pair {A : Type} [AddCommGroup A] [Finite A]
    (S : Set A) (label : Fin 13 → A) (g : A)
    (zeroOutside : 0 ∉ S) (size : Nat.card S = 6) (injective : Function.Injective label)
    (gIn : g ∈ S) (negGIn : -g ∈ S) (gNot : g + g ≠ 0)
    (onePair : ∀ a ∈ S, a + a ≠ 0 → a = g ∨ a = -g)
    (induced : ∀ u v : Fin 13, u ≠ v → (bPrimeRel u v ↔ label u - label v ∈ S)) :
    False := by
  classical
  let s := label 2 - label 1
  let u₀ := label 3 - label 1
  let v₀ := label 4 - label 1
  have sIn : s ∈ S := (induced 2 1 (by decide)).mp (by decide)
  have uIn : u₀ ∈ S := (induced 3 1 (by decide)).mp (by decide)
  have vIn : v₀ ∈ S := (induced 4 1 (by decide)).mp (by decide)
  have uShiftIn : u₀ - s ∈ S := by
    rw [show u₀ - s = label 3 - label 2 by dsimp [u₀,s]; abel]
    exact (induced 3 2 (by decide)).mp (by decide)
  have vShiftIn : v₀ - s ∈ S := by
    rw [show v₀ - s = label 4 - label 2 by dsimp [v₀,s]; abel]
    exact (induced 4 2 (by decide)).mp (by decide)
  have sU : s ≠ u₀ := fun same =>
    (by decide : (2 : Fin 13) ≠ 3) (injective (sub_left_injective same))
  have sV : s ≠ v₀ := fun same =>
    (by decide : (2 : Fin 13) ≠ 4) (injective (sub_left_injective same))
  have uV : u₀ ≠ v₀ := fun same =>
    (by decide : (3 : Fin 13) ≠ 4) (injective (sub_left_injective same))
  have notUV : u₀ - v₀ ∉ S := by
    rw [show u₀ - v₀ = label 3 - label 4 by dsimp [u₀,v₀]; abel]
    exact fun d => (by decide : ¬ bPrimeRel 3 4) ((induced 3 4 (by decide)).mpr d)
  have notVU : v₀ - u₀ ∉ S := by
    rw [show v₀ - u₀ = label 4 - label 3 by dsimp [u₀,v₀]; abel]
    exact fun d => (by decide : ¬ bPrimeRel 4 3) ((induced 4 3 (by decide)).mpr d)
  have involutiveS : doublesToZero s := central_involution zeroOutside onePair
    ⟨sIn,uIn,vIn,uShiftIn,vShiftIn⟩ ⟨sU,sV,uV⟩ notUV notVU
  rw [sub_eq_add_neg, double_neg involutiveS] at uShiftIn vShiftIn
  let conn := (Set.toFinite S).toFinset
  have connMember (a : A) : a ∈ conn ↔ a ∈ S := Set.Finite.mem_toFinset _
  have connCard : conn.card = 6 := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    simpa [conn] using size
  have negDistinct : g ≠ -g := fun same => gNot (eq_neg_iff_add_eq_zero.mp same)
  have negNonInv : ¬ doublesToZero (-g) := by
    unfold doublesToZero
    rw [← neg_add, neg_eq_zero]
    exact gNot
  let inv := conn.filter doublesToZero
  have invMember (a : A) : a ∈ inv ↔ a ∈ S ∧ doublesToZero a := by
    simp [inv, connMember a]
  have nonInvExact : (conn.filter fun a => ¬doublesToZero a) = {g, -g} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, connMember]
    exact ⟨fun h => onePair a h.1 h.2,
      fun h => h.elim (fun eq => eq ▸ ⟨gIn, gNot⟩)
        (fun eq => eq ▸ ⟨negGIn, negNonInv⟩)⟩
  have invCard : inv.card = 4 := by
    have total := Finset.card_filter_add_card_filter_not (s := conn) doublesToZero
    rw [nonInvExact, connCard] at total
    have cardTwo : ({g, -g} : Finset A).card = 2 := by simp [negDistinct]
    change inv.card + ({g, -g} : Finset A).card = 6 at total
    rw [cardTwo] at total
    omega
  have oneNot : ¬ doublesToZero u₀ ∨ ¬ doublesToZero v₀ := by
    by_contra! both
    let five : Finset A := {s,u₀,v₀,u₀+s,v₀+s}
    have fiveCard : five.card = 5 :=
      shift_distincts zeroOutside sIn uIn vIn ⟨sU,sV,uV⟩ notUV notVU
    have sumInv {a : A} (h : doublesToZero a) : doublesToZero (a + s) := by
      change a + a = 0 at h
      change s + s = 0 at involutiveS
      change (a + s) + (a + s) = 0
      rw [show (a+s)+(a+s) = (a+a)+(s+s) by abel, h, involutiveS, add_zero]
    have subset : five ⊆ inv := by
      intro a h
      simp only [five, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact (invMember _).mpr ⟨sIn, involutiveS⟩
      · exact (invMember _).mpr ⟨uIn, both.1⟩
      · exact (invMember _).mpr ⟨vIn, both.2⟩
      · exact (invMember _).mpr ⟨uShiftIn, sumInv both.1⟩
      · exact (invMember _).mpr ⟨vShiftIn, sumInv both.2⟩
    have h := Finset.card_le_card subset
    omega
  have finish (u v : A) (uIn : u ∈ S) (vIn : v ∈ S)
      (uShiftIn : u + s ∈ S) (vShiftIn : v + s ∈ S)
      (sV : s ≠ v) (uV : u ≠ v) (notUV : u - v ∉ S)
      (uNot : ¬ doublesToZero u) : False := by
    have shiftNot : ¬ doublesToZero (u+s) := by
      change u + u ≠ 0 at uNot
      change (u+s)+(u+s) ≠ 0
      rwa [show (u+s)+(u+s) = (u+u)+(s+s) by abel, involutiveS, add_zero]
    have shiftNe : u ≠ u+s := fun eq =>
      zeroOutside ((add_left_cancel (eq.symm.trans (add_zero _).symm) : s = 0) ▸ sIn)
    have negateU : u+s = -u := same_inverse_pair (onePair u uIn uNot)
      (onePair _ uShiftIn shiftNot) shiftNe
    have ds : s = u+u := by
      have h : s = -(u+u) := by
        calc
          s = (u+s)-u := by abel
          _ = -(u+u) := by rw [negateU]; abel
      calc
        s = -s := (double_neg involutiveS).symm
        _ = u+u := by nth_rw 1 [h]; simp
    have vInv : doublesToZero v := by
      by_contra nv
      have vneg := same_inverse_pair (onePair u uIn uNot) (onePair v vIn nv) uV
      apply notUV
      rw [vneg, sub_neg_eq_add, ← ds]
      exact sIn
    have vShiftInv : doublesToZero (v+s) := by
      change (v+s)+(v+s)=0
      rw [show (v+s)+(v+s) = (v+v)+(s+s) by abel, vInv, involutiveS, add_zero]
    let three : Finset A := {s,v,v+s}
    have threeCard : three.card = 3 := by
      have sShiftV : s ≠ v+s := fun same =>
        zeroOutside ((add_right_cancel (same.symm.trans (zero_add _).symm) : v = 0) ▸ vIn)
      have vShiftV : v ≠ v+s := fun same =>
        zeroOutside ((add_left_cancel (same.symm.trans (add_zero _).symm) : s = 0) ▸ sIn)
      simp [three, sV, sShiftV, vShiftV]
    have threeSubset : three ⊆ inv := by
      intro a h
      simp only [three, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact (invMember _).mpr ⟨sIn,involutiveS⟩
      · exact (invMember _).mpr ⟨vIn,vInv⟩
      · exact (invMember _).mpr ⟨vShiftIn,vShiftInv⟩
    obtain ⟨w,wIn,wNew⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show three.card < inv.card by omega)
    have invExact : insert w three = inv :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset wIn threeSubset) (by
        rw [Finset.card_insert_of_notMem wNew, threeCard, invCard])
    let U := AddSubgroup.zmultiples u
    let V := AddSubgroup.zmultiples v
    let W := AddSubgroup.zmultiples w
    let H := (U ⊔ V) ⊔ W
    have uH : u ∈ H := AddSubgroup.mem_sup_left
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples u))
    have vH : v ∈ H := AddSubgroup.mem_sup_left
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples v))
    have wH : w ∈ H := AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples w)
    have sH : s ∈ H := ds.symm ▸ H.add_mem uH uH
    have allSteps : S ⊆ H := by
      intro a aIn
      by_cases aInv : doublesToZero a
      · have mem := (invMember a).mpr ⟨aIn, aInv⟩
        rw [← invExact] at mem
        simp only [three, Finset.mem_insert, Finset.mem_singleton] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · exact wH
        · exact sH
        · exact vH
        · exact H.add_mem vH sH
      · by_cases eq : a = u
        · exact eq.symm ▸ uH
        · exact (same_inverse_pair (onePair u uIn uNot) (onePair a aIn aInv)
            (Ne.symm eq)).symm ▸ H.neg_mem uH
    have cardU : Nat.card U ≤ 4 := by
      rw [Nat.card_zmultiples]
      apply Nat.le_of_dvd (by decide : 0 < 4)
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      calc
        (4 : ℕ) • u = (u+u)+(u+u) := by abel
        _ = 0 := by rw [← ds]; exact involutiveS
    have cardV : Nat.card V ≤ 2 := by
      rw [Nat.card_zmultiples]
      apply Nat.le_of_dvd (by decide : 0 < 2)
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul]; exact vInv)
    have cardW : Nat.card W ≤ 2 := by
      rw [Nat.card_zmultiples]
      apply Nat.le_of_dvd (by decide : 0 < 2)
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul]; exact (invMember w).mp wIn |>.2)
    have upper : Nat.card H ≤ 16 := calc
      Nat.card H ≤ Nat.card (U ⊔ V : AddSubgroup A) * Nat.card W := subgroup_sup_card _ _
      _ ≤ (Nat.card U * Nat.card V) * 2 := Nat.mul_le_mul (subgroup_sup_card _ _) cardW
      _ ≤ (4 * 2) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul cardU cardV)
    have lower := bPrimeComponentOrder H S label allSteps zeroOutside size injective induced
    omega
  rcases oneNot with uNot | vNot
  · exact finish u₀ v₀ uIn vIn uShiftIn vShiftIn sV uV notUV uNot
  · exact finish v₀ u₀ vIn uIn vShiftIn uShiftIn sU (Ne.symm uV) notVU vNot
