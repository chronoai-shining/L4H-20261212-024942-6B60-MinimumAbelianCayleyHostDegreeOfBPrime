import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

abbrev CayleyRelations.Vector (n : ℕ) := _root_.Vector ℤ n

instance (n : ℕ) : CoeFun (CayleyRelations.Vector n) (fun _ => Fin n → ℤ) :=
  ⟨fun v i => v.get i⟩

instance (n : ℕ) : Zero (CayleyRelations.Vector n) := ⟨_root_.Vector.replicate n 0⟩
instance (n : ℕ) : Add (CayleyRelations.Vector n) := ⟨_root_.Vector.zipWith (· + ·)⟩
instance (n : ℕ) : Sub (CayleyRelations.Vector n) := ⟨_root_.Vector.zipWith (· - ·)⟩
instance (n : ℕ) : Neg (CayleyRelations.Vector n) := ⟨fun v => v.map (fun x => -x)⟩
instance (n : ℕ) : SMul ℤ (CayleyRelations.Vector n) := ⟨fun a v => v.map (fun x => a * x)⟩

@[simp] theorem CayleyRelations.get_zero {n : ℕ} (i : Fin n) :
    (0 : CayleyRelations.Vector n) i = 0 := by
  change (_root_.Vector.replicate n (0 : ℤ)).get i = 0
  simp [_root_.Vector.get]

@[simp] theorem CayleyRelations.get_add {n : ℕ} (a b : CayleyRelations.Vector n) (i : Fin n) :
    (a + b) i = a i + b i := by
  change (_root_.Vector.zipWith (· + ·) a b).get i = a.get i + b.get i
  simp [_root_.Vector.get] <;> rfl

@[simp] theorem CayleyRelations.get_sub {n : ℕ} (a b : CayleyRelations.Vector n) (i : Fin n) :
    (a - b) i = a i - b i := by
  change (_root_.Vector.zipWith (· - ·) a b).get i = a.get i - b.get i
  simp [_root_.Vector.get] <;> rfl

@[simp] theorem CayleyRelations.get_neg {n : ℕ} (a : CayleyRelations.Vector n) (i : Fin n) :
    (-a) i = -a i := by
  change (a.map (fun x => -x)).get i = -a.get i
  simp [_root_.Vector.get]

@[simp] theorem CayleyRelations.get_smul {n : ℕ} (scale : ℤ) (a : CayleyRelations.Vector n)
    (i : Fin n) : (scale • a) i = scale * a i := by
  change (a.map (fun x => scale * x)).get i = scale * a.get i
  simp [_root_.Vector.get]

theorem CayleyRelations.ext {n : ℕ} {a b : CayleyRelations.Vector n}
    (same : ∀ i : Fin n, a i = b i) : a = b :=
  _root_.Vector.ext fun i hi => same ⟨i, hi⟩

theorem CayleyRelations.neg_eq_smul {n : ℕ} (v : CayleyRelations.Vector n) :
    -v = (-1 : ℤ) • v := by
  apply CayleyRelations.ext
  intro i
  simp

def CayleyRelations.evaluate {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (vector : CayleyRelations.Vector n) : A :=
  ∑ i, vector i • generators i

theorem CayleyRelations.evaluate_zero {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) :
    evaluate generators (0 : CayleyRelations.Vector n) = 0 := by
  simp [evaluate]

theorem CayleyRelations.evaluate_add {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (a b : CayleyRelations.Vector n) :
    evaluate generators (a + b) = evaluate generators a + evaluate generators b := by
  simp [evaluate, add_zsmul, Finset.sum_add_distrib]

theorem CayleyRelations.evaluate_sub {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (a b : CayleyRelations.Vector n) :
    evaluate generators (a - b) = evaluate generators a - evaluate generators b := by
  simp only [evaluate, get_sub, sub_zsmul]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem CayleyRelations.evaluate_smul {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (scale : ℤ) (vector : CayleyRelations.Vector n) :
    evaluate generators (scale • vector) = scale • evaluate generators vector := by
  simp [evaluate, Finset.smul_sum, mul_zsmul]

theorem CayleyRelations.subtract_relation {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (vector relation : CayleyRelations.Vector n) (scale : ℤ)
    (vanishes : evaluate generators relation = 0) :
    evaluate generators (vector - scale • relation) = evaluate generators vector := by
  rw [evaluate_sub, evaluate_smul, vanishes, zsmul_zero, sub_zero]

theorem CayleyRelations.compare_mod_relations {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (a b : CayleyRelations.Vector n)
    (coefficients : List (ℤ × CayleyRelations.Vector n))
    (vanishes : ∀ term ∈ coefficients, evaluate generators term.2 = 0)
    (equality : a - b = (coefficients.map (fun (scale, row) => scale • row)).sum) :
    evaluate generators a = evaluate generators b := by
  apply sub_eq_zero.mp
  rw [← evaluate_sub, equality]
  clear equality
  induction coefficients with
  | nil => simp [evaluate_zero]
  | cons term remaining ih =>
    rw [List.map_cons, List.sum_cons, evaluate_add, evaluate_smul,
      vanishes term (by simp), ih (by aesop)]
    simp

def CayleyRelations.reduce {n : ℕ} (rows : List (Fin n × CayleyRelations.Vector n))
    (vector : CayleyRelations.Vector n) : CayleyRelations.Vector n :=
  rows.foldl (fun word (pivot, relation) =>
    word - (word pivot / relation pivot) • relation) vector

theorem CayleyRelations.evaluate_reduce {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (rows : List (Fin n × CayleyRelations.Vector n))
    (vanishes : ∀ row ∈ rows, evaluate generators row.2 = 0)
    (vector : CayleyRelations.Vector n) :
    evaluate generators (reduce rows vector) = evaluate generators vector := by
  induction rows generalizing vector with
  | nil => rfl
  | cons row rows ih =>
    change evaluate generators
        (reduce rows (vector - (vector row.1 / row.2 row.1) • row.2)) =
      evaluate generators vector
    rw [ih (by aesop)]
    exact subtract_relation generators vector row.2 _ (vanishes row (by simp))

def CayleyRelations.euclidRows {n : ℕ} (column : Fin n) :
    ℕ → CayleyRelations.Vector n → CayleyRelations.Vector n →
      CayleyRelations.Vector n × CayleyRelations.Vector n
  | 0, first, second => (first, second)
  | fuel + 1, first, second =>
    if second column = 0 then
      (first, second)
    else
      euclidRows column fuel second (first - (first column / second column) • second)

theorem CayleyRelations.euclidRows_sound {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (column : Fin n) (fuel : ℕ)
    (first second : CayleyRelations.Vector n) (zeroFirst : evaluate generators first = 0)
    (zeroSecond : evaluate generators second = 0) :
    evaluate generators (euclidRows column fuel first second).1 = 0 ∧
      evaluate generators (euclidRows column fuel first second).2 = 0 := by
  induction fuel generalizing first second with
  | zero => exact ⟨zeroFirst, zeroSecond⟩
  | succ fuel ih =>
    rw [euclidRows]
    split
    · exact ⟨zeroFirst, zeroSecond⟩
    · refine ih _ _ zeroSecond ?_
      rw [subtract_relation generators first second _ zeroSecond, zeroFirst]

def CayleyRelations.clearColumn {n : ℕ} (column : Fin n) :
    CayleyRelations.Vector n → List (CayleyRelations.Vector n) →
      CayleyRelations.Vector n × List (CayleyRelations.Vector n)
  | pivot, [] => (pivot, [])
  | pivot, row :: rows =>
    let (nextPivot, nextRow) := euclidRows column 32 pivot row
    let (finalPivot, residual) := clearColumn column nextPivot rows
    (finalPivot, nextRow :: residual)

theorem CayleyRelations.clearColumn_sound {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (column : Fin n)
    (pivot : CayleyRelations.Vector n) (rows : List (CayleyRelations.Vector n))
    (zeroPivot : evaluate generators pivot = 0)
    (zeroRows : ∀ row ∈ rows, evaluate generators row = 0) :
    evaluate generators (clearColumn column pivot rows).1 = 0 ∧
      ∀ row ∈ (clearColumn column pivot rows).2, evaluate generators row = 0 := by
  induction rows generalizing pivot with
  | nil => exact ⟨zeroPivot, by simp [clearColumn]⟩
  | cons row rows ih =>
    have first := euclidRows_sound generators column 32 pivot row zeroPivot (zeroRows row (by simp))
    have later := ih _ first.1 (by aesop)
    constructor
    · exact later.1
    · intro v membership
      change v ∈ (euclidRows column 32 pivot row).2 ::
        (clearColumn column (euclidRows column 32 pivot row).1 rows).2 at membership
      rcases List.mem_cons.mp membership with same | tail
      · simpa only [same] using first.2
      · exact later.2 v tail

def CayleyRelations.basis {n : ℕ} :
    List (Fin n) → List (CayleyRelations.Vector n) → List (Fin n × CayleyRelations.Vector n)
  | [], _ => []
  | _ :: _, [] => []
  | column :: columns, first :: remaining =>
    let (pivot, rows) := clearColumn column first remaining
    if pivot column = 0 then
      basis columns (first :: remaining)
    else
      let lower := basis columns rows
      let positive := if pivot column < 0 then -pivot else pivot
      (column, reduce lower positive) :: lower

theorem CayleyRelations.basis_sound {n : ℕ} {A : Type*} [AddCommGroup A]
    (generators : Fin n → A) (columns : List (Fin n)) (rows : List (CayleyRelations.Vector n))
    (vanishes : ∀ row ∈ rows, evaluate generators row = 0) :
    ∀ row ∈ basis columns rows, evaluate generators row.2 = 0 := by
  induction columns generalizing rows with
  | nil => simp [basis]
  | cons column columns ih =>
    cases rows with
    | nil => simp [basis]
    | cons first remaining =>
      have cleared := clearColumn_sound generators column first remaining
        (vanishes first (by simp)) (by aesop)
      by_cases zeroCol : (clearColumn column first remaining).1 column = 0
      · simpa only [basis, zeroCol, ite_true] using ih _ vanishes
      · have lower := ih _ cleared.2
        have positiveVanishes :
            evaluate generators
              (if (clearColumn column first remaining).1 column < 0 then
                -(clearColumn column first remaining).1 else (clearColumn column first remaining).1) = 0 := by
          split
          · rw [neg_eq_smul,
              evaluate_smul, cleared.1, zsmul_zero]
          · exact cleared.1
        intro row membership
        simp only [basis, zeroCol, ite_false, List.mem_cons] at membership
        rcases membership with same | lowerRow
        · rw [same]
          exact (evaluate_reduce generators _ lower _).trans positiveVanishes
        · exact lower row lowerRow
