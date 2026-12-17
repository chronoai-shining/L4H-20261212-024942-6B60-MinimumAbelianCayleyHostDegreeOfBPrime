import CayleyFrontier

open CayleyRelations CayleySearch CayleyFrontier

private def branch0 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted0 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch0 :=
  refute_frontier model stepList 3 branch0 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch1 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted1 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch1 :=
  refute_frontier model stepList 3 branch1 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch2 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 13] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted2 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch2 :=
  refute_frontier model stepList 3 branch2 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch3 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 10] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted3 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch3 :=
  refute_frontier model stepList 3 branch3 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch4 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted4 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch4 :=
  refute_frontier model stepList 3 branch4 [branch0, branch1, branch2, branch3]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted0 model stepList, (List.forall_mem_cons.mpr ⟨refuted1 model stepList, (List.forall_mem_cons.mpr ⟨refuted2 model stepList, (List.forall_mem_cons.mpr ⟨refuted3 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch5 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 2, 2] : List ℤ).toArray.toVector), (11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted5 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch5 :=
  refute_frontier model stepList 3 branch5 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch6 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 2, 2] : List ℤ).toArray.toVector), (11, ([0, 3, 1] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted6 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch6 :=
  refute_frontier model stepList 3 branch6 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch7 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 0] : List ℤ).toArray.toVector), (11, ([0, 3, 1] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted7 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch7 :=
  refute_frontier model stepList 3 branch7 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch8 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted8 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch8 :=
  refute_frontier model stepList 3 branch8 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch9 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 3, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted9 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch9 :=
  refute_frontier model stepList 3 branch9 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch10 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 0] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted10 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch10 :=
  refute_frontier model stepList 3 branch10 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch11 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 3, 1] : List ℤ).toArray.toVector), (11, ([0, 4, 0] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted11 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch11 :=
  refute_frontier model stepList 3 branch11 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch12 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 2, 2] : List ℤ).toArray.toVector), (11, ([0, 4, 0] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted12 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch12 :=
  refute_frontier model stepList 3 branch12 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch13 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted13 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch13 :=
  refute_frontier model stepList 2 branch13 [branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted5 model stepList, (List.forall_mem_cons.mpr ⟨refuted6 model stepList, (List.forall_mem_cons.mpr ⟨refuted7 model stepList, (List.forall_mem_cons.mpr ⟨refuted8 model stepList, (List.forall_mem_cons.mpr ⟨refuted9 model stepList, (List.forall_mem_cons.mpr ⟨refuted10 model stepList, (List.forall_mem_cons.mpr ⟨refuted11 model stepList, (List.forall_mem_cons.mpr ⟨refuted12 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch14 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 3, 2] : List ℤ).toArray.toVector), (10, ([0, 6, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted14 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch14 :=
  refute_frontier model stepList 3 branch14 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch15 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, 3] : List ℤ).toArray.toVector), (10, ([0, 6, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted15 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch15 :=
  refute_frontier model stepList 3 branch15 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch16 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, 2] : List ℤ).toArray.toVector), (10, ([0, 6, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted16 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch16 :=
  refute_frontier model stepList 3 branch16 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch17 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, 2] : List ℤ).toArray.toVector), (10, ([0, 6, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted17 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch17 :=
  refute_frontier model stepList 3 branch17 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch18 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, 2] : List ℤ).toArray.toVector), (10, ([0, 5, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted18 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch18 :=
  refute_frontier model stepList 3 branch18 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch19 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 3, 2] : List ℤ).toArray.toVector), (10, ([0, 5, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted19 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch19 :=
  refute_frontier model stepList 3 branch19 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch20 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, 3] : List ℤ).toArray.toVector), (10, ([0, 5, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted20 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch20 :=
  refute_frontier model stepList 3 branch20 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch21 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, 2] : List ℤ).toArray.toVector), (10, ([0, 5, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted21 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch21 :=
  refute_frontier model stepList 3 branch21 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch22 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted22 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch22 :=
  refute_frontier model stepList 3 branch22 [branch14, branch15, branch16, branch17, branch18, branch19, branch20, branch21]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted14 model stepList, (List.forall_mem_cons.mpr ⟨refuted15 model stepList, (List.forall_mem_cons.mpr ⟨refuted16 model stepList, (List.forall_mem_cons.mpr ⟨refuted17 model stepList, (List.forall_mem_cons.mpr ⟨refuted18 model stepList, (List.forall_mem_cons.mpr ⟨refuted19 model stepList, (List.forall_mem_cons.mpr ⟨refuted20 model stepList, (List.forall_mem_cons.mpr ⟨refuted21 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch23 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 3, -2] : List ℤ).toArray.toVector), (10, ([0, 6, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted23 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch23 :=
  refute_frontier model stepList 3 branch23 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch24 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, -2] : List ℤ).toArray.toVector), (10, ([0, 6, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted24 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch24 :=
  refute_frontier model stepList 3 branch24 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch25 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, -2] : List ℤ).toArray.toVector), (10, ([0, 6, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted25 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch25 :=
  refute_frontier model stepList 3 branch25 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch26 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, -3] : List ℤ).toArray.toVector), (10, ([0, 6, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted26 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch26 :=
  refute_frontier model stepList 3 branch26 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch27 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, -2] : List ℤ).toArray.toVector), (10, ([0, 5, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted27 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch27 :=
  refute_frontier model stepList 3 branch27 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch28 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 3, -2] : List ℤ).toArray.toVector), (10, ([0, 5, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted28 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch28 :=
  refute_frontier model stepList 3 branch28 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch29 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, -2] : List ℤ).toArray.toVector), (10, ([0, 5, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted29 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch29 :=
  refute_frontier model stepList 3 branch29 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch30 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, -3] : List ℤ).toArray.toVector), (10, ([0, 5, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted30 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch30 :=
  refute_frontier model stepList 3 branch30 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch31 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted31 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch31 :=
  refute_frontier model stepList 3 branch31 [branch23, branch24, branch25, branch26, branch27, branch28, branch29, branch30]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted23 model stepList, (List.forall_mem_cons.mpr ⟨refuted24 model stepList, (List.forall_mem_cons.mpr ⟨refuted25 model stepList, (List.forall_mem_cons.mpr ⟨refuted26 model stepList, (List.forall_mem_cons.mpr ⟨refuted27 model stepList, (List.forall_mem_cons.mpr ⟨refuted28 model stepList, (List.forall_mem_cons.mpr ⟨refuted29 model stepList, (List.forall_mem_cons.mpr ⟨refuted30 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch32 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 2, -2] : List ℤ).toArray.toVector), (11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted32 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch32 :=
  refute_frontier model stepList 3 branch32 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch33 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 0] : List ℤ).toArray.toVector), (11, ([0, 3, -1] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted33 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch33 :=
  refute_frontier model stepList 3 branch33 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch34 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 2, -2] : List ℤ).toArray.toVector), (11, ([0, 3, -1] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted34 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch34 :=
  refute_frontier model stepList 3 branch34 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch35 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 3, -1] : List ℤ).toArray.toVector), (11, ([0, 4, 0] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted35 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch35 :=
  refute_frontier model stepList 3 branch35 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch36 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 2, -2] : List ℤ).toArray.toVector), (11, ([0, 4, 0] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted36 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch36 :=
  refute_frontier model stepList 3 branch36 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch37 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -2] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted37 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch37 :=
  refute_frontier model stepList 3 branch37 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch38 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 3, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted38 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch38 :=
  refute_frontier model stepList 3 branch38 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch39 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 0] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted39 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch39 :=
  refute_frontier model stepList 3 branch39 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch40 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted40 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch40 :=
  refute_frontier model stepList 2 branch40 [branch32, branch33, branch34, branch35, branch36, branch37, branch38, branch39]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted32 model stepList, (List.forall_mem_cons.mpr ⟨refuted33 model stepList, (List.forall_mem_cons.mpr ⟨refuted34 model stepList, (List.forall_mem_cons.mpr ⟨refuted35 model stepList, (List.forall_mem_cons.mpr ⟨refuted36 model stepList, (List.forall_mem_cons.mpr ⟨refuted37 model stepList, (List.forall_mem_cons.mpr ⟨refuted38 model stepList, (List.forall_mem_cons.mpr ⟨refuted39 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch41 : CayleyFrontier.State 3 := ⟨[(0, ([2, -1, 0] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([1, -1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted41 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch41 :=
  refute_frontier model stepList 2 branch41 [branch13, branch22, branch31, branch40]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted13 model stepList, (List.forall_mem_cons.mpr ⟨refuted22 model stepList, (List.forall_mem_cons.mpr ⟨refuted31 model stepList, (List.forall_mem_cons.mpr ⟨refuted40 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch42 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 4, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted42 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch42 :=
  refute_frontier model stepList 3 branch42 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch43 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted43 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch43 :=
  refute_frontier model stepList 3 branch43 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch44 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 3, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted44 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch44 :=
  refute_frontier model stepList 3 branch44 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch45 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted45 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch45 :=
  refute_frontier model stepList 3 branch45 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch46 : CayleyFrontier.State 3 := ⟨[(0, ([2, -1, 0] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([1, -1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted46 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch46 :=
  refute_frontier model stepList 3 branch46 [branch42, branch43, branch44, branch45]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted42 model stepList, (List.forall_mem_cons.mpr ⟨refuted43 model stepList, (List.forall_mem_cons.mpr ⟨refuted44 model stepList, (List.forall_mem_cons.mpr ⟨refuted45 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch47 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 4, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted47 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch47 :=
  refute_frontier model stepList 3 branch47 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch48 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 3, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted48 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch48 :=
  refute_frontier model stepList 3 branch48 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch49 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted49 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch49 :=
  refute_frontier model stepList 3 branch49 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch50 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted50 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch50 :=
  refute_frontier model stepList 3 branch50 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch51 : CayleyFrontier.State 3 := ⟨[(0, ([2, -1, 0] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([1, -1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted51 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch51 :=
  refute_frontier model stepList 3 branch51 [branch47, branch48, branch49, branch50]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted47 model stepList, (List.forall_mem_cons.mpr ⟨refuted48 model stepList, (List.forall_mem_cons.mpr ⟨refuted49 model stepList, (List.forall_mem_cons.mpr ⟨refuted50 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch52 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(4, ([0, 2, 2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted52 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch52 :=
  refute_frontier model stepList 3 branch52 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch53 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(4, ([0, 2, -2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted53 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch53 :=
  refute_frontier model stepList 3 branch53 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch54 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted54 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch54 :=
  refute_frontier model stepList 3 branch54 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch55 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted55 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch55 :=
  refute_frontier model stepList 3 branch55 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch56 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -13] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted56 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch56 :=
  refute_frontier model stepList 3 branch56 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch57 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -10] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted57 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch57 :=
  refute_frontier model stepList 3 branch57 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch58 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted58 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch58 :=
  refute_frontier model stepList 3 branch58 [branch54, branch55, branch56, branch57]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted54 model stepList, (List.forall_mem_cons.mpr ⟨refuted55 model stepList, (List.forall_mem_cons.mpr ⟨refuted56 model stepList, (List.forall_mem_cons.mpr ⟨refuted57 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch59 : CayleyFrontier.State 3 := ⟨[(0, ([2, -1, 0] : List ℤ).toArray.toVector)], [(3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted59 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch59 :=
  refute_frontier model stepList 2 branch59 [branch4, branch41, branch46, branch51, branch52, branch53, branch58]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted4 model stepList, (List.forall_mem_cons.mpr ⟨refuted41 model stepList, (List.forall_mem_cons.mpr ⟨refuted46 model stepList, (List.forall_mem_cons.mpr ⟨refuted51 model stepList, (List.forall_mem_cons.mpr ⟨refuted52 model stepList, (List.forall_mem_cons.mpr ⟨refuted53 model stepList, (List.forall_mem_cons.mpr ⟨refuted58 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch60 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 3, -3] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted60 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch60 :=
  refute_frontier model stepList 3 branch60 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch61 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 3, -3] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, -2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted61 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch61 :=
  refute_frontier model stepList 3 branch61 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch62 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted62 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch62 :=
  refute_frontier model stepList 3 branch62 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch63 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted63 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch63 :=
  refute_frontier model stepList 3 branch63 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch64 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, -2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted64 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch64 :=
  refute_frontier model stepList 3 branch64 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch65 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, -2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted65 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch65 :=
  refute_frontier model stepList 3 branch65 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch66 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 3, 1] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted66 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch66 :=
  refute_frontier model stepList 3 branch66 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch67 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 1, -8] : List ℤ).toArray.toVector), (8, ([0, 0, -7] : List ℤ).toArray.toVector), (12, ([0, 1, -6] : List ℤ).toArray.toVector), (10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted67 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch67 :=
  refute_frontier model stepList 3 branch67 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch68 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted68 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch68 :=
  refute_frontier model stepList 3 branch68 [branch67]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted67 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch69 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 0, -9] : List ℤ).toArray.toVector), (8, ([0, 1, -6] : List ℤ).toArray.toVector), (12, ([0, 0, -7] : List ℤ).toArray.toVector), (10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted69 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch69 :=
  refute_frontier model stepList 3 branch69 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch70 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted70 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch70 :=
  refute_frontier model stepList 3 branch70 [branch69]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted69 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch71 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted71 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch71 :=
  refute_frontier model stepList 3 branch71 [branch68, branch70]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted68 model stepList, (List.forall_mem_cons.mpr ⟨refuted70 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch72 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 1, 8] : List ℤ).toArray.toVector), (8, ([0, 0, 5] : List ℤ).toArray.toVector), (12, ([0, 1, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted72 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch72 :=
  refute_frontier model stepList 3 branch72 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch73 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted73 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch73 :=
  refute_frontier model stepList 3 branch73 [branch72]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted72 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch74 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 0, 7] : List ℤ).toArray.toVector), (8, ([0, 1, 6] : List ℤ).toArray.toVector), (12, ([0, 0, 5] : List ℤ).toArray.toVector), (10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted74 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch74 :=
  refute_frontier model stepList 3 branch74 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch75 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted75 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch75 :=
  refute_frontier model stepList 3 branch75 [branch74]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted74 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch76 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted76 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch76 :=
  refute_frontier model stepList 3 branch76 [branch73, branch75]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted73 model stepList, (List.forall_mem_cons.mpr ⟨refuted75 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch77 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 1, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -3] : List ℤ).toArray.toVector), (2, ([0, 0, -4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted77 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch77 :=
  refute_frontier model stepList 3 branch77 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch78 : CayleyFrontier.State 3 := ⟨[(0, ([1, -1, 1] : List ℤ).toArray.toVector)], [(3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted78 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch78 :=
  refute_frontier model stepList 3 branch78 [branch60, branch61, branch62, branch63, branch64, branch65, branch66, branch71, branch76, branch77]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted60 model stepList, (List.forall_mem_cons.mpr ⟨refuted61 model stepList, (List.forall_mem_cons.mpr ⟨refuted62 model stepList, (List.forall_mem_cons.mpr ⟨refuted63 model stepList, (List.forall_mem_cons.mpr ⟨refuted64 model stepList, (List.forall_mem_cons.mpr ⟨refuted65 model stepList, (List.forall_mem_cons.mpr ⟨refuted66 model stepList, (List.forall_mem_cons.mpr ⟨refuted71 model stepList, (List.forall_mem_cons.mpr ⟨refuted76 model stepList, (List.forall_mem_cons.mpr ⟨refuted77 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch79 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted79 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch79 :=
  refute_frontier model stepList 3 branch79 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch80 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted80 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch80 :=
  refute_frontier model stepList 3 branch80 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch81 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted81 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch81 :=
  refute_frontier model stepList 3 branch81 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch82 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted82 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch82 :=
  refute_frontier model stepList 3 branch82 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch83 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted83 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch83 :=
  refute_frontier model stepList 3 branch83 [branch79, branch80, branch81, branch82]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted79 model stepList, (List.forall_mem_cons.mpr ⟨refuted80 model stepList, (List.forall_mem_cons.mpr ⟨refuted81 model stepList, (List.forall_mem_cons.mpr ⟨refuted82 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch84 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted84 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch84 :=
  refute_frontier model stepList 3 branch84 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch85 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 1, 6] : List ℤ).toArray.toVector), (12, ([0, 0, 7] : List ℤ).toArray.toVector), (10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted85 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch85 :=
  refute_frontier model stepList 3 branch85 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch86 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted86 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch86 :=
  refute_frontier model stepList 3 branch86 [branch85]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted85 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch87 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 0, 7] : List ℤ).toArray.toVector), (12, ([0, 1, 6] : List ℤ).toArray.toVector), (10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted87 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch87 :=
  refute_frontier model stepList 3 branch87 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch88 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted88 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch88 :=
  refute_frontier model stepList 3 branch88 [branch87]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted87 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch89 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted89 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch89 :=
  refute_frontier model stepList 3 branch89 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch90 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 1, -6] : List ℤ).toArray.toVector), (12, ([0, 0, -5] : List ℤ).toArray.toVector), (10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted90 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch90 :=
  refute_frontier model stepList 3 branch90 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch91 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted91 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch91 :=
  refute_frontier model stepList 3 branch91 [branch90]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted90 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch92 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 0, -5] : List ℤ).toArray.toVector), (12, ([0, 1, -6] : List ℤ).toArray.toVector), (10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted92 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch92 :=
  refute_frontier model stepList 3 branch92 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch93 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted93 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch93 :=
  refute_frontier model stepList 3 branch93 [branch92]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted92 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch94 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted94 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch94 :=
  refute_frontier model stepList 3 branch94 [branch84, branch86, branch88, branch89, branch91, branch93]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted84 model stepList, (List.forall_mem_cons.mpr ⟨refuted86 model stepList, (List.forall_mem_cons.mpr ⟨refuted88 model stepList, (List.forall_mem_cons.mpr ⟨refuted89 model stepList, (List.forall_mem_cons.mpr ⟨refuted91 model stepList, (List.forall_mem_cons.mpr ⟨refuted93 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)

private def branch95 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 6, 0] : List ℤ).toArray.toVector)], [(4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted95 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch95 :=
  refute_frontier model stepList 3 branch95 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch96 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted96 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch96 :=
  refute_frontier model stepList 3 branch96 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch97 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted97 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch97 :=
  refute_frontier model stepList 3 branch97 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch98 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted98 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch98 :=
  refute_frontier model stepList 3 branch98 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch99 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted99 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch99 :=
  refute_frontier model stepList 3 branch99 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch100 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted100 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch100 :=
  refute_frontier model stepList 3 branch100 [branch96, branch97, branch98, branch99]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted96 model stepList, (List.forall_mem_cons.mpr ⟨refuted97 model stepList, (List.forall_mem_cons.mpr ⟨refuted98 model stepList, (List.forall_mem_cons.mpr ⟨refuted99 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch101 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted101 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch101 :=
  refute_frontier model stepList 3 branch101 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch102 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted102 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch102 :=
  refute_frontier model stepList 3 branch102 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch103 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted103 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch103 :=
  refute_frontier model stepList 3 branch103 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch104 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted104 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch104 :=
  refute_frontier model stepList 3 branch104 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch105 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted105 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch105 :=
  refute_frontier model stepList 3 branch105 [branch101, branch102, branch103, branch104]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted101 model stepList, (List.forall_mem_cons.mpr ⟨refuted102 model stepList, (List.forall_mem_cons.mpr ⟨refuted103 model stepList, (List.forall_mem_cons.mpr ⟨refuted104 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch106 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted106 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch106 :=
  refute_frontier model stepList 3 branch106 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch107 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted107 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch107 :=
  refute_frontier model stepList 3 branch107 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch108 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted108 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch108 :=
  refute_frontier model stepList 3 branch108 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch109 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted109 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch109 :=
  refute_frontier model stepList 3 branch109 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch110 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted110 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch110 :=
  refute_frontier model stepList 3 branch110 [branch106, branch107, branch108, branch109]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted106 model stepList, (List.forall_mem_cons.mpr ⟨refuted107 model stepList, (List.forall_mem_cons.mpr ⟨refuted108 model stepList, (List.forall_mem_cons.mpr ⟨refuted109 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch111 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 0, 5] : List ℤ).toArray.toVector), (12, ([0, 1, 6] : List ℤ).toArray.toVector), (10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted111 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch111 :=
  refute_frontier model stepList 3 branch111 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch112 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted112 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch112 :=
  refute_frontier model stepList 3 branch112 [branch111]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted111 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch113 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted113 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch113 :=
  refute_frontier model stepList 3 branch113 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch114 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 1, 6] : List ℤ).toArray.toVector), (12, ([0, 0, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted114 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch114 :=
  refute_frontier model stepList 3 branch114 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch115 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted115 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch115 :=
  refute_frontier model stepList 3 branch115 [branch114]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted114 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch116 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted116 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch116 :=
  refute_frontier model stepList 3 branch116 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch117 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 1, -6] : List ℤ).toArray.toVector), (12, ([0, 0, -7] : List ℤ).toArray.toVector), (10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted117 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch117 :=
  refute_frontier model stepList 3 branch117 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch118 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted118 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch118 :=
  refute_frontier model stepList 3 branch118 [branch117]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted117 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch119 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 0, -7] : List ℤ).toArray.toVector), (12, ([0, 1, -6] : List ℤ).toArray.toVector), (10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted119 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch119 :=
  refute_frontier model stepList 3 branch119 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch120 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted120 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch120 :=
  refute_frontier model stepList 3 branch120 [branch119]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted119 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch121 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted121 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch121 :=
  refute_frontier model stepList 3 branch121 [branch112, branch113, branch115, branch116, branch118, branch120]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted112 model stepList, (List.forall_mem_cons.mpr ⟨refuted113 model stepList, (List.forall_mem_cons.mpr ⟨refuted115 model stepList, (List.forall_mem_cons.mpr ⟨refuted116 model stepList, (List.forall_mem_cons.mpr ⟨refuted118 model stepList, (List.forall_mem_cons.mpr ⟨refuted120 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)

private def branch122 : CayleyFrontier.State 3 := ⟨[(0, ([1, -2, 0] : List ℤ).toArray.toVector)], [(3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted122 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch122 :=
  refute_frontier model stepList 2 branch122 [branch83, branch94, branch95, branch100, branch105, branch110, branch121]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted83 model stepList, (List.forall_mem_cons.mpr ⟨refuted94 model stepList, (List.forall_mem_cons.mpr ⟨refuted95 model stepList, (List.forall_mem_cons.mpr ⟨refuted100 model stepList, (List.forall_mem_cons.mpr ⟨refuted105 model stepList, (List.forall_mem_cons.mpr ⟨refuted110 model stepList, (List.forall_mem_cons.mpr ⟨refuted121 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch123 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 1, 8] : List ℤ).toArray.toVector), (8, ([0, 0, 7] : List ℤ).toArray.toVector), (12, ([0, 1, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted123 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch123 :=
  refute_frontier model stepList 3 branch123 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch124 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted124 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch124 :=
  refute_frontier model stepList 3 branch124 [branch123]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted123 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch125 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 0, 9] : List ℤ).toArray.toVector), (8, ([0, 1, 6] : List ℤ).toArray.toVector), (12, ([0, 0, 7] : List ℤ).toArray.toVector), (10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted125 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch125 :=
  refute_frontier model stepList 3 branch125 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch126 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted126 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch126 :=
  refute_frontier model stepList 3 branch126 [branch125]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted125 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch127 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted127 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch127 :=
  refute_frontier model stepList 3 branch127 [branch124, branch126]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted124 model stepList, (List.forall_mem_cons.mpr ⟨refuted126 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch128 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 3, -1] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted128 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch128 :=
  refute_frontier model stepList 3 branch128 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch129 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -4] : List ℤ).toArray.toVector), (1, ([0, 1, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted129 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch129 :=
  refute_frontier model stepList 3 branch129 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch130 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 0, -7] : List ℤ).toArray.toVector), (8, ([0, 1, -6] : List ℤ).toArray.toVector), (12, ([0, 0, -5] : List ℤ).toArray.toVector), (10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted130 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch130 :=
  refute_frontier model stepList 3 branch130 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch131 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted131 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch131 :=
  refute_frontier model stepList 3 branch131 [branch130]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted130 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch132 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 1, -8] : List ℤ).toArray.toVector), (8, ([0, 0, -5] : List ℤ).toArray.toVector), (12, ([0, 1, -6] : List ℤ).toArray.toVector), (10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted132 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch132 :=
  refute_frontier model stepList 3 branch132 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch133 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted133 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch133 :=
  refute_frontier model stepList 3 branch133 [branch132]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted132 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch134 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted134 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch134 :=
  refute_frontier model stepList 3 branch134 [branch131, branch133]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted131 model stepList, (List.forall_mem_cons.mpr ⟨refuted133 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch135 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 3, 3] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted135 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch135 :=
  refute_frontier model stepList 3 branch135 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch136 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 3, 3] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, 2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted136 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch136 :=
  refute_frontier model stepList 3 branch136 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch137 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted137 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch137 :=
  refute_frontier model stepList 3 branch137 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch138 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted138 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch138 :=
  refute_frontier model stepList 3 branch138 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch139 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted139 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch139 :=
  refute_frontier model stepList 3 branch139 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch140 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, 2] : List ℤ).toArray.toVector), (3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted140 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch140 :=
  refute_frontier model stepList 3 branch140 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch141 : CayleyFrontier.State 3 := ⟨[(0, ([1, -1, -1] : List ℤ).toArray.toVector)], [(3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted141 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch141 :=
  refute_frontier model stepList 3 branch141 [branch127, branch128, branch129, branch134, branch135, branch136, branch137, branch138, branch139, branch140]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted127 model stepList, (List.forall_mem_cons.mpr ⟨refuted128 model stepList, (List.forall_mem_cons.mpr ⟨refuted129 model stepList, (List.forall_mem_cons.mpr ⟨refuted134 model stepList, (List.forall_mem_cons.mpr ⟨refuted135 model stepList, (List.forall_mem_cons.mpr ⟨refuted136 model stepList, (List.forall_mem_cons.mpr ⟨refuted137 model stepList, (List.forall_mem_cons.mpr ⟨refuted138 model stepList, (List.forall_mem_cons.mpr ⟨refuted139 model stepList, (List.forall_mem_cons.mpr ⟨refuted140 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch142 : CayleyFrontier.State 3 := ⟨[], [(3, ([0, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted142 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch142 :=
  refute_frontier model stepList 1 branch142 [branch59, branch78, branch122, branch141]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted59 model stepList, (List.forall_mem_cons.mpr ⟨refuted78 model stepList, (List.forall_mem_cons.mpr ⟨refuted122 model stepList, (List.forall_mem_cons.mpr ⟨refuted141 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch143 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted143 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch143 :=
  refute_frontier model stepList 3 branch143 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch144 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted144 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch144 :=
  refute_frontier model stepList 3 branch144 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch145 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted145 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch145 :=
  refute_frontier model stepList 3 branch145 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch146 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted146 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch146 :=
  refute_frontier model stepList 3 branch146 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch147 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted147 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch147 :=
  refute_frontier model stepList 3 branch147 [branch143, branch144, branch145, branch146]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted143 model stepList, (List.forall_mem_cons.mpr ⟨refuted144 model stepList, (List.forall_mem_cons.mpr ⟨refuted145 model stepList, (List.forall_mem_cons.mpr ⟨refuted146 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch148 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 1, -1] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted148 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch148 :=
  refute_frontier model stepList 3 branch148 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch149 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted149 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch149 :=
  refute_frontier model stepList 3 branch149 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch150 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted150 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch150 :=
  refute_frontier model stepList 3 branch150 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch151 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted151 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch151 :=
  refute_frontier model stepList 3 branch151 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch152 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, -1] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([1, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted152 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch152 :=
  refute_frontier model stepList 3 branch152 [branch148, branch149, branch150, branch151]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted148 model stepList, (List.forall_mem_cons.mpr ⟨refuted149 model stepList, (List.forall_mem_cons.mpr ⟨refuted150 model stepList, (List.forall_mem_cons.mpr ⟨refuted151 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch153 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 7] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted153 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch153 :=
  refute_frontier model stepList 3 branch153 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch154 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 0, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted154 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch154 :=
  refute_frontier model stepList 3 branch154 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch155 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 3] : List ℤ).toArray.toVector), (11, ([0, 0, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted155 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch155 :=
  refute_frontier model stepList 3 branch155 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch156 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted156 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch156 :=
  refute_frontier model stepList 3 branch156 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch157 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 7] : List ℤ).toArray.toVector), (11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted157 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch157 :=
  refute_frontier model stepList 3 branch157 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch158 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 4] : List ℤ).toArray.toVector), (11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted158 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch158 :=
  refute_frontier model stepList 3 branch158 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch159 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 7] : List ℤ).toArray.toVector), (11, ([0, 0, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted159 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch159 :=
  refute_frontier model stepList 3 branch159 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch160 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 3] : List ℤ).toArray.toVector), (11, ([0, 0, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted160 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch160 :=
  refute_frontier model stepList 3 branch160 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch161 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted161 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch161 :=
  refute_frontier model stepList 2 branch161 [branch153, branch154, branch155, branch156, branch157, branch158, branch159, branch160]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted153 model stepList, (List.forall_mem_cons.mpr ⟨refuted154 model stepList, (List.forall_mem_cons.mpr ⟨refuted155 model stepList, (List.forall_mem_cons.mpr ⟨refuted156 model stepList, (List.forall_mem_cons.mpr ⟨refuted157 model stepList, (List.forall_mem_cons.mpr ⟨refuted158 model stepList, (List.forall_mem_cons.mpr ⟨refuted159 model stepList, (List.forall_mem_cons.mpr ⟨refuted160 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch162 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 7] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted162 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch162 :=
  refute_frontier model stepList 3 branch162 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch163 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 4] : List ℤ).toArray.toVector), (11, ([0, 1, 8] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted163 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch163 :=
  refute_frontier model stepList 3 branch163 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch164 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 7] : List ℤ).toArray.toVector), (11, ([0, 1, 8] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted164 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch164 :=
  refute_frontier model stepList 3 branch164 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch165 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 8] : List ℤ).toArray.toVector), (11, ([0, 0, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted165 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch165 :=
  refute_frontier model stepList 3 branch165 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch166 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 7] : List ℤ).toArray.toVector), (11, ([0, 0, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted166 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch166 :=
  refute_frontier model stepList 3 branch166 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch167 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 0, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted167 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch167 :=
  refute_frontier model stepList 3 branch167 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch168 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 8] : List ℤ).toArray.toVector), (11, ([0, 0, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted168 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch168 :=
  refute_frontier model stepList 3 branch168 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch169 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted169 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch169 :=
  refute_frontier model stepList 3 branch169 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch170 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted170 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch170 :=
  refute_frontier model stepList 2 branch170 [branch162, branch163, branch164, branch165, branch166, branch167, branch168, branch169]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted162 model stepList, (List.forall_mem_cons.mpr ⟨refuted163 model stepList, (List.forall_mem_cons.mpr ⟨refuted164 model stepList, (List.forall_mem_cons.mpr ⟨refuted165 model stepList, (List.forall_mem_cons.mpr ⟨refuted166 model stepList, (List.forall_mem_cons.mpr ⟨refuted167 model stepList, (List.forall_mem_cons.mpr ⟨refuted168 model stepList, (List.forall_mem_cons.mpr ⟨refuted169 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch171 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 3, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted171 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch171 :=
  refute_frontier model stepList 3 branch171 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch172 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 3] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted172 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch172 :=
  refute_frontier model stepList 3 branch172 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch173 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted173 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch173 :=
  refute_frontier model stepList 3 branch173 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch174 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 1] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted174 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch174 :=
  refute_frontier model stepList 3 branch174 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch175 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 5] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted175 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch175 :=
  refute_frontier model stepList 3 branch175 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch176 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 3, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 5] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted176 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch176 :=
  refute_frontier model stepList 3 branch176 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch177 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 3] : List ℤ).toArray.toVector), (10, ([0, 1, 5] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted177 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch177 :=
  refute_frontier model stepList 3 branch177 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch178 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 1] : List ℤ).toArray.toVector), (10, ([0, 1, 5] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted178 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch178 :=
  refute_frontier model stepList 3 branch178 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch179 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted179 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch179 :=
  refute_frontier model stepList 3 branch179 [branch171, branch172, branch173, branch174, branch175, branch176, branch177, branch178]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted171 model stepList, (List.forall_mem_cons.mpr ⟨refuted172 model stepList, (List.forall_mem_cons.mpr ⟨refuted173 model stepList, (List.forall_mem_cons.mpr ⟨refuted174 model stepList, (List.forall_mem_cons.mpr ⟨refuted175 model stepList, (List.forall_mem_cons.mpr ⟨refuted176 model stepList, (List.forall_mem_cons.mpr ⟨refuted177 model stepList, (List.forall_mem_cons.mpr ⟨refuted178 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch180 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 3] : List ℤ).toArray.toVector), (10, ([0, -1, 6] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted180 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch180 :=
  refute_frontier model stepList 3 branch180 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch181 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 5] : List ℤ).toArray.toVector), (10, ([0, -1, 6] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted181 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch181 :=
  refute_frontier model stepList 3 branch181 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch182 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -3, 2] : List ℤ).toArray.toVector), (10, ([0, -1, 6] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted182 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch182 :=
  refute_frontier model stepList 3 branch182 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch183 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 1] : List ℤ).toArray.toVector), (10, ([0, -1, 6] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted183 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch183 :=
  refute_frontier model stepList 3 branch183 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch184 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 6] : List ℤ).toArray.toVector), (10, ([0, -1, 5] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted184 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch184 :=
  refute_frontier model stepList 3 branch184 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch185 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 3] : List ℤ).toArray.toVector), (10, ([0, -1, 5] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted185 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch185 :=
  refute_frontier model stepList 3 branch185 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch186 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -3, 2] : List ℤ).toArray.toVector), (10, ([0, -1, 5] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted186 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch186 :=
  refute_frontier model stepList 3 branch186 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch187 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 1] : List ℤ).toArray.toVector), (10, ([0, -1, 5] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted187 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch187 :=
  refute_frontier model stepList 3 branch187 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch188 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted188 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch188 :=
  refute_frontier model stepList 3 branch188 [branch180, branch181, branch182, branch183, branch184, branch185, branch186, branch187]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted180 model stepList, (List.forall_mem_cons.mpr ⟨refuted181 model stepList, (List.forall_mem_cons.mpr ⟨refuted182 model stepList, (List.forall_mem_cons.mpr ⟨refuted183 model stepList, (List.forall_mem_cons.mpr ⟨refuted184 model stepList, (List.forall_mem_cons.mpr ⟨refuted185 model stepList, (List.forall_mem_cons.mpr ⟨refuted186 model stepList, (List.forall_mem_cons.mpr ⟨refuted187 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch189 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, -1] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([1, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted189 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch189 :=
  refute_frontier model stepList 2 branch189 [branch161, branch170, branch179, branch188]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted161 model stepList, (List.forall_mem_cons.mpr ⟨refuted170 model stepList, (List.forall_mem_cons.mpr ⟨refuted179 model stepList, (List.forall_mem_cons.mpr ⟨refuted188 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch190 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted190 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch190 :=
  refute_frontier model stepList 3 branch190 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch191 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 1, -7] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted191 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch191 :=
  refute_frontier model stepList 3 branch191 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch192 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 1, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted192 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch192 :=
  refute_frontier model stepList 3 branch192 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch193 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted193 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch193 :=
  refute_frontier model stepList 3 branch193 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch194 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, -1] : List ℤ).toArray.toVector)], [(5, ([0, -1, 1] : List ℤ).toArray.toVector), (4, ([1, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted194 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch194 :=
  refute_frontier model stepList 3 branch194 [branch190, branch191, branch192, branch193]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted190 model stepList, (List.forall_mem_cons.mpr ⟨refuted191 model stepList, (List.forall_mem_cons.mpr ⟨refuted192 model stepList, (List.forall_mem_cons.mpr ⟨refuted193 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch195 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted195 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch195 :=
  refute_frontier model stepList 3 branch195 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch196 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted196 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch196 :=
  refute_frontier model stepList 3 branch196 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch197 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 4] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted197 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch197 :=
  refute_frontier model stepList 3 branch197 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch198 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 2, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted198 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch198 :=
  refute_frontier model stepList 3 branch198 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch199 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted199 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch199 :=
  refute_frontier model stepList 3 branch199 [branch195, branch196, branch197, branch198]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted195 model stepList, (List.forall_mem_cons.mpr ⟨refuted196 model stepList, (List.forall_mem_cons.mpr ⟨refuted197 model stepList, (List.forall_mem_cons.mpr ⟨refuted198 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch200 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted200 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch200 :=
  refute_frontier model stepList 3 branch200 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch201 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted201 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch201 :=
  refute_frontier model stepList 3 branch201 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch202 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, -1] : List ℤ).toArray.toVector)], [(3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted202 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch202 :=
  refute_frontier model stepList 2 branch202 [branch147, branch152, branch189, branch194, branch199, branch200, branch201]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted147 model stepList, (List.forall_mem_cons.mpr ⟨refuted152 model stepList, (List.forall_mem_cons.mpr ⟨refuted189 model stepList, (List.forall_mem_cons.mpr ⟨refuted194 model stepList, (List.forall_mem_cons.mpr ⟨refuted199 model stepList, (List.forall_mem_cons.mpr ⟨refuted200 model stepList, (List.forall_mem_cons.mpr ⟨refuted201 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch203 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -3] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted203 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch203 :=
  refute_frontier model stepList 3 branch203 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch204 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted204 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch204 :=
  refute_frontier model stepList 3 branch204 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch205 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted205 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch205 :=
  refute_frontier model stepList 3 branch205 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch206 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted206 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch206 :=
  refute_frontier model stepList 3 branch206 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch207 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, 1] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted207 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch207 :=
  refute_frontier model stepList 3 branch207 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch208 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 0, -7] : List ℤ).toArray.toVector), (8, ([0, 1, -4] : List ℤ).toArray.toVector), (12, ([0, 0, -5] : List ℤ).toArray.toVector), (10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted208 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch208 :=
  refute_frontier model stepList 3 branch208 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch209 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted209 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch209 :=
  refute_frontier model stepList 3 branch209 [branch208]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted208 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch210 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 1, -6] : List ℤ).toArray.toVector), (8, ([0, 0, -5] : List ℤ).toArray.toVector), (12, ([0, 1, -4] : List ℤ).toArray.toVector), (10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted210 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch210 :=
  refute_frontier model stepList 3 branch210 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch211 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted211 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch211 :=
  refute_frontier model stepList 3 branch211 [branch210]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted210 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch212 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted212 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch212 :=
  refute_frontier model stepList 3 branch212 [branch209, branch211]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted209 model stepList, (List.forall_mem_cons.mpr ⟨refuted211 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch213 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 0, 9] : List ℤ).toArray.toVector), (8, ([0, 1, 8] : List ℤ).toArray.toVector), (12, ([0, 0, 7] : List ℤ).toArray.toVector), (10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted213 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch213 :=
  refute_frontier model stepList 3 branch213 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch214 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted214 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch214 :=
  refute_frontier model stepList 3 branch214 [branch213]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted213 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch215 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 1, 10] : List ℤ).toArray.toVector), (8, ([0, 0, 7] : List ℤ).toArray.toVector), (12, ([0, 1, 8] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted215 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch215 :=
  refute_frontier model stepList 3 branch215 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch216 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted216 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch216 :=
  refute_frontier model stepList 3 branch216 [branch215]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted215 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch217 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted217 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch217 :=
  refute_frontier model stepList 3 branch217 [branch214, branch216]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted214 model stepList, (List.forall_mem_cons.mpr ⟨refuted216 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch218 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -4] : List ℤ).toArray.toVector), (1, ([0, 1, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted218 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch218 :=
  refute_frontier model stepList 3 branch218 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch219 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted219 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch219 :=
  refute_frontier model stepList 3 branch219 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch220 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted220 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch220 :=
  refute_frontier model stepList 3 branch220 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch221 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector)], [(3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, -1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted221 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch221 :=
  refute_frontier model stepList 3 branch221 [branch203, branch204, branch205, branch206, branch207, branch212, branch217, branch218, branch219, branch220]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted203 model stepList, (List.forall_mem_cons.mpr ⟨refuted204 model stepList, (List.forall_mem_cons.mpr ⟨refuted205 model stepList, (List.forall_mem_cons.mpr ⟨refuted206 model stepList, (List.forall_mem_cons.mpr ⟨refuted207 model stepList, (List.forall_mem_cons.mpr ⟨refuted212 model stepList, (List.forall_mem_cons.mpr ⟨refuted217 model stepList, (List.forall_mem_cons.mpr ⟨refuted218 model stepList, (List.forall_mem_cons.mpr ⟨refuted219 model stepList, (List.forall_mem_cons.mpr ⟨refuted220 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch222 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 1, 8] : List ℤ).toArray.toVector), (8, ([0, 0, 7] : List ℤ).toArray.toVector), (12, ([0, 1, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted222 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch222 :=
  refute_frontier model stepList 3 branch222 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch223 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted223 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch223 :=
  refute_frontier model stepList 3 branch223 [branch222]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted222 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch224 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 0, 9] : List ℤ).toArray.toVector), (8, ([0, 1, 6] : List ℤ).toArray.toVector), (12, ([0, 0, 7] : List ℤ).toArray.toVector), (10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted224 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch224 :=
  refute_frontier model stepList 3 branch224 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch225 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted225 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch225 :=
  refute_frontier model stepList 3 branch225 [branch224]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted224 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch226 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted226 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch226 :=
  refute_frontier model stepList 3 branch226 [branch223, branch225]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted223 model stepList, (List.forall_mem_cons.mpr ⟨refuted225 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch227 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -4] : List ℤ).toArray.toVector), (1, ([0, 1, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 3] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted227 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch227 :=
  refute_frontier model stepList 3 branch227 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch228 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 3, -1] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted228 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch228 :=
  refute_frontier model stepList 3 branch228 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch229 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 0, -7] : List ℤ).toArray.toVector), (8, ([0, 1, -6] : List ℤ).toArray.toVector), (12, ([0, 0, -5] : List ℤ).toArray.toVector), (10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted229 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch229 :=
  refute_frontier model stepList 3 branch229 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch230 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted230 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch230 :=
  refute_frontier model stepList 3 branch230 [branch229]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted229 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch231 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 1, -8] : List ℤ).toArray.toVector), (8, ([0, 0, -5] : List ℤ).toArray.toVector), (12, ([0, 1, -6] : List ℤ).toArray.toVector), (10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted231 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch231 :=
  refute_frontier model stepList 3 branch231 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch232 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted232 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch232 :=
  refute_frontier model stepList 3 branch232 [branch231]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted231 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch233 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted233 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch233 :=
  refute_frontier model stepList 3 branch233 [branch230, branch232]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted230 model stepList, (List.forall_mem_cons.mpr ⟨refuted232 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch234 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 3, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 2, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted234 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch234 :=
  refute_frontier model stepList 3 branch234 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch235 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 3, 3] : List ℤ).toArray.toVector)], [(5, ([0, 2, 4] : List ℤ).toArray.toVector), (4, ([0, 2, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted235 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch235 :=
  refute_frontier model stepList 3 branch235 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch236 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted236 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch236 :=
  refute_frontier model stepList 3 branch236 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch237 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(5, ([0, 2, 3] : List ℤ).toArray.toVector), (4, ([0, 2, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted237 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch237 :=
  refute_frontier model stepList 3 branch237 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch238 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted238 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch238 :=
  refute_frontier model stepList 3 branch238 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch239 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted239 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch239 :=
  refute_frontier model stepList 3 branch239 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch240 : CayleyFrontier.State 3 := ⟨[(0, ([1, -1, -1] : List ℤ).toArray.toVector)], [(3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted240 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch240 :=
  refute_frontier model stepList 3 branch240 [branch226, branch227, branch228, branch233, branch234, branch235, branch236, branch237, branch238, branch239]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted226 model stepList, (List.forall_mem_cons.mpr ⟨refuted227 model stepList, (List.forall_mem_cons.mpr ⟨refuted228 model stepList, (List.forall_mem_cons.mpr ⟨refuted233 model stepList, (List.forall_mem_cons.mpr ⟨refuted234 model stepList, (List.forall_mem_cons.mpr ⟨refuted235 model stepList, (List.forall_mem_cons.mpr ⟨refuted236 model stepList, (List.forall_mem_cons.mpr ⟨refuted237 model stepList, (List.forall_mem_cons.mpr ⟨refuted238 model stepList, (List.forall_mem_cons.mpr ⟨refuted239 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch241 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted241 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch241 :=
  refute_frontier model stepList 3 branch241 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch242 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted242 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch242 :=
  refute_frontier model stepList 3 branch242 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch243 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 13] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted243 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch243 :=
  refute_frontier model stepList 3 branch243 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch244 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 10] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted244 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch244 :=
  refute_frontier model stepList 3 branch244 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch245 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted245 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch245 :=
  refute_frontier model stepList 3 branch245 [branch241, branch242, branch243, branch244]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted241 model stepList, (List.forall_mem_cons.mpr ⟨refuted242 model stepList, (List.forall_mem_cons.mpr ⟨refuted243 model stepList, (List.forall_mem_cons.mpr ⟨refuted244 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch246 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted246 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch246 :=
  refute_frontier model stepList 3 branch246 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch247 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 1, 6] : List ℤ).toArray.toVector), (12, ([0, 0, 7] : List ℤ).toArray.toVector), (10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted247 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch247 :=
  refute_frontier model stepList 3 branch247 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch248 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted248 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch248 :=
  refute_frontier model stepList 3 branch248 [branch247]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted247 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch249 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 0, 7] : List ℤ).toArray.toVector), (12, ([0, 1, 6] : List ℤ).toArray.toVector), (10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted249 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch249 :=
  refute_frontier model stepList 3 branch249 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch250 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted250 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch250 :=
  refute_frontier model stepList 3 branch250 [branch249]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted249 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch251 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted251 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch251 :=
  refute_frontier model stepList 3 branch251 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch252 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 1, -6] : List ℤ).toArray.toVector), (12, ([0, 0, -5] : List ℤ).toArray.toVector), (10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted252 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch252 :=
  refute_frontier model stepList 3 branch252 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch253 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted253 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch253 :=
  refute_frontier model stepList 3 branch253 [branch252]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted252 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch254 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 0, -5] : List ℤ).toArray.toVector), (12, ([0, 1, -6] : List ℤ).toArray.toVector), (10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted254 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch254 :=
  refute_frontier model stepList 3 branch254 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch255 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted255 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch255 :=
  refute_frontier model stepList 3 branch255 [branch254]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted254 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch256 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted256 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch256 :=
  refute_frontier model stepList 3 branch256 [branch246, branch248, branch250, branch251, branch253, branch255]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted246 model stepList, (List.forall_mem_cons.mpr ⟨refuted248 model stepList, (List.forall_mem_cons.mpr ⟨refuted250 model stepList, (List.forall_mem_cons.mpr ⟨refuted251 model stepList, (List.forall_mem_cons.mpr ⟨refuted253 model stepList, (List.forall_mem_cons.mpr ⟨refuted255 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)

private def branch257 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 6] : List ℤ).toArray.toVector)], [(4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted257 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch257 :=
  refute_frontier model stepList 3 branch257 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch258 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted258 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch258 :=
  refute_frontier model stepList 3 branch258 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch259 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted259 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch259 :=
  refute_frontier model stepList 3 branch259 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch260 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -8] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted260 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch260 :=
  refute_frontier model stepList 3 branch260 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch261 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted261 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch261 :=
  refute_frontier model stepList 3 branch261 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch262 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted262 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch262 :=
  refute_frontier model stepList 3 branch262 [branch258, branch259, branch260, branch261]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted258 model stepList, (List.forall_mem_cons.mpr ⟨refuted259 model stepList, (List.forall_mem_cons.mpr ⟨refuted260 model stepList, (List.forall_mem_cons.mpr ⟨refuted261 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch263 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted263 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch263 :=
  refute_frontier model stepList 3 branch263 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch264 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted264 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch264 :=
  refute_frontier model stepList 3 branch264 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch265 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted265 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch265 :=
  refute_frontier model stepList 3 branch265 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch266 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -8] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted266 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch266 :=
  refute_frontier model stepList 3 branch266 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch267 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(4, ([0, 0, -2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted267 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch267 :=
  refute_frontier model stepList 3 branch267 [branch263, branch264, branch265, branch266]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted263 model stepList, (List.forall_mem_cons.mpr ⟨refuted264 model stepList, (List.forall_mem_cons.mpr ⟨refuted265 model stepList, (List.forall_mem_cons.mpr ⟨refuted266 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch268 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted268 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch268 :=
  refute_frontier model stepList 3 branch268 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch269 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted269 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch269 :=
  refute_frontier model stepList 3 branch269 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch270 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 10] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted270 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch270 :=
  refute_frontier model stepList 3 branch270 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch271 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 13] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted271 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch271 :=
  refute_frontier model stepList 3 branch271 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch272 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted272 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch272 :=
  refute_frontier model stepList 3 branch272 [branch268, branch269, branch270, branch271]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted268 model stepList, (List.forall_mem_cons.mpr ⟨refuted269 model stepList, (List.forall_mem_cons.mpr ⟨refuted270 model stepList, (List.forall_mem_cons.mpr ⟨refuted271 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch273 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 1, -4] : List ℤ).toArray.toVector), (12, ([0, 0, -5] : List ℤ).toArray.toVector), (10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted273 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch273 :=
  refute_frontier model stepList 3 branch273 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch274 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted274 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch274 :=
  refute_frontier model stepList 3 branch274 [branch273]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted273 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch275 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted275 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch275 :=
  refute_frontier model stepList 3 branch275 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch276 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 0, -5] : List ℤ).toArray.toVector), (12, ([0, 1, -4] : List ℤ).toArray.toVector), (10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted276 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch276 :=
  refute_frontier model stepList 3 branch276 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch277 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted277 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch277 :=
  refute_frontier model stepList 3 branch277 [branch276]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted276 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch278 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted278 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch278 :=
  refute_frontier model stepList 3 branch278 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch279 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 0, 7] : List ℤ).toArray.toVector), (12, ([0, 1, 8] : List ℤ).toArray.toVector), (10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted279 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch279 :=
  refute_frontier model stepList 3 branch279 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch280 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted280 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch280 :=
  refute_frontier model stepList 3 branch280 [branch279]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted279 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch281 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 1, 8] : List ℤ).toArray.toVector), (12, ([0, 0, 7] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted281 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch281 :=
  refute_frontier model stepList 3 branch281 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch282 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted282 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch282 :=
  refute_frontier model stepList 3 branch282 [branch281]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted281 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch283 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted283 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch283 :=
  refute_frontier model stepList 3 branch283 [branch274, branch275, branch277, branch278, branch280, branch282]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted274 model stepList, (List.forall_mem_cons.mpr ⟨refuted275 model stepList, (List.forall_mem_cons.mpr ⟨refuted277 model stepList, (List.forall_mem_cons.mpr ⟨refuted278 model stepList, (List.forall_mem_cons.mpr ⟨refuted280 model stepList, (List.forall_mem_cons.mpr ⟨refuted282 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)

private def branch284 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector)], [(3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted284 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch284 :=
  refute_frontier model stepList 2 branch284 [branch245, branch256, branch257, branch262, branch267, branch272, branch283]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted245 model stepList, (List.forall_mem_cons.mpr ⟨refuted256 model stepList, (List.forall_mem_cons.mpr ⟨refuted257 model stepList, (List.forall_mem_cons.mpr ⟨refuted262 model stepList, (List.forall_mem_cons.mpr ⟨refuted267 model stepList, (List.forall_mem_cons.mpr ⟨refuted272 model stepList, (List.forall_mem_cons.mpr ⟨refuted283 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch285 : CayleyFrontier.State 3 := ⟨[], [(3, ([0, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted285 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch285 :=
  refute_frontier model stepList 1 branch285 [branch202, branch221, branch240, branch284]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted202 model stepList, (List.forall_mem_cons.mpr ⟨refuted221 model stepList, (List.forall_mem_cons.mpr ⟨refuted240 model stepList, (List.forall_mem_cons.mpr ⟨refuted284 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch286 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 6, 0] : List ℤ).toArray.toVector)], [(5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted286 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch286 :=
  refute_frontier model stepList 3 branch286 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch287 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 6, 0] : List ℤ).toArray.toVector)], [(5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted287 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch287 :=
  refute_frontier model stepList 3 branch287 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch288 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 6] : List ℤ).toArray.toVector)], [(5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted288 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch288 :=
  refute_frontier model stepList 3 branch288 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch289 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 6] : List ℤ).toArray.toVector)], [(5, ([0, -1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted289 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch289 :=
  refute_frontier model stepList 3 branch289 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch290 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 6, 0] : List ℤ).toArray.toVector)], [(5, ([0, 2, 1] : List ℤ).toArray.toVector), (4, ([0, 5, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted290 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch290 :=
  refute_frontier model stepList 3 branch290 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch291 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 6, 0] : List ℤ).toArray.toVector)], [(5, ([0, 2, -1] : List ℤ).toArray.toVector), (4, ([0, 5, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted291 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch291 :=
  refute_frontier model stepList 3 branch291 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch292 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 6] : List ℤ).toArray.toVector)], [(5, ([0, 1, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 5] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted292 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch292 :=
  refute_frontier model stepList 3 branch292 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch293 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 6] : List ℤ).toArray.toVector)], [(5, ([0, -1, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 5] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted293 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch293 :=
  refute_frontier model stepList 3 branch293 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch294 : CayleyFrontier.State 3 := ⟨[(0, ([3, 0, 0] : List ℤ).toArray.toVector)], [(3, ([2, 0, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted294 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch294 :=
  refute_frontier model stepList 3 branch294 [branch286, branch287, branch288, branch289, branch290, branch291, branch292, branch293]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted286 model stepList, (List.forall_mem_cons.mpr ⟨refuted287 model stepList, (List.forall_mem_cons.mpr ⟨refuted288 model stepList, (List.forall_mem_cons.mpr ⟨refuted289 model stepList, (List.forall_mem_cons.mpr ⟨refuted290 model stepList, (List.forall_mem_cons.mpr ⟨refuted291 model stepList, (List.forall_mem_cons.mpr ⟨refuted292 model stepList, (List.forall_mem_cons.mpr ⟨refuted293 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch295 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted295 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch295 :=
  refute_frontier model stepList 3 branch295 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch296 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted296 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch296 :=
  refute_frontier model stepList 3 branch296 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch297 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted297 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch297 :=
  refute_frontier model stepList 3 branch297 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch298 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -8] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted298 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch298 :=
  refute_frontier model stepList 3 branch298 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch299 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted299 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch299 :=
  refute_frontier model stepList 3 branch299 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch300 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted300 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch300 :=
  refute_frontier model stepList 3 branch300 [branch296, branch297, branch298, branch299]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted296 model stepList, (List.forall_mem_cons.mpr ⟨refuted297 model stepList, (List.forall_mem_cons.mpr ⟨refuted298 model stepList, (List.forall_mem_cons.mpr ⟨refuted299 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch301 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 2] : List ℤ).toArray.toVector), (11, ([0, 1, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted301 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch301 :=
  refute_frontier model stepList 3 branch301 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch302 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 1] : List ℤ).toArray.toVector), (11, ([0, 1, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted302 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch302 :=
  refute_frontier model stepList 3 branch302 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch303 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted303 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch303 :=
  refute_frontier model stepList 3 branch303 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch304 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 1] : List ℤ).toArray.toVector), (11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted304 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch304 :=
  refute_frontier model stepList 3 branch304 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch305 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 4, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted305 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch305 :=
  refute_frontier model stepList 3 branch305 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch306 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 2] : List ℤ).toArray.toVector), (11, ([0, 4, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted306 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch306 :=
  refute_frontier model stepList 3 branch306 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch307 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 4, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted307 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch307 :=
  refute_frontier model stepList 3 branch307 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch308 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted308 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch308 :=
  refute_frontier model stepList 3 branch308 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch309 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted309 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch309 :=
  refute_frontier model stepList 2 branch309 [branch301, branch302, branch303, branch304, branch305, branch306, branch307, branch308]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted301 model stepList, (List.forall_mem_cons.mpr ⟨refuted302 model stepList, (List.forall_mem_cons.mpr ⟨refuted303 model stepList, (List.forall_mem_cons.mpr ⟨refuted304 model stepList, (List.forall_mem_cons.mpr ⟨refuted305 model stepList, (List.forall_mem_cons.mpr ⟨refuted306 model stepList, (List.forall_mem_cons.mpr ⟨refuted307 model stepList, (List.forall_mem_cons.mpr ⟨refuted308 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch310 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted310 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch310 :=
  refute_frontier model stepList 3 branch310 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch311 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, 3] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted311 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch311 :=
  refute_frontier model stepList 3 branch311 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch312 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted312 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch312 :=
  refute_frontier model stepList 3 branch312 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch313 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 4, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted313 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch313 :=
  refute_frontier model stepList 3 branch313 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch314 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, 2] : List ℤ).toArray.toVector), (10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted314 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch314 :=
  refute_frontier model stepList 3 branch314 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch315 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, 2] : List ℤ).toArray.toVector), (10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted315 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch315 :=
  refute_frontier model stepList 3 branch315 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch316 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, 3] : List ℤ).toArray.toVector), (10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted316 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch316 :=
  refute_frontier model stepList 3 branch316 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch317 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 4, 2] : List ℤ).toArray.toVector), (10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted317 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch317 :=
  refute_frontier model stepList 3 branch317 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch318 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted318 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch318 :=
  refute_frontier model stepList 3 branch318 [branch310, branch311, branch312, branch313, branch314, branch315, branch316, branch317]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted310 model stepList, (List.forall_mem_cons.mpr ⟨refuted311 model stepList, (List.forall_mem_cons.mpr ⟨refuted312 model stepList, (List.forall_mem_cons.mpr ⟨refuted313 model stepList, (List.forall_mem_cons.mpr ⟨refuted314 model stepList, (List.forall_mem_cons.mpr ⟨refuted315 model stepList, (List.forall_mem_cons.mpr ⟨refuted316 model stepList, (List.forall_mem_cons.mpr ⟨refuted317 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch319 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, -2] : List ℤ).toArray.toVector), (10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted319 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch319 :=
  refute_frontier model stepList 3 branch319 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch320 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, -2] : List ℤ).toArray.toVector), (10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted320 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch320 :=
  refute_frontier model stepList 3 branch320 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch321 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 4, -2] : List ℤ).toArray.toVector), (10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted321 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch321 :=
  refute_frontier model stepList 3 branch321 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch322 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, -3] : List ℤ).toArray.toVector), (10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted322 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch322 :=
  refute_frontier model stepList 3 branch322 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch323 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, -2] : List ℤ).toArray.toVector), (10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted323 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch323 :=
  refute_frontier model stepList 3 branch323 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch324 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, -2] : List ℤ).toArray.toVector), (10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted324 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch324 :=
  refute_frontier model stepList 3 branch324 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch325 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 4, -2] : List ℤ).toArray.toVector), (10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted325 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch325 :=
  refute_frontier model stepList 3 branch325 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch326 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, -3] : List ℤ).toArray.toVector), (10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted326 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch326 :=
  refute_frontier model stepList 3 branch326 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch327 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 6, 0] : List ℤ).toArray.toVector), (3, ([0, 4, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted327 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch327 :=
  refute_frontier model stepList 3 branch327 [branch319, branch320, branch321, branch322, branch323, branch324, branch325, branch326]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted319 model stepList, (List.forall_mem_cons.mpr ⟨refuted320 model stepList, (List.forall_mem_cons.mpr ⟨refuted321 model stepList, (List.forall_mem_cons.mpr ⟨refuted322 model stepList, (List.forall_mem_cons.mpr ⟨refuted323 model stepList, (List.forall_mem_cons.mpr ⟨refuted324 model stepList, (List.forall_mem_cons.mpr ⟨refuted325 model stepList, (List.forall_mem_cons.mpr ⟨refuted326 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch328 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -2] : List ℤ).toArray.toVector), (11, ([0, 1, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted328 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch328 :=
  refute_frontier model stepList 3 branch328 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch329 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 4, -1] : List ℤ).toArray.toVector), (11, ([0, 1, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted329 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch329 :=
  refute_frontier model stepList 3 branch329 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch330 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted330 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch330 :=
  refute_frontier model stepList 3 branch330 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch331 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 4, -1] : List ℤ).toArray.toVector), (11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted331 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch331 :=
  refute_frontier model stepList 3 branch331 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch332 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 4, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted332 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch332 :=
  refute_frontier model stepList 3 branch332 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch333 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 4, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted333 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch333 :=
  refute_frontier model stepList 3 branch333 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch334 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -2] : List ℤ).toArray.toVector), (11, ([0, 4, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted334 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch334 :=
  refute_frontier model stepList 3 branch334 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch335 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 4, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted335 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch335 :=
  refute_frontier model stepList 3 branch335 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch336 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted336 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch336 :=
  refute_frontier model stepList 2 branch336 [branch328, branch329, branch330, branch331, branch332, branch333, branch334, branch335]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted328 model stepList, (List.forall_mem_cons.mpr ⟨refuted329 model stepList, (List.forall_mem_cons.mpr ⟨refuted330 model stepList, (List.forall_mem_cons.mpr ⟨refuted331 model stepList, (List.forall_mem_cons.mpr ⟨refuted332 model stepList, (List.forall_mem_cons.mpr ⟨refuted333 model stepList, (List.forall_mem_cons.mpr ⟨refuted334 model stepList, (List.forall_mem_cons.mpr ⟨refuted335 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch337 : CayleyFrontier.State 3 := ⟨[(0, ([2, 1, 0] : List ℤ).toArray.toVector)], [(5, ([1, 2, 0] : List ℤ).toArray.toVector), (4, ([0, -1, 0] : List ℤ).toArray.toVector), (3, ([1, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted337 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch337 :=
  refute_frontier model stepList 2 branch337 [branch309, branch318, branch327, branch336]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted309 model stepList, (List.forall_mem_cons.mpr ⟨refuted318 model stepList, (List.forall_mem_cons.mpr ⟨refuted327 model stepList, (List.forall_mem_cons.mpr ⟨refuted336 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch338 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted338 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch338 :=
  refute_frontier model stepList 3 branch338 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch339 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 3, 4] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted339 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch339 :=
  refute_frontier model stepList 3 branch339 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch340 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted340 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch340 :=
  refute_frontier model stepList 3 branch340 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch341 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 2, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 4, 2] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted341 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch341 :=
  refute_frontier model stepList 3 branch341 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch342 : CayleyFrontier.State 3 := ⟨[(0, ([2, 1, 0] : List ℤ).toArray.toVector)], [(5, ([1, 1, 1] : List ℤ).toArray.toVector), (4, ([0, -1, 0] : List ℤ).toArray.toVector), (3, ([1, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted342 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch342 :=
  refute_frontier model stepList 3 branch342 [branch338, branch339, branch340, branch341]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted338 model stepList, (List.forall_mem_cons.mpr ⟨refuted339 model stepList, (List.forall_mem_cons.mpr ⟨refuted340 model stepList, (List.forall_mem_cons.mpr ⟨refuted341 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch343 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted343 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch343 :=
  refute_frontier model stepList 3 branch343 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch344 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted344 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch344 :=
  refute_frontier model stepList 3 branch344 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch345 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 2, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted345 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch345 :=
  refute_frontier model stepList 3 branch345 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch346 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 3, -4] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 4, -2] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted346 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch346 :=
  refute_frontier model stepList 3 branch346 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch347 : CayleyFrontier.State 3 := ⟨[(0, ([2, 1, 0] : List ℤ).toArray.toVector)], [(5, ([1, 1, -1] : List ℤ).toArray.toVector), (4, ([0, -1, 0] : List ℤ).toArray.toVector), (3, ([1, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted347 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch347 :=
  refute_frontier model stepList 3 branch347 [branch343, branch344, branch345, branch346]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted343 model stepList, (List.forall_mem_cons.mpr ⟨refuted344 model stepList, (List.forall_mem_cons.mpr ⟨refuted345 model stepList, (List.forall_mem_cons.mpr ⟨refuted346 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch348 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted348 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch348 :=
  refute_frontier model stepList 3 branch348 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch349 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 8] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted349 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch349 :=
  refute_frontier model stepList 3 branch349 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch350 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted350 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch350 :=
  refute_frontier model stepList 3 branch350 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch351 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted351 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch351 :=
  refute_frontier model stepList 3 branch351 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch352 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted352 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch352 :=
  refute_frontier model stepList 3 branch352 [branch348, branch349, branch350, branch351]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted348 model stepList, (List.forall_mem_cons.mpr ⟨refuted349 model stepList, (List.forall_mem_cons.mpr ⟨refuted350 model stepList, (List.forall_mem_cons.mpr ⟨refuted351 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch353 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted353 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch353 :=
  refute_frontier model stepList 3 branch353 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch354 : CayleyFrontier.State 3 := ⟨[(0, ([2, 1, 0] : List ℤ).toArray.toVector)], [(3, ([1, 1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted354 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch354 :=
  refute_frontier model stepList 2 branch354 [branch295, branch300, branch337, branch342, branch347, branch352, branch353]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted295 model stepList, (List.forall_mem_cons.mpr ⟨refuted300 model stepList, (List.forall_mem_cons.mpr ⟨refuted337 model stepList, (List.forall_mem_cons.mpr ⟨refuted342 model stepList, (List.forall_mem_cons.mpr ⟨refuted347 model stepList, (List.forall_mem_cons.mpr ⟨refuted352 model stepList, (List.forall_mem_cons.mpr ⟨refuted353 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch355 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted355 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch355 :=
  refute_frontier model stepList 3 branch355 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch356 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted356 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch356 :=
  refute_frontier model stepList 3 branch356 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch357 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted357 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch357 :=
  refute_frontier model stepList 3 branch357 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch358 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted358 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch358 :=
  refute_frontier model stepList 3 branch358 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch359 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted359 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch359 :=
  refute_frontier model stepList 3 branch359 [branch355, branch356, branch357, branch358]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted355 model stepList, (List.forall_mem_cons.mpr ⟨refuted356 model stepList, (List.forall_mem_cons.mpr ⟨refuted357 model stepList, (List.forall_mem_cons.mpr ⟨refuted358 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch360 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted360 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch360 :=
  refute_frontier model stepList 3 branch360 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch361 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted361 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch361 :=
  refute_frontier model stepList 3 branch361 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch362 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted362 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch362 :=
  refute_frontier model stepList 3 branch362 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch363 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted363 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch363 :=
  refute_frontier model stepList 3 branch363 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch364 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted364 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch364 :=
  refute_frontier model stepList 3 branch364 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch365 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted365 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch365 :=
  refute_frontier model stepList 3 branch365 [branch361, branch362, branch363, branch364]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted361 model stepList, (List.forall_mem_cons.mpr ⟨refuted362 model stepList, (List.forall_mem_cons.mpr ⟨refuted363 model stepList, (List.forall_mem_cons.mpr ⟨refuted364 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch366 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(4, ([0, 1, -3] : List ℤ).toArray.toVector), (3, ([0, 1, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted366 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch366 :=
  refute_frontier model stepList 3 branch366 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch367 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted367 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch367 :=
  refute_frontier model stepList 3 branch367 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch368 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 0, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted368 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch368 :=
  refute_frontier model stepList 3 branch368 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch369 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 0, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted369 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch369 :=
  refute_frontier model stepList 3 branch369 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch370 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted370 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch370 :=
  refute_frontier model stepList 3 branch370 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch371 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, 1] : List ℤ).toArray.toVector)], [(5, ([1, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([1, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted371 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch371 :=
  refute_frontier model stepList 3 branch371 [branch367, branch368, branch369, branch370]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted367 model stepList, (List.forall_mem_cons.mpr ⟨refuted368 model stepList, (List.forall_mem_cons.mpr ⟨refuted369 model stepList, (List.forall_mem_cons.mpr ⟨refuted370 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch372 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 1, 1] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted372 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch372 :=
  refute_frontier model stepList 3 branch372 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch373 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 1] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted373 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch373 :=
  refute_frontier model stepList 3 branch373 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch374 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted374 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch374 :=
  refute_frontier model stepList 3 branch374 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch375 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted375 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch375 :=
  refute_frontier model stepList 3 branch375 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch376 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted376 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch376 :=
  refute_frontier model stepList 3 branch376 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch377 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted377 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch377 :=
  refute_frontier model stepList 3 branch377 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch378 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted378 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch378 :=
  refute_frontier model stepList 3 branch378 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch379 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted379 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch379 :=
  refute_frontier model stepList 3 branch379 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch380 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted380 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch380 :=
  refute_frontier model stepList 2 branch380 [branch372, branch373, branch374, branch375, branch376, branch377, branch378, branch379]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted372 model stepList, (List.forall_mem_cons.mpr ⟨refuted373 model stepList, (List.forall_mem_cons.mpr ⟨refuted374 model stepList, (List.forall_mem_cons.mpr ⟨refuted375 model stepList, (List.forall_mem_cons.mpr ⟨refuted376 model stepList, (List.forall_mem_cons.mpr ⟨refuted377 model stepList, (List.forall_mem_cons.mpr ⟨refuted378 model stepList, (List.forall_mem_cons.mpr ⟨refuted379 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch381 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted381 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch381 :=
  refute_frontier model stepList 3 branch381 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch382 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 9] : List ℤ).toArray.toVector), (11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted382 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch382 :=
  refute_frontier model stepList 3 branch382 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch383 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted383 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch383 :=
  refute_frontier model stepList 3 branch383 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch384 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 9] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted384 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch384 :=
  refute_frontier model stepList 3 branch384 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch385 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 9] : List ℤ).toArray.toVector), (11, ([0, 1, 7] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted385 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch385 :=
  refute_frontier model stepList 3 branch385 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch386 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 1, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted386 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch386 :=
  refute_frontier model stepList 3 branch386 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch387 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted387 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch387 :=
  refute_frontier model stepList 3 branch387 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch388 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, 7] : List ℤ).toArray.toVector), (11, ([0, 1, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted388 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch388 :=
  refute_frontier model stepList 3 branch388 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch389 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted389 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch389 :=
  refute_frontier model stepList 2 branch389 [branch381, branch382, branch383, branch384, branch385, branch386, branch387, branch388]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted381 model stepList, (List.forall_mem_cons.mpr ⟨refuted382 model stepList, (List.forall_mem_cons.mpr ⟨refuted383 model stepList, (List.forall_mem_cons.mpr ⟨refuted384 model stepList, (List.forall_mem_cons.mpr ⟨refuted385 model stepList, (List.forall_mem_cons.mpr ⟨refuted386 model stepList, (List.forall_mem_cons.mpr ⟨refuted387 model stepList, (List.forall_mem_cons.mpr ⟨refuted388 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch390 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 3, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted390 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch390 :=
  refute_frontier model stepList 3 branch390 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch391 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted391 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch391 :=
  refute_frontier model stepList 3 branch391 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch392 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted392 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch392 :=
  refute_frontier model stepList 3 branch392 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch393 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 4] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted393 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch393 :=
  refute_frontier model stepList 3 branch393 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch394 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 1] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted394 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch394 :=
  refute_frontier model stepList 3 branch394 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch395 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 3, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted395 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch395 :=
  refute_frontier model stepList 3 branch395 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch396 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted396 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch396 :=
  refute_frontier model stepList 3 branch396 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch397 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 4] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted397 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch397 :=
  refute_frontier model stepList 3 branch397 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch398 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted398 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch398 :=
  refute_frontier model stepList 3 branch398 [branch390, branch391, branch392, branch393, branch394, branch395, branch396, branch397]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted390 model stepList, (List.forall_mem_cons.mpr ⟨refuted391 model stepList, (List.forall_mem_cons.mpr ⟨refuted392 model stepList, (List.forall_mem_cons.mpr ⟨refuted393 model stepList, (List.forall_mem_cons.mpr ⟨refuted394 model stepList, (List.forall_mem_cons.mpr ⟨refuted395 model stepList, (List.forall_mem_cons.mpr ⟨refuted396 model stepList, (List.forall_mem_cons.mpr ⟨refuted397 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch399 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 6] : List ℤ).toArray.toVector), (10, ([0, -1, 1] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted399 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch399 :=
  refute_frontier model stepList 3 branch399 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch400 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 2] : List ℤ).toArray.toVector), (10, ([0, -1, 1] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted400 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch400 :=
  refute_frontier model stepList 3 branch400 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch401 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -3, 5] : List ℤ).toArray.toVector), (10, ([0, -1, 1] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted401 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch401 :=
  refute_frontier model stepList 3 branch401 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch402 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 4] : List ℤ).toArray.toVector), (10, ([0, -1, 1] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted402 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch402 :=
  refute_frontier model stepList 3 branch402 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch403 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 1] : List ℤ).toArray.toVector), (10, ([0, -1, 2] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted403 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch403 :=
  refute_frontier model stepList 3 branch403 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch404 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 6] : List ℤ).toArray.toVector), (10, ([0, -1, 2] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted404 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch404 :=
  refute_frontier model stepList 3 branch404 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch405 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -3, 5] : List ℤ).toArray.toVector), (10, ([0, -1, 2] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted405 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch405 :=
  refute_frontier model stepList 3 branch405 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch406 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 4] : List ℤ).toArray.toVector), (10, ([0, -1, 2] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted406 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch406 :=
  refute_frontier model stepList 3 branch406 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch407 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 6] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted407 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch407 :=
  refute_frontier model stepList 3 branch407 [branch399, branch400, branch401, branch402, branch403, branch404, branch405, branch406]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted399 model stepList, (List.forall_mem_cons.mpr ⟨refuted400 model stepList, (List.forall_mem_cons.mpr ⟨refuted401 model stepList, (List.forall_mem_cons.mpr ⟨refuted402 model stepList, (List.forall_mem_cons.mpr ⟨refuted403 model stepList, (List.forall_mem_cons.mpr ⟨refuted404 model stepList, (List.forall_mem_cons.mpr ⟨refuted405 model stepList, (List.forall_mem_cons.mpr ⟨refuted406 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch408 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, 1] : List ℤ).toArray.toVector)], [(5, ([1, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([1, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted408 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch408 :=
  refute_frontier model stepList 2 branch408 [branch380, branch389, branch398, branch407]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted380 model stepList, (List.forall_mem_cons.mpr ⟨refuted389 model stepList, (List.forall_mem_cons.mpr ⟨refuted398 model stepList, (List.forall_mem_cons.mpr ⟨refuted407 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch409 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted409 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch409 :=
  refute_frontier model stepList 3 branch409 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch410 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 0, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted410 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch410 :=
  refute_frontier model stepList 3 branch410 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch411 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 0, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted411 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch411 :=
  refute_frontier model stepList 3 branch411 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch412 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 1, -8] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted412 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch412 :=
  refute_frontier model stepList 3 branch412 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch413 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, 1] : List ℤ).toArray.toVector)], [(5, ([1, -1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([1, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted413 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch413 :=
  refute_frontier model stepList 3 branch413 [branch409, branch410, branch411, branch412]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted409 model stepList, (List.forall_mem_cons.mpr ⟨refuted410 model stepList, (List.forall_mem_cons.mpr ⟨refuted411 model stepList, (List.forall_mem_cons.mpr ⟨refuted412 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch414 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, 1] : List ℤ).toArray.toVector)], [(3, ([1, 0, 1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted414 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch414 :=
  refute_frontier model stepList 2 branch414 [branch359, branch360, branch365, branch366, branch371, branch408, branch413]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted359 model stepList, (List.forall_mem_cons.mpr ⟨refuted360 model stepList, (List.forall_mem_cons.mpr ⟨refuted365 model stepList, (List.forall_mem_cons.mpr ⟨refuted366 model stepList, (List.forall_mem_cons.mpr ⟨refuted371 model stepList, (List.forall_mem_cons.mpr ⟨refuted408 model stepList, (List.forall_mem_cons.mpr ⟨refuted413 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch415 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted415 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch415 :=
  refute_frontier model stepList 3 branch415 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch416 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 3, 1] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted416 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch416 :=
  refute_frontier model stepList 3 branch416 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch417 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted417 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch417 :=
  refute_frontier model stepList 3 branch417 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch418 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 4, 0] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted418 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch418 :=
  refute_frontier model stepList 3 branch418 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch419 : CayleyFrontier.State 3 := ⟨[(0, ([2, -1, 0] : List ℤ).toArray.toVector)], [(5, ([1, -1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([1, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted419 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch419 :=
  refute_frontier model stepList 3 branch419 [branch415, branch416, branch417, branch418]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted415 model stepList, (List.forall_mem_cons.mpr ⟨refuted416 model stepList, (List.forall_mem_cons.mpr ⟨refuted417 model stepList, (List.forall_mem_cons.mpr ⟨refuted418 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch420 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 3, 2] : List ℤ).toArray.toVector), (10, ([0, 6, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted420 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch420 :=
  refute_frontier model stepList 3 branch420 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch421 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, 3] : List ℤ).toArray.toVector), (10, ([0, 6, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted421 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch421 :=
  refute_frontier model stepList 3 branch421 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch422 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, 2] : List ℤ).toArray.toVector), (10, ([0, 6, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted422 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch422 :=
  refute_frontier model stepList 3 branch422 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch423 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, 2] : List ℤ).toArray.toVector), (10, ([0, 6, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted423 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch423 :=
  refute_frontier model stepList 3 branch423 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch424 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, 2] : List ℤ).toArray.toVector), (10, ([0, 5, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted424 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch424 :=
  refute_frontier model stepList 3 branch424 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch425 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 3, 2] : List ℤ).toArray.toVector), (10, ([0, 5, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted425 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch425 :=
  refute_frontier model stepList 3 branch425 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch426 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, 3] : List ℤ).toArray.toVector), (10, ([0, 5, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted426 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch426 :=
  refute_frontier model stepList 3 branch426 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch427 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, 2] : List ℤ).toArray.toVector), (10, ([0, 5, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted427 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch427 :=
  refute_frontier model stepList 3 branch427 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch428 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted428 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch428 :=
  refute_frontier model stepList 3 branch428 [branch420, branch421, branch422, branch423, branch424, branch425, branch426, branch427]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted420 model stepList, (List.forall_mem_cons.mpr ⟨refuted421 model stepList, (List.forall_mem_cons.mpr ⟨refuted422 model stepList, (List.forall_mem_cons.mpr ⟨refuted423 model stepList, (List.forall_mem_cons.mpr ⟨refuted424 model stepList, (List.forall_mem_cons.mpr ⟨refuted425 model stepList, (List.forall_mem_cons.mpr ⟨refuted426 model stepList, (List.forall_mem_cons.mpr ⟨refuted427 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch429 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 3, -2] : List ℤ).toArray.toVector), (10, ([0, 6, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted429 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch429 :=
  refute_frontier model stepList 3 branch429 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch430 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, -2] : List ℤ).toArray.toVector), (10, ([0, 6, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted430 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch430 :=
  refute_frontier model stepList 3 branch430 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch431 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, -2] : List ℤ).toArray.toVector), (10, ([0, 6, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted431 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch431 :=
  refute_frontier model stepList 3 branch431 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch432 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, -3] : List ℤ).toArray.toVector), (10, ([0, 6, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted432 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch432 :=
  refute_frontier model stepList 3 branch432 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch433 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, -2] : List ℤ).toArray.toVector), (10, ([0, 5, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted433 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch433 :=
  refute_frontier model stepList 3 branch433 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch434 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 3, -2] : List ℤ).toArray.toVector), (10, ([0, 5, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted434 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch434 :=
  refute_frontier model stepList 3 branch434 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch435 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, -2] : List ℤ).toArray.toVector), (10, ([0, 5, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted435 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch435 :=
  refute_frontier model stepList 3 branch435 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch436 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, -3] : List ℤ).toArray.toVector), (10, ([0, 5, -1] : List ℤ).toArray.toVector), (11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted436 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch436 :=
  refute_frontier model stepList 3 branch436 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch437 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted437 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch437 :=
  refute_frontier model stepList 3 branch437 [branch429, branch430, branch431, branch432, branch433, branch434, branch435, branch436]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted429 model stepList, (List.forall_mem_cons.mpr ⟨refuted430 model stepList, (List.forall_mem_cons.mpr ⟨refuted431 model stepList, (List.forall_mem_cons.mpr ⟨refuted432 model stepList, (List.forall_mem_cons.mpr ⟨refuted433 model stepList, (List.forall_mem_cons.mpr ⟨refuted434 model stepList, (List.forall_mem_cons.mpr ⟨refuted435 model stepList, (List.forall_mem_cons.mpr ⟨refuted436 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch438 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 3] : List ℤ).toArray.toVector), (11, ([0, 4, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted438 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch438 :=
  refute_frontier model stepList 3 branch438 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch439 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 2] : List ℤ).toArray.toVector), (11, ([0, 4, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted439 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch439 :=
  refute_frontier model stepList 3 branch439 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch440 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted440 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch440 :=
  refute_frontier model stepList 3 branch440 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch441 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 3, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted441 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch441 :=
  refute_frontier model stepList 3 branch441 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch442 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 2] : List ℤ).toArray.toVector), (11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted442 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch442 :=
  refute_frontier model stepList 3 branch442 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch443 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 3] : List ℤ).toArray.toVector), (11, ([0, 3, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted443 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch443 :=
  refute_frontier model stepList 3 branch443 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch444 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 4, 3] : List ℤ).toArray.toVector), (11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted444 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch444 :=
  refute_frontier model stepList 3 branch444 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch445 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 3] : List ℤ).toArray.toVector), (11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted445 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch445 :=
  refute_frontier model stepList 3 branch445 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch446 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted446 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch446 :=
  refute_frontier model stepList 2 branch446 [branch438, branch439, branch440, branch441, branch442, branch443, branch444, branch445]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted438 model stepList, (List.forall_mem_cons.mpr ⟨refuted439 model stepList, (List.forall_mem_cons.mpr ⟨refuted440 model stepList, (List.forall_mem_cons.mpr ⟨refuted441 model stepList, (List.forall_mem_cons.mpr ⟨refuted442 model stepList, (List.forall_mem_cons.mpr ⟨refuted443 model stepList, (List.forall_mem_cons.mpr ⟨refuted444 model stepList, (List.forall_mem_cons.mpr ⟨refuted445 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch447 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -2] : List ℤ).toArray.toVector), (11, ([0, 4, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted447 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch447 :=
  refute_frontier model stepList 3 branch447 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch448 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -3] : List ℤ).toArray.toVector), (11, ([0, 4, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted448 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch448 :=
  refute_frontier model stepList 3 branch448 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch449 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -3] : List ℤ).toArray.toVector), (11, ([0, 3, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted449 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch449 :=
  refute_frontier model stepList 3 branch449 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch450 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 4, -3] : List ℤ).toArray.toVector), (11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted450 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch450 :=
  refute_frontier model stepList 3 branch450 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch451 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -3] : List ℤ).toArray.toVector), (11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted451 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch451 :=
  refute_frontier model stepList 3 branch451 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch452 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 4, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted452 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch452 :=
  refute_frontier model stepList 3 branch452 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch453 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 3, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted453 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch453 :=
  refute_frontier model stepList 3 branch453 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch454 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -2] : List ℤ).toArray.toVector), (11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted454 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch454 :=
  refute_frontier model stepList 3 branch454 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch455 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted455 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch455 :=
  refute_frontier model stepList 2 branch455 [branch447, branch448, branch449, branch450, branch451, branch452, branch453, branch454]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted447 model stepList, (List.forall_mem_cons.mpr ⟨refuted448 model stepList, (List.forall_mem_cons.mpr ⟨refuted449 model stepList, (List.forall_mem_cons.mpr ⟨refuted450 model stepList, (List.forall_mem_cons.mpr ⟨refuted451 model stepList, (List.forall_mem_cons.mpr ⟨refuted452 model stepList, (List.forall_mem_cons.mpr ⟨refuted453 model stepList, (List.forall_mem_cons.mpr ⟨refuted454 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch456 : CayleyFrontier.State 3 := ⟨[(0, ([2, -1, 0] : List ℤ).toArray.toVector)], [(5, ([1, -2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([1, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted456 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch456 :=
  refute_frontier model stepList 2 branch456 [branch428, branch437, branch446, branch455]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted428 model stepList, (List.forall_mem_cons.mpr ⟨refuted437 model stepList, (List.forall_mem_cons.mpr ⟨refuted446 model stepList, (List.forall_mem_cons.mpr ⟨refuted455 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch457 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted457 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch457 :=
  refute_frontier model stepList 3 branch457 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch458 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 3, -1] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted458 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch458 :=
  refute_frontier model stepList 3 branch458 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch459 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 4, 0] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted459 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch459 :=
  refute_frontier model stepList 3 branch459 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch460 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 2, -1] : List ℤ).toArray.toVector), (5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted460 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch460 :=
  refute_frontier model stepList 3 branch460 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch461 : CayleyFrontier.State 3 := ⟨[(0, ([2, -1, 0] : List ℤ).toArray.toVector)], [(5, ([1, -1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([1, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted461 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch461 :=
  refute_frontier model stepList 3 branch461 [branch457, branch458, branch459, branch460]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted457 model stepList, (List.forall_mem_cons.mpr ⟨refuted458 model stepList, (List.forall_mem_cons.mpr ⟨refuted459 model stepList, (List.forall_mem_cons.mpr ⟨refuted460 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch462 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted462 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch462 :=
  refute_frontier model stepList 3 branch462 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch463 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted463 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch463 :=
  refute_frontier model stepList 3 branch463 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch464 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted464 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch464 :=
  refute_frontier model stepList 3 branch464 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch465 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted465 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch465 :=
  refute_frontier model stepList 3 branch465 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch466 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -8] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted466 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch466 :=
  refute_frontier model stepList 3 branch466 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch467 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted467 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch467 :=
  refute_frontier model stepList 3 branch467 [branch463, branch464, branch465, branch466]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted463 model stepList, (List.forall_mem_cons.mpr ⟨refuted464 model stepList, (List.forall_mem_cons.mpr ⟨refuted465 model stepList, (List.forall_mem_cons.mpr ⟨refuted466 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch468 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted468 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch468 :=
  refute_frontier model stepList 3 branch468 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch469 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted469 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch469 :=
  refute_frontier model stepList 3 branch469 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch470 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 8] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted470 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch470 :=
  refute_frontier model stepList 3 branch470 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch471 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted471 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch471 :=
  refute_frontier model stepList 3 branch471 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch472 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted472 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch472 :=
  refute_frontier model stepList 3 branch472 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch473 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted473 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch473 :=
  refute_frontier model stepList 3 branch473 [branch469, branch470, branch471, branch472]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted469 model stepList, (List.forall_mem_cons.mpr ⟨refuted470 model stepList, (List.forall_mem_cons.mpr ⟨refuted471 model stepList, (List.forall_mem_cons.mpr ⟨refuted472 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch474 : CayleyFrontier.State 3 := ⟨[(0, ([2, -1, 0] : List ℤ).toArray.toVector)], [(3, ([1, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted474 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch474 :=
  refute_frontier model stepList 2 branch474 [branch419, branch456, branch461, branch462, branch467, branch468, branch473]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted419 model stepList, (List.forall_mem_cons.mpr ⟨refuted456 model stepList, (List.forall_mem_cons.mpr ⟨refuted461 model stepList, (List.forall_mem_cons.mpr ⟨refuted462 model stepList, (List.forall_mem_cons.mpr ⟨refuted467 model stepList, (List.forall_mem_cons.mpr ⟨refuted468 model stepList, (List.forall_mem_cons.mpr ⟨refuted473 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch475 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted475 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch475 :=
  refute_frontier model stepList 3 branch475 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch476 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted476 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch476 :=
  refute_frontier model stepList 3 branch476 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch477 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted477 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch477 :=
  refute_frontier model stepList 3 branch477 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch478 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted478 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch478 :=
  refute_frontier model stepList 3 branch478 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch479 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted479 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch479 :=
  refute_frontier model stepList 3 branch479 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch480 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted480 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch480 :=
  refute_frontier model stepList 3 branch480 [branch476, branch477, branch478, branch479]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted476 model stepList, (List.forall_mem_cons.mpr ⟨refuted477 model stepList, (List.forall_mem_cons.mpr ⟨refuted478 model stepList, (List.forall_mem_cons.mpr ⟨refuted479 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch481 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted481 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch481 :=
  refute_frontier model stepList 3 branch481 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch482 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 0, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted482 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch482 :=
  refute_frontier model stepList 3 branch482 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch483 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted483 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch483 :=
  refute_frontier model stepList 3 branch483 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch484 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 0, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted484 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch484 :=
  refute_frontier model stepList 3 branch484 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch485 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, -1] : List ℤ).toArray.toVector)], [(5, ([1, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([1, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted485 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch485 :=
  refute_frontier model stepList 3 branch485 [branch481, branch482, branch483, branch484]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted481 model stepList, (List.forall_mem_cons.mpr ⟨refuted482 model stepList, (List.forall_mem_cons.mpr ⟨refuted483 model stepList, (List.forall_mem_cons.mpr ⟨refuted484 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch486 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted486 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch486 :=
  refute_frontier model stepList 3 branch486 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch487 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 1, 8] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted487 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch487 :=
  refute_frontier model stepList 3 branch487 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch488 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 0, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted488 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch488 :=
  refute_frontier model stepList 3 branch488 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch489 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 0, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted489 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch489 :=
  refute_frontier model stepList 3 branch489 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch490 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, -1] : List ℤ).toArray.toVector)], [(5, ([1, -1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([1, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted490 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch490 :=
  refute_frontier model stepList 3 branch490 [branch486, branch487, branch488, branch489]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted486 model stepList, (List.forall_mem_cons.mpr ⟨refuted487 model stepList, (List.forall_mem_cons.mpr ⟨refuted488 model stepList, (List.forall_mem_cons.mpr ⟨refuted489 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch491 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 1, -1] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted491 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch491 :=
  refute_frontier model stepList 3 branch491 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch492 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -1] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted492 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch492 :=
  refute_frontier model stepList 3 branch492 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch493 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted493 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch493 :=
  refute_frontier model stepList 3 branch493 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch494 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted494 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch494 :=
  refute_frontier model stepList 3 branch494 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch495 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted495 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch495 :=
  refute_frontier model stepList 3 branch495 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch496 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted496 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch496 :=
  refute_frontier model stepList 3 branch496 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch497 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted497 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch497 :=
  refute_frontier model stepList 3 branch497 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch498 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted498 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch498 :=
  refute_frontier model stepList 3 branch498 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch499 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted499 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch499 :=
  refute_frontier model stepList 2 branch499 [branch491, branch492, branch493, branch494, branch495, branch496, branch497, branch498]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted491 model stepList, (List.forall_mem_cons.mpr ⟨refuted492 model stepList, (List.forall_mem_cons.mpr ⟨refuted493 model stepList, (List.forall_mem_cons.mpr ⟨refuted494 model stepList, (List.forall_mem_cons.mpr ⟨refuted495 model stepList, (List.forall_mem_cons.mpr ⟨refuted496 model stepList, (List.forall_mem_cons.mpr ⟨refuted497 model stepList, (List.forall_mem_cons.mpr ⟨refuted498 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch500 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 3, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted500 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch500 :=
  refute_frontier model stepList 3 branch500 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch501 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 3] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted501 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch501 :=
  refute_frontier model stepList 3 branch501 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch502 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted502 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch502 :=
  refute_frontier model stepList 3 branch502 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch503 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 1] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted503 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch503 :=
  refute_frontier model stepList 3 branch503 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch504 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 5] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted504 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch504 :=
  refute_frontier model stepList 3 branch504 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch505 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 3, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 5] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted505 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch505 :=
  refute_frontier model stepList 3 branch505 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch506 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 3] : List ℤ).toArray.toVector), (10, ([0, 1, 5] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted506 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch506 :=
  refute_frontier model stepList 3 branch506 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch507 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 1] : List ℤ).toArray.toVector), (10, ([0, 1, 5] : List ℤ).toArray.toVector), (11, ([0, 2, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted507 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch507 :=
  refute_frontier model stepList 3 branch507 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch508 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted508 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch508 :=
  refute_frontier model stepList 3 branch508 [branch500, branch501, branch502, branch503, branch504, branch505, branch506, branch507]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted500 model stepList, (List.forall_mem_cons.mpr ⟨refuted501 model stepList, (List.forall_mem_cons.mpr ⟨refuted502 model stepList, (List.forall_mem_cons.mpr ⟨refuted503 model stepList, (List.forall_mem_cons.mpr ⟨refuted504 model stepList, (List.forall_mem_cons.mpr ⟨refuted505 model stepList, (List.forall_mem_cons.mpr ⟨refuted506 model stepList, (List.forall_mem_cons.mpr ⟨refuted507 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch509 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 3] : List ℤ).toArray.toVector), (10, ([0, -1, 6] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted509 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch509 :=
  refute_frontier model stepList 3 branch509 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch510 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 5] : List ℤ).toArray.toVector), (10, ([0, -1, 6] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted510 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch510 :=
  refute_frontier model stepList 3 branch510 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch511 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -3, 2] : List ℤ).toArray.toVector), (10, ([0, -1, 6] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted511 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch511 :=
  refute_frontier model stepList 3 branch511 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch512 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 1] : List ℤ).toArray.toVector), (10, ([0, -1, 6] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted512 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch512 :=
  refute_frontier model stepList 3 branch512 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch513 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 6] : List ℤ).toArray.toVector), (10, ([0, -1, 5] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted513 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch513 :=
  refute_frontier model stepList 3 branch513 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch514 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 3] : List ℤ).toArray.toVector), (10, ([0, -1, 5] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted514 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch514 :=
  refute_frontier model stepList 3 branch514 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch515 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -3, 2] : List ℤ).toArray.toVector), (10, ([0, -1, 5] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted515 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch515 :=
  refute_frontier model stepList 3 branch515 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch516 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 1] : List ℤ).toArray.toVector), (10, ([0, -1, 5] : List ℤ).toArray.toVector), (11, ([0, -2, 2] : List ℤ).toArray.toVector), (0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted516 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch516 :=
  refute_frontier model stepList 3 branch516 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch517 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(0, ([0, -1, 2] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted517 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch517 :=
  refute_frontier model stepList 3 branch517 [branch509, branch510, branch511, branch512, branch513, branch514, branch515, branch516]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted509 model stepList, (List.forall_mem_cons.mpr ⟨refuted510 model stepList, (List.forall_mem_cons.mpr ⟨refuted511 model stepList, (List.forall_mem_cons.mpr ⟨refuted512 model stepList, (List.forall_mem_cons.mpr ⟨refuted513 model stepList, (List.forall_mem_cons.mpr ⟨refuted514 model stepList, (List.forall_mem_cons.mpr ⟨refuted515 model stepList, (List.forall_mem_cons.mpr ⟨refuted516 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch518 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -9] : List ℤ).toArray.toVector), (11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted518 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch518 :=
  refute_frontier model stepList 3 branch518 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch519 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted519 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch519 :=
  refute_frontier model stepList 3 branch519 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch520 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -9] : List ℤ).toArray.toVector), (11, ([0, 1, -7] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted520 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch520 :=
  refute_frontier model stepList 3 branch520 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch521 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -6] : List ℤ).toArray.toVector), (11, ([0, 1, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted521 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch521 :=
  refute_frontier model stepList 3 branch521 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch522 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -7] : List ℤ).toArray.toVector), (11, ([0, 1, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted522 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch522 :=
  refute_frontier model stepList 3 branch522 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch523 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -9] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted523 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch523 :=
  refute_frontier model stepList 3 branch523 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch524 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -6] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted524 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch524 :=
  refute_frontier model stepList 3 branch524 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch525 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -9] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted525 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch525 :=
  refute_frontier model stepList 3 branch525 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch526 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(0, ([0, 0, -4] : List ℤ).toArray.toVector), (5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted526 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch526 :=
  refute_frontier model stepList 2 branch526 [branch518, branch519, branch520, branch521, branch522, branch523, branch524, branch525]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted518 model stepList, (List.forall_mem_cons.mpr ⟨refuted519 model stepList, (List.forall_mem_cons.mpr ⟨refuted520 model stepList, (List.forall_mem_cons.mpr ⟨refuted521 model stepList, (List.forall_mem_cons.mpr ⟨refuted522 model stepList, (List.forall_mem_cons.mpr ⟨refuted523 model stepList, (List.forall_mem_cons.mpr ⟨refuted524 model stepList, (List.forall_mem_cons.mpr ⟨refuted525 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch527 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, -1] : List ℤ).toArray.toVector)], [(5, ([1, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([1, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted527 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch527 :=
  refute_frontier model stepList 2 branch527 [branch499, branch508, branch517, branch526]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted499 model stepList, (List.forall_mem_cons.mpr ⟨refuted508 model stepList, (List.forall_mem_cons.mpr ⟨refuted517 model stepList, (List.forall_mem_cons.mpr ⟨refuted526 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch528 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted528 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch528 :=
  refute_frontier model stepList 3 branch528 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch529 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted529 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch529 :=
  refute_frontier model stepList 3 branch529 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch530 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted530 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch530 :=
  refute_frontier model stepList 3 branch530 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch531 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted531 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch531 :=
  refute_frontier model stepList 3 branch531 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch532 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 0] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted532 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch532 :=
  refute_frontier model stepList 3 branch532 [branch528, branch529, branch530, branch531]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted528 model stepList, (List.forall_mem_cons.mpr ⟨refuted529 model stepList, (List.forall_mem_cons.mpr ⟨refuted530 model stepList, (List.forall_mem_cons.mpr ⟨refuted531 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch533 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 1, 1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted533 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch533 :=
  refute_frontier model stepList 3 branch533 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch534 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, -1] : List ℤ).toArray.toVector)], [(3, ([1, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted534 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch534 :=
  refute_frontier model stepList 2 branch534 [branch475, branch480, branch485, branch490, branch527, branch532, branch533]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted475 model stepList, (List.forall_mem_cons.mpr ⟨refuted480 model stepList, (List.forall_mem_cons.mpr ⟨refuted485 model stepList, (List.forall_mem_cons.mpr ⟨refuted490 model stepList, (List.forall_mem_cons.mpr ⟨refuted527 model stepList, (List.forall_mem_cons.mpr ⟨refuted532 model stepList, (List.forall_mem_cons.mpr ⟨refuted533 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch535 : CayleyFrontier.State 3 := ⟨[], [(3, ([-1, 0, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted535 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch535 :=
  refute_frontier model stepList 1 branch535 [branch294, branch354, branch414, branch474, branch534]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted294 model stepList, (List.forall_mem_cons.mpr ⟨refuted354 model stepList, (List.forall_mem_cons.mpr ⟨refuted414 model stepList, (List.forall_mem_cons.mpr ⟨refuted474 model stepList, (List.forall_mem_cons.mpr ⟨refuted534 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)

private def branch536 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted536 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch536 :=
  refute_frontier model stepList 3 branch536 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch537 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted537 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch537 :=
  refute_frontier model stepList 3 branch537 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch538 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted538 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch538 :=
  refute_frontier model stepList 3 branch538 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch539 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted539 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch539 :=
  refute_frontier model stepList 3 branch539 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch540 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 10] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted540 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch540 :=
  refute_frontier model stepList 3 branch540 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch541 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 13] : List ℤ).toArray.toVector), (0, ([0, 0, 9] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted541 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch541 :=
  refute_frontier model stepList 3 branch541 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch542 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted542 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch542 :=
  refute_frontier model stepList 3 branch542 [branch538, branch539, branch540, branch541]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted538 model stepList, (List.forall_mem_cons.mpr ⟨refuted539 model stepList, (List.forall_mem_cons.mpr ⟨refuted540 model stepList, (List.forall_mem_cons.mpr ⟨refuted541 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch543 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted543 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch543 :=
  refute_frontier model stepList 3 branch543 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch544 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted544 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch544 :=
  refute_frontier model stepList 3 branch544 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch545 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 4, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted545 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch545 :=
  refute_frontier model stepList 3 branch545 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch546 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(11, ([0, 2, 1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, -1] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted546 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch546 :=
  refute_frontier model stepList 3 branch546 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch547 : CayleyFrontier.State 3 := ⟨[(0, ([2, 1, 0] : List ℤ).toArray.toVector)], [(5, ([0, -1, 1] : List ℤ).toArray.toVector), (4, ([1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted547 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch547 :=
  refute_frontier model stepList 3 branch547 [branch543, branch544, branch545, branch546]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted543 model stepList, (List.forall_mem_cons.mpr ⟨refuted544 model stepList, (List.forall_mem_cons.mpr ⟨refuted545 model stepList, (List.forall_mem_cons.mpr ⟨refuted546 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch548 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted548 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch548 :=
  refute_frontier model stepList 3 branch548 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch549 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, 3] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted549 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch549 :=
  refute_frontier model stepList 3 branch549 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch550 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted550 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch550 :=
  refute_frontier model stepList 3 branch550 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch551 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 4, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted551 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch551 :=
  refute_frontier model stepList 3 branch551 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch552 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, 2] : List ℤ).toArray.toVector), (10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted552 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch552 :=
  refute_frontier model stepList 3 branch552 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch553 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, 2] : List ℤ).toArray.toVector), (10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted553 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch553 :=
  refute_frontier model stepList 3 branch553 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch554 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, 3] : List ℤ).toArray.toVector), (10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted554 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch554 :=
  refute_frontier model stepList 3 branch554 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch555 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 4, 2] : List ℤ).toArray.toVector), (10, ([0, 2, 1] : List ℤ).toArray.toVector), (11, ([0, 5, 2] : List ℤ).toArray.toVector), (0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted555 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch555 :=
  refute_frontier model stepList 3 branch555 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch556 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(0, ([0, 5, 1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted556 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch556 :=
  refute_frontier model stepList 3 branch556 [branch548, branch549, branch550, branch551, branch552, branch553, branch554, branch555]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted548 model stepList, (List.forall_mem_cons.mpr ⟨refuted549 model stepList, (List.forall_mem_cons.mpr ⟨refuted550 model stepList, (List.forall_mem_cons.mpr ⟨refuted551 model stepList, (List.forall_mem_cons.mpr ⟨refuted552 model stepList, (List.forall_mem_cons.mpr ⟨refuted553 model stepList, (List.forall_mem_cons.mpr ⟨refuted554 model stepList, (List.forall_mem_cons.mpr ⟨refuted555 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch557 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, -2] : List ℤ).toArray.toVector), (10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted557 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch557 :=
  refute_frontier model stepList 3 branch557 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch558 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 2, -2] : List ℤ).toArray.toVector), (10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted558 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch558 :=
  refute_frontier model stepList 3 branch558 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch559 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 4, -2] : List ℤ).toArray.toVector), (10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted559 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch559 :=
  refute_frontier model stepList 3 branch559 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch560 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, -3] : List ℤ).toArray.toVector), (10, ([0, 1, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted560 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch560 :=
  refute_frontier model stepList 3 branch560 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch561 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 1, -2] : List ℤ).toArray.toVector), (10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted561 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch561 :=
  refute_frontier model stepList 3 branch561 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch562 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 6, -2] : List ℤ).toArray.toVector), (10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted562 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch562 :=
  refute_frontier model stepList 3 branch562 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch563 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 4, -2] : List ℤ).toArray.toVector), (10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted563 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch563 :=
  refute_frontier model stepList 3 branch563 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch564 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(12, ([0, 5, -3] : List ℤ).toArray.toVector), (10, ([0, 2, -1] : List ℤ).toArray.toVector), (11, ([0, 5, -2] : List ℤ).toArray.toVector), (0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted564 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch564 :=
  refute_frontier model stepList 3 branch564 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch565 : CayleyFrontier.State 3 := ⟨[(0, ([1, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 7, 0] : List ℤ).toArray.toVector)], [(0, ([0, 5, -1] : List ℤ).toArray.toVector), (5, ([0, 5, 0] : List ℤ).toArray.toVector), (4, ([0, 4, 0] : List ℤ).toArray.toVector), (3, ([0, 6, 0] : List ℤ).toArray.toVector), (2, ([0, 3, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted565 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch565 :=
  refute_frontier model stepList 3 branch565 [branch557, branch558, branch559, branch560, branch561, branch562, branch563, branch564]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted557 model stepList, (List.forall_mem_cons.mpr ⟨refuted558 model stepList, (List.forall_mem_cons.mpr ⟨refuted559 model stepList, (List.forall_mem_cons.mpr ⟨refuted560 model stepList, (List.forall_mem_cons.mpr ⟨refuted561 model stepList, (List.forall_mem_cons.mpr ⟨refuted562 model stepList, (List.forall_mem_cons.mpr ⟨refuted563 model stepList, (List.forall_mem_cons.mpr ⟨refuted564 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch566 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 3, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted566 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch566 :=
  refute_frontier model stepList 3 branch566 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch567 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 2] : List ℤ).toArray.toVector), (11, ([0, 3, 4] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted567 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch567 :=
  refute_frontier model stepList 3 branch567 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch568 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 3, 4] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted568 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch568 :=
  refute_frontier model stepList 3 branch568 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch569 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 2, 3] : List ℤ).toArray.toVector), (11, ([0, 3, 4] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted569 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch569 :=
  refute_frontier model stepList 3 branch569 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch570 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 3, 4] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted570 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch570 :=
  refute_frontier model stepList 3 branch570 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch571 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 2, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted571 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch571 :=
  refute_frontier model stepList 3 branch571 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch572 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 3, 4] : List ℤ).toArray.toVector), (11, ([0, 2, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted572 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch572 :=
  refute_frontier model stepList 3 branch572 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch573 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted573 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch573 :=
  refute_frontier model stepList 3 branch573 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch574 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted574 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch574 :=
  refute_frontier model stepList 2 branch574 [branch566, branch567, branch568, branch569, branch570, branch571, branch572, branch573]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted566 model stepList, (List.forall_mem_cons.mpr ⟨refuted567 model stepList, (List.forall_mem_cons.mpr ⟨refuted568 model stepList, (List.forall_mem_cons.mpr ⟨refuted569 model stepList, (List.forall_mem_cons.mpr ⟨refuted570 model stepList, (List.forall_mem_cons.mpr ⟨refuted571 model stepList, (List.forall_mem_cons.mpr ⟨refuted572 model stepList, (List.forall_mem_cons.mpr ⟨refuted573 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch575 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 3, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted575 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch575 :=
  refute_frontier model stepList 3 branch575 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch576 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 2, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted576 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch576 :=
  refute_frontier model stepList 3 branch576 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch577 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 3, -4] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted577 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch577 :=
  refute_frontier model stepList 3 branch577 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch578 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 2, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted578 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch578 :=
  refute_frontier model stepList 3 branch578 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch579 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 3, -4] : List ℤ).toArray.toVector), (11, ([0, 2, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted579 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch579 :=
  refute_frontier model stepList 3 branch579 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch580 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -2] : List ℤ).toArray.toVector), (11, ([0, 3, -4] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted580 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch580 :=
  refute_frontier model stepList 3 branch580 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch581 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 3, -4] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted581 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch581 :=
  refute_frontier model stepList 3 branch581 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch582 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(10, ([0, 2, -3] : List ℤ).toArray.toVector), (11, ([0, 3, -4] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted582 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch582 :=
  refute_frontier model stepList 3 branch582 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch583 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, -1] : List ℤ).toArray.toVector), (1, ([0, 5, -2] : List ℤ).toArray.toVector)], [(0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 4, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted583 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch583 :=
  refute_frontier model stepList 2 branch583 [branch575, branch576, branch577, branch578, branch579, branch580, branch581, branch582]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted575 model stepList, (List.forall_mem_cons.mpr ⟨refuted576 model stepList, (List.forall_mem_cons.mpr ⟨refuted577 model stepList, (List.forall_mem_cons.mpr ⟨refuted578 model stepList, (List.forall_mem_cons.mpr ⟨refuted579 model stepList, (List.forall_mem_cons.mpr ⟨refuted580 model stepList, (List.forall_mem_cons.mpr ⟨refuted581 model stepList, (List.forall_mem_cons.mpr ⟨refuted582 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch584 : CayleyFrontier.State 3 := ⟨[(0, ([2, 1, 0] : List ℤ).toArray.toVector)], [(5, ([0, -2, 0] : List ℤ).toArray.toVector), (4, ([1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted584 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch584 :=
  refute_frontier model stepList 2 branch584 [branch556, branch565, branch574, branch583]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted556 model stepList, (List.forall_mem_cons.mpr ⟨refuted565 model stepList, (List.forall_mem_cons.mpr ⟨refuted574 model stepList, (List.forall_mem_cons.mpr ⟨refuted583 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch585 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted585 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch585 :=
  refute_frontier model stepList 3 branch585 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch586 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted586 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch586 :=
  refute_frontier model stepList 3 branch586 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch587 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 2, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted587 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch587 :=
  refute_frontier model stepList 3 branch587 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch588 : CayleyFrontier.State 3 := ⟨[(0, ([1, 3, 1] : List ℤ).toArray.toVector), (1, ([0, 5, 2] : List ℤ).toArray.toVector)], [(11, ([0, 4, -1] : List ℤ).toArray.toVector), (0, ([0, 4, 0] : List ℤ).toArray.toVector), (5, ([0, 4, 1] : List ℤ).toArray.toVector), (4, ([0, 3, 1] : List ℤ).toArray.toVector), (3, ([0, 4, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted588 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch588 :=
  refute_frontier model stepList 3 branch588 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch589 : CayleyFrontier.State 3 := ⟨[(0, ([2, 1, 0] : List ℤ).toArray.toVector)], [(5, ([0, -1, -1] : List ℤ).toArray.toVector), (4, ([1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted589 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch589 :=
  refute_frontier model stepList 3 branch589 [branch585, branch586, branch587, branch588]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted585 model stepList, (List.forall_mem_cons.mpr ⟨refuted586 model stepList, (List.forall_mem_cons.mpr ⟨refuted587 model stepList, (List.forall_mem_cons.mpr ⟨refuted588 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch590 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted590 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch590 :=
  refute_frontier model stepList 3 branch590 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch591 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted591 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch591 :=
  refute_frontier model stepList 3 branch591 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch592 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -13] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted592 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch592 :=
  refute_frontier model stepList 3 branch592 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch593 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -10] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted593 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch593 :=
  refute_frontier model stepList 3 branch593 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch594 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -4] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted594 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch594 :=
  refute_frontier model stepList 3 branch594 [branch590, branch591, branch592, branch593]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted590 model stepList, (List.forall_mem_cons.mpr ⟨refuted591 model stepList, (List.forall_mem_cons.mpr ⟨refuted592 model stepList, (List.forall_mem_cons.mpr ⟨refuted593 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch595 : CayleyFrontier.State 3 := ⟨[(0, ([2, 1, 0] : List ℤ).toArray.toVector)], [(3, ([0, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted595 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch595 :=
  refute_frontier model stepList 2 branch595 [branch536, branch537, branch542, branch547, branch584, branch589, branch594]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted536 model stepList, (List.forall_mem_cons.mpr ⟨refuted537 model stepList, (List.forall_mem_cons.mpr ⟨refuted542 model stepList, (List.forall_mem_cons.mpr ⟨refuted547 model stepList, (List.forall_mem_cons.mpr ⟨refuted584 model stepList, (List.forall_mem_cons.mpr ⟨refuted589 model stepList, (List.forall_mem_cons.mpr ⟨refuted594 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch596 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 2] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted596 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch596 :=
  refute_frontier model stepList 3 branch596 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch597 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted597 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch597 :=
  refute_frontier model stepList 3 branch597 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch598 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 4] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted598 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch598 :=
  refute_frontier model stepList 3 branch598 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch599 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 2, 3] : List ℤ).toArray.toVector), (0, ([0, 3, 3] : List ℤ).toArray.toVector), (5, ([0, 3, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted599 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch599 :=
  refute_frontier model stepList 3 branch599 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch600 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted600 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch600 :=
  refute_frontier model stepList 3 branch600 [branch596, branch597, branch598, branch599]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted596 model stepList, (List.forall_mem_cons.mpr ⟨refuted597 model stepList, (List.forall_mem_cons.mpr ⟨refuted598 model stepList, (List.forall_mem_cons.mpr ⟨refuted599 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch601 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 7] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted601 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch601 :=
  refute_frontier model stepList 3 branch601 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch602 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 0, 7] : List ℤ).toArray.toVector), (12, ([0, 1, 8] : List ℤ).toArray.toVector), (10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted602 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch602 :=
  refute_frontier model stepList 3 branch602 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch603 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted603 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch603 :=
  refute_frontier model stepList 3 branch603 [branch602]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted602 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch604 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 1, 8] : List ℤ).toArray.toVector), (12, ([0, 0, 7] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted604 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch604 :=
  refute_frontier model stepList 3 branch604 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch605 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted605 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch605 :=
  refute_frontier model stepList 3 branch605 [branch604]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted604 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch606 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 1, -4] : List ℤ).toArray.toVector), (12, ([0, 0, -5] : List ℤ).toArray.toVector), (10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted606 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch606 :=
  refute_frontier model stepList 3 branch606 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch607 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted607 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch607 :=
  refute_frontier model stepList 3 branch607 [branch606]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted606 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch608 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted608 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch608 :=
  refute_frontier model stepList 3 branch608 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch609 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 0, -5] : List ℤ).toArray.toVector), (12, ([0, 1, -4] : List ℤ).toArray.toVector), (10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted609 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch609 :=
  refute_frontier model stepList 3 branch609 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch610 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted610 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch610 :=
  refute_frontier model stepList 3 branch610 [branch609]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted609 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch611 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted611 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch611 :=
  refute_frontier model stepList 3 branch611 [branch601, branch603, branch605, branch607, branch608, branch610]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted601 model stepList, (List.forall_mem_cons.mpr ⟨refuted603 model stepList, (List.forall_mem_cons.mpr ⟨refuted605 model stepList, (List.forall_mem_cons.mpr ⟨refuted607 model stepList, (List.forall_mem_cons.mpr ⟨refuted608 model stepList, (List.forall_mem_cons.mpr ⟨refuted610 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)

private def branch612 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 6, 0] : List ℤ).toArray.toVector)], [(4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 5, 0] : List ℤ).toArray.toVector), (2, ([0, 4, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted612 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch612 :=
  refute_frontier model stepList 3 branch612 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch613 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 0, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted613 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch613 :=
  refute_frontier model stepList 3 branch613 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch614 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted614 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch614 :=
  refute_frontier model stepList 3 branch614 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch615 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 3, 1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted615 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch615 :=
  refute_frontier model stepList 3 branch615 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch616 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted616 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch616 :=
  refute_frontier model stepList 3 branch616 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch617 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted617 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch617 :=
  refute_frontier model stepList 3 branch617 [branch613, branch614, branch615, branch616]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted613 model stepList, (List.forall_mem_cons.mpr ⟨refuted614 model stepList, (List.forall_mem_cons.mpr ⟨refuted615 model stepList, (List.forall_mem_cons.mpr ⟨refuted616 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch618 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted618 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch618 :=
  refute_frontier model stepList 3 branch618 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch619 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 0, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted619 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch619 :=
  refute_frontier model stepList 3 branch619 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch620 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted620 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch620 :=
  refute_frontier model stepList 3 branch620 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch621 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -1] : List ℤ).toArray.toVector), (5, ([0, 3, 0] : List ℤ).toArray.toVector), (4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted621 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch621 :=
  refute_frontier model stepList 3 branch621 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch622 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(4, ([0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted622 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch622 :=
  refute_frontier model stepList 3 branch622 [branch618, branch619, branch620, branch621]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted618 model stepList, (List.forall_mem_cons.mpr ⟨refuted619 model stepList, (List.forall_mem_cons.mpr ⟨refuted620 model stepList, (List.forall_mem_cons.mpr ⟨refuted621 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch623 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted623 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch623 :=
  refute_frontier model stepList 3 branch623 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch624 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted624 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch624 :=
  refute_frontier model stepList 3 branch624 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch625 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 2, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted625 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch625 :=
  refute_frontier model stepList 3 branch625 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch626 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -4] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted626 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch626 :=
  refute_frontier model stepList 3 branch626 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch627 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 3, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted627 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch627 :=
  refute_frontier model stepList 3 branch627 [branch623, branch624, branch625, branch626]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted623 model stepList, (List.forall_mem_cons.mpr ⟨refuted624 model stepList, (List.forall_mem_cons.mpr ⟨refuted625 model stepList, (List.forall_mem_cons.mpr ⟨refuted626 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch628 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 1, 4] : List ℤ).toArray.toVector), (12, ([0, 0, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted628 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch628 :=
  refute_frontier model stepList 3 branch628 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch629 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted629 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch629 :=
  refute_frontier model stepList 3 branch629 [branch628]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted628 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch630 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 0, 5] : List ℤ).toArray.toVector), (12, ([0, 1, 4] : List ℤ).toArray.toVector), (10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted630 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch630 :=
  refute_frontier model stepList 3 branch630 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch631 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted631 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch631 :=
  refute_frontier model stepList 3 branch631 [branch630]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted630 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch632 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted632 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch632 :=
  refute_frontier model stepList 3 branch632 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch633 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted633 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch633 :=
  refute_frontier model stepList 3 branch633 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch634 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 1, -8] : List ℤ).toArray.toVector), (12, ([0, 0, -7] : List ℤ).toArray.toVector), (10, ([0, 1, -6] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted634 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch634 :=
  refute_frontier model stepList 3 branch634 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch635 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted635 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch635 :=
  refute_frontier model stepList 3 branch635 [branch634]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted634 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch636 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 0, -7] : List ℤ).toArray.toVector), (12, ([0, 1, -8] : List ℤ).toArray.toVector), (10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted636 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch636 :=
  refute_frontier model stepList 3 branch636 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch637 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted637 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch637 :=
  refute_frontier model stepList 3 branch637 [branch636]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted636 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch638 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted638 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch638 :=
  refute_frontier model stepList 3 branch638 [branch629, branch631, branch632, branch633, branch635, branch637]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted629 model stepList, (List.forall_mem_cons.mpr ⟨refuted631 model stepList, (List.forall_mem_cons.mpr ⟨refuted632 model stepList, (List.forall_mem_cons.mpr ⟨refuted633 model stepList, (List.forall_mem_cons.mpr ⟨refuted635 model stepList, (List.forall_mem_cons.mpr ⟨refuted637 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)

private def branch639 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector)], [(3, ([0, -1, 0] : List ℤ).toArray.toVector), (2, ([0, -2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted639 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch639 :=
  refute_frontier model stepList 2 branch639 [branch600, branch611, branch612, branch617, branch622, branch627, branch638]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted600 model stepList, (List.forall_mem_cons.mpr ⟨refuted611 model stepList, (List.forall_mem_cons.mpr ⟨refuted612 model stepList, (List.forall_mem_cons.mpr ⟨refuted617 model stepList, (List.forall_mem_cons.mpr ⟨refuted622 model stepList, (List.forall_mem_cons.mpr ⟨refuted627 model stepList, (List.forall_mem_cons.mpr ⟨refuted638 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch640 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(5, ([0, 2, 3] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted640 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch640 :=
  refute_frontier model stepList 3 branch640 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch641 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(5, ([0, 1, 2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, 2] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted641 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch641 :=
  refute_frontier model stepList 3 branch641 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch642 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 3] : List ℤ).toArray.toVector)], [(5, ([0, 2, 4] : List ℤ).toArray.toVector), (4, ([0, 1, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 3] : List ℤ).toArray.toVector), (2, ([0, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted642 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch642 :=
  refute_frontier model stepList 3 branch642 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch643 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 3] : List ℤ).toArray.toVector)], [(5, ([0, 1, 3] : List ℤ).toArray.toVector), (4, ([0, 1, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 3] : List ℤ).toArray.toVector), (2, ([0, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted643 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch643 :=
  refute_frontier model stepList 3 branch643 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch644 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 1, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted644 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch644 :=
  refute_frontier model stepList 3 branch644 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch645 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 1, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 3] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted645 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch645 :=
  refute_frontier model stepList 3 branch645 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch646 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 0, 7] : List ℤ).toArray.toVector), (8, ([0, 1, 4] : List ℤ).toArray.toVector), (12, ([0, 0, 5] : List ℤ).toArray.toVector), (10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted646 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch646 :=
  refute_frontier model stepList 3 branch646 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch647 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted647 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch647 :=
  refute_frontier model stepList 3 branch647 [branch646]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted646 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch648 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 1, 6] : List ℤ).toArray.toVector), (8, ([0, 0, 5] : List ℤ).toArray.toVector), (12, ([0, 1, 4] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted648 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch648 :=
  refute_frontier model stepList 3 branch648 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch649 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted649 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch649 :=
  refute_frontier model stepList 3 branch649 [branch648]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted648 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch650 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted650 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch650 :=
  refute_frontier model stepList 3 branch650 [branch647, branch649]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted647 model stepList, (List.forall_mem_cons.mpr ⟨refuted649 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch651 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 1, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -3] : List ℤ).toArray.toVector), (2, ([0, 0, -4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted651 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch651 :=
  refute_frontier model stepList 3 branch651 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch652 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, -1] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 2, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted652 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch652 :=
  refute_frontier model stepList 3 branch652 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch653 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 1, -10] : List ℤ).toArray.toVector), (8, ([0, 0, -7] : List ℤ).toArray.toVector), (12, ([0, 1, -8] : List ℤ).toArray.toVector), (10, ([0, 1, -6] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted653 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch653 :=
  refute_frontier model stepList 3 branch653 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch654 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -6] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted654 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch654 :=
  refute_frontier model stepList 3 branch654 [branch653]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted653 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch655 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 0, -9] : List ℤ).toArray.toVector), (8, ([0, 1, -8] : List ℤ).toArray.toVector), (12, ([0, 0, -7] : List ℤ).toArray.toVector), (10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted655 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch655 :=
  refute_frontier model stepList 3 branch655 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch656 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted656 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch656 :=
  refute_frontier model stepList 3 branch656 [branch655]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted655 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch657 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -2] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted657 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch657 :=
  refute_frontier model stepList 3 branch657 [branch654, branch656]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted654 model stepList, (List.forall_mem_cons.mpr ⟨refuted656 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch658 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector)], [(3, ([0, -1, 0] : List ℤ).toArray.toVector), (2, ([0, -1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted658 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch658 :=
  refute_frontier model stepList 3 branch658 [branch640, branch641, branch642, branch643, branch644, branch645, branch650, branch651, branch652, branch657]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted640 model stepList, (List.forall_mem_cons.mpr ⟨refuted641 model stepList, (List.forall_mem_cons.mpr ⟨refuted642 model stepList, (List.forall_mem_cons.mpr ⟨refuted643 model stepList, (List.forall_mem_cons.mpr ⟨refuted644 model stepList, (List.forall_mem_cons.mpr ⟨refuted645 model stepList, (List.forall_mem_cons.mpr ⟨refuted650 model stepList, (List.forall_mem_cons.mpr ⟨refuted651 model stepList, (List.forall_mem_cons.mpr ⟨refuted652 model stepList, (List.forall_mem_cons.mpr ⟨refuted657 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch659 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(5, ([0, 1, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted659 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch659 :=
  refute_frontier model stepList 3 branch659 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch660 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(5, ([0, 2, -3] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 2, -2] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted660 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch660 :=
  refute_frontier model stepList 3 branch660 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch661 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, 1] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 2, 1] : List ℤ).toArray.toVector), (2, ([0, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted661 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch661 :=
  refute_frontier model stepList 3 branch661 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch662 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 0, 9] : List ℤ).toArray.toVector), (8, ([0, 1, 8] : List ℤ).toArray.toVector), (12, ([0, 0, 7] : List ℤ).toArray.toVector), (10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted662 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch662 :=
  refute_frontier model stepList 3 branch662 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch663 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 5] : List ℤ).toArray.toVector), (11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted663 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch663 :=
  refute_frontier model stepList 3 branch663 [branch662]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted662 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch664 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 1, 10] : List ℤ).toArray.toVector), (8, ([0, 0, 7] : List ℤ).toArray.toVector), (12, ([0, 1, 8] : List ℤ).toArray.toVector), (10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted664 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch664 :=
  refute_frontier model stepList 3 branch664 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch665 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 6] : List ℤ).toArray.toVector), (11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted665 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch665 :=
  refute_frontier model stepList 3 branch665 [branch664]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted664 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch666 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted666 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch666 :=
  refute_frontier model stepList 3 branch666 [branch663, branch665]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted663 model stepList, (List.forall_mem_cons.mpr ⟨refuted665 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch667 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 0, -7] : List ℤ).toArray.toVector), (8, ([0, 1, -4] : List ℤ).toArray.toVector), (12, ([0, 0, -5] : List ℤ).toArray.toVector), (10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted667 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch667 :=
  refute_frontier model stepList 3 branch667 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch668 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -3] : List ℤ).toArray.toVector), (11, ([0, 1, -2] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted668 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch668 :=
  refute_frontier model stepList 3 branch668 [branch667]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted667 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch669 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 1, -6] : List ℤ).toArray.toVector), (8, ([0, 0, -5] : List ℤ).toArray.toVector), (12, ([0, 1, -4] : List ℤ).toArray.toVector), (10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted669 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch669 :=
  refute_frontier model stepList 3 branch669 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch670 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -2] : List ℤ).toArray.toVector), (11, ([0, 0, -3] : List ℤ).toArray.toVector), (0, ([0, 0, -2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted670 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch670 :=
  refute_frontier model stepList 3 branch670 [branch669]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted669 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch671 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 2] : List ℤ).toArray.toVector), (2, ([0, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted671 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch671 :=
  refute_frontier model stepList 3 branch671 [branch668, branch670]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted668 model stepList, (List.forall_mem_cons.mpr ⟨refuted670 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch672 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, -4] : List ℤ).toArray.toVector), (1, ([0, 1, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, 2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, 3] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted672 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch672 :=
  refute_frontier model stepList 3 branch672 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch673 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -3] : List ℤ).toArray.toVector)], [(5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 1, -1] : List ℤ).toArray.toVector), (3, ([0, 2, -3] : List ℤ).toArray.toVector), (2, ([0, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted673 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch673 :=
  refute_frontier model stepList 3 branch673 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch674 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -3] : List ℤ).toArray.toVector)], [(5, ([0, 2, -4] : List ℤ).toArray.toVector), (4, ([0, 1, -1] : List ℤ).toArray.toVector), (3, ([0, 2, -3] : List ℤ).toArray.toVector), (2, ([0, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted674 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch674 :=
  refute_frontier model stepList 3 branch674 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch675 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -3] : List ℤ).toArray.toVector), (4, ([0, 1, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted675 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch675 :=
  refute_frontier model stepList 3 branch675 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch676 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 1, -1] : List ℤ).toArray.toVector), (3, ([0, 1, -3] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted676 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch676 :=
  refute_frontier model stepList 3 branch676 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch677 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector)], [(3, ([0, -1, 0] : List ℤ).toArray.toVector), (2, ([0, -1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted677 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch677 :=
  refute_frontier model stepList 3 branch677 [branch659, branch660, branch661, branch666, branch671, branch672, branch673, branch674, branch675, branch676]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted659 model stepList, (List.forall_mem_cons.mpr ⟨refuted660 model stepList, (List.forall_mem_cons.mpr ⟨refuted661 model stepList, (List.forall_mem_cons.mpr ⟨refuted666 model stepList, (List.forall_mem_cons.mpr ⟨refuted671 model stepList, (List.forall_mem_cons.mpr ⟨refuted672 model stepList, (List.forall_mem_cons.mpr ⟨refuted673 model stepList, (List.forall_mem_cons.mpr ⟨refuted674 model stepList, (List.forall_mem_cons.mpr ⟨refuted675 model stepList, (List.forall_mem_cons.mpr ⟨refuted676 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch678 : CayleyFrontier.State 3 := ⟨[], [(3, ([0, -1, 0] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted678 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch678 :=
  refute_frontier model stepList 1 branch678 [branch595, branch639, branch658, branch677]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted595 model stepList, (List.forall_mem_cons.mpr ⟨refuted639 model stepList, (List.forall_mem_cons.mpr ⟨refuted658 model stepList, (List.forall_mem_cons.mpr ⟨refuted677 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch679 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -2] : List ℤ).toArray.toVector), (0, ([0, 3, -1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted679 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch679 :=
  refute_frontier model stepList 3 branch679 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch680 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted680 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch680 :=
  refute_frontier model stepList 3 branch680 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch681 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 2, -2] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted681 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch681 :=
  refute_frontier model stepList 3 branch681 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch682 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted682 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch682 :=
  refute_frontier model stepList 3 branch682 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch683 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 4, 1] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted683 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch683 :=
  refute_frontier model stepList 3 branch683 [branch679, branch680, branch681, branch682]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted679 model stepList, (List.forall_mem_cons.mpr ⟨refuted680 model stepList, (List.forall_mem_cons.mpr ⟨refuted681 model stepList, (List.forall_mem_cons.mpr ⟨refuted682 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch684 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted684 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch684 :=
  refute_frontier model stepList 3 branch684 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch685 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted685 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch685 :=
  refute_frontier model stepList 3 branch685 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch686 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 1, 1] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted686 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch686 :=
  refute_frontier model stepList 3 branch686 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch687 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted687 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch687 :=
  refute_frontier model stepList 3 branch687 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch688 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted688 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch688 :=
  refute_frontier model stepList 3 branch688 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch689 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted689 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch689 :=
  refute_frontier model stepList 3 branch689 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch690 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, 1] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([1, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted690 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch690 :=
  refute_frontier model stepList 3 branch690 [branch686, branch687, branch688, branch689]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted686 model stepList, (List.forall_mem_cons.mpr ⟨refuted687 model stepList, (List.forall_mem_cons.mpr ⟨refuted688 model stepList, (List.forall_mem_cons.mpr ⟨refuted689 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch691 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 1, 6] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted691 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch691 :=
  refute_frontier model stepList 3 branch691 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch692 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 0, 5] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted692 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch692 :=
  refute_frontier model stepList 3 branch692 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch693 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 1, 7] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted693 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch693 :=
  refute_frontier model stepList 3 branch693 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch694 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(11, ([0, 1, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 4] : List ℤ).toArray.toVector), (5, ([0, 1, 4] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted694 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch694 :=
  refute_frontier model stepList 3 branch694 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch695 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, 1] : List ℤ).toArray.toVector)], [(5, ([0, -1, -1] : List ℤ).toArray.toVector), (4, ([1, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted695 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch695 :=
  refute_frontier model stepList 3 branch695 [branch691, branch692, branch693, branch694]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted691 model stepList, (List.forall_mem_cons.mpr ⟨refuted692 model stepList, (List.forall_mem_cons.mpr ⟨refuted693 model stepList, (List.forall_mem_cons.mpr ⟨refuted694 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch696 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -7] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted696 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch696 :=
  refute_frontier model stepList 3 branch696 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch697 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 0, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted697 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch697 :=
  refute_frontier model stepList 3 branch697 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch698 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted698 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch698 :=
  refute_frontier model stepList 3 branch698 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch699 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -3] : List ℤ).toArray.toVector), (11, ([0, 0, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted699 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch699 :=
  refute_frontier model stepList 3 branch699 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch700 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -7] : List ℤ).toArray.toVector), (11, ([0, 0, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted700 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch700 :=
  refute_frontier model stepList 3 branch700 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch701 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -3] : List ℤ).toArray.toVector), (11, ([0, 0, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted701 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch701 :=
  refute_frontier model stepList 3 branch701 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch702 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -7] : List ℤ).toArray.toVector), (11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted702 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch702 :=
  refute_frontier model stepList 3 branch702 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch703 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -4] : List ℤ).toArray.toVector), (11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted703 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch703 :=
  refute_frontier model stepList 3 branch703 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch704 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 5] : List ℤ).toArray.toVector)], [(0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted704 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch704 :=
  refute_frontier model stepList 2 branch704 [branch696, branch697, branch698, branch699, branch700, branch701, branch702, branch703]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted696 model stepList, (List.forall_mem_cons.mpr ⟨refuted697 model stepList, (List.forall_mem_cons.mpr ⟨refuted698 model stepList, (List.forall_mem_cons.mpr ⟨refuted699 model stepList, (List.forall_mem_cons.mpr ⟨refuted700 model stepList, (List.forall_mem_cons.mpr ⟨refuted701 model stepList, (List.forall_mem_cons.mpr ⟨refuted702 model stepList, (List.forall_mem_cons.mpr ⟨refuted703 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch705 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 3, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted705 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch705 :=
  refute_frontier model stepList 3 branch705 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch706 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted706 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch706 :=
  refute_frontier model stepList 3 branch706 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch707 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 2] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted707 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch707 :=
  refute_frontier model stepList 3 branch707 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch708 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 4] : List ℤ).toArray.toVector), (10, ([0, 1, 1] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted708 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch708 :=
  refute_frontier model stepList 3 branch708 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch709 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 1] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted709 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch709 :=
  refute_frontier model stepList 3 branch709 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch710 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 3, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted710 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch710 :=
  refute_frontier model stepList 3 branch710 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch711 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted711 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch711 :=
  refute_frontier model stepList 3 branch711 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch712 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, 2, 4] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 2, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted712 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch712 :=
  refute_frontier model stepList 3 branch712 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch713 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(0, ([0, 1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted713 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch713 :=
  refute_frontier model stepList 3 branch713 [branch705, branch706, branch707, branch708, branch709, branch710, branch711, branch712]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted705 model stepList, (List.forall_mem_cons.mpr ⟨refuted706 model stepList, (List.forall_mem_cons.mpr ⟨refuted707 model stepList, (List.forall_mem_cons.mpr ⟨refuted708 model stepList, (List.forall_mem_cons.mpr ⟨refuted709 model stepList, (List.forall_mem_cons.mpr ⟨refuted710 model stepList, (List.forall_mem_cons.mpr ⟨refuted711 model stepList, (List.forall_mem_cons.mpr ⟨refuted712 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch714 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 6] : List ℤ).toArray.toVector), (10, ([0, -1, 1] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted714 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch714 :=
  refute_frontier model stepList 3 branch714 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch715 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 2] : List ℤ).toArray.toVector), (10, ([0, -1, 1] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted715 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch715 :=
  refute_frontier model stepList 3 branch715 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch716 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -3, 5] : List ℤ).toArray.toVector), (10, ([0, -1, 1] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted716 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch716 :=
  refute_frontier model stepList 3 branch716 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch717 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 4] : List ℤ).toArray.toVector), (10, ([0, -1, 1] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted717 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch717 :=
  refute_frontier model stepList 3 branch717 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch718 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 1] : List ℤ).toArray.toVector), (10, ([0, -1, 2] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted718 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch718 :=
  refute_frontier model stepList 3 branch718 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch719 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 6] : List ℤ).toArray.toVector), (10, ([0, -1, 2] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted719 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch719 :=
  refute_frontier model stepList 3 branch719 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch720 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -3, 5] : List ℤ).toArray.toVector), (10, ([0, -1, 2] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted720 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch720 :=
  refute_frontier model stepList 3 branch720 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch721 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(12, ([0, -2, 4] : List ℤ).toArray.toVector), (10, ([0, -1, 2] : List ℤ).toArray.toVector), (11, ([0, -2, 5] : List ℤ).toArray.toVector), (0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [8, 6, 7, 9]⟩
private theorem refuted721 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch721 :=
  refute_frontier model stepList 3 branch721 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch722 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (2, ([0, 0, 7] : List ℤ).toArray.toVector)], [(0, ([0, -1, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 5] : List ℤ).toArray.toVector), (4, ([0, 0, 4] : List ℤ).toArray.toVector), (3, ([0, 0, 6] : List ℤ).toArray.toVector), (2, ([0, 0, 3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted722 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch722 :=
  refute_frontier model stepList 3 branch722 [branch714, branch715, branch716, branch717, branch718, branch719, branch720, branch721]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted714 model stepList, (List.forall_mem_cons.mpr ⟨refuted715 model stepList, (List.forall_mem_cons.mpr ⟨refuted716 model stepList, (List.forall_mem_cons.mpr ⟨refuted717 model stepList, (List.forall_mem_cons.mpr ⟨refuted718 model stepList, (List.forall_mem_cons.mpr ⟨refuted719 model stepList, (List.forall_mem_cons.mpr ⟨refuted720 model stepList, (List.forall_mem_cons.mpr ⟨refuted721 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch723 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -7] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted723 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch723 :=
  refute_frontier model stepList 3 branch723 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch724 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -7] : List ℤ).toArray.toVector), (11, ([0, 0, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted724 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch724 :=
  refute_frontier model stepList 3 branch724 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch725 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -8] : List ℤ).toArray.toVector), (11, ([0, 0, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted725 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch725 :=
  refute_frontier model stepList 3 branch725 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch726 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 0, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted726 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch726 :=
  refute_frontier model stepList 3 branch726 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch727 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted727 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch727 :=
  refute_frontier model stepList 3 branch727 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch728 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 1, -8] : List ℤ).toArray.toVector), (11, ([0, 0, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted728 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch728 :=
  refute_frontier model stepList 3 branch728 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch729 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -4] : List ℤ).toArray.toVector), (11, ([0, 1, -8] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted729 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch729 :=
  refute_frontier model stepList 3 branch729 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch730 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(10, ([0, 0, -7] : List ℤ).toArray.toVector), (11, ([0, 1, -8] : List ℤ).toArray.toVector), (0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted730 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch730 :=
  refute_frontier model stepList 3 branch730 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch731 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -5] : List ℤ).toArray.toVector)], [(0, ([0, 1, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted731 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch731 :=
  refute_frontier model stepList 2 branch731 [branch723, branch724, branch725, branch726, branch727, branch728, branch729, branch730]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted723 model stepList, (List.forall_mem_cons.mpr ⟨refuted724 model stepList, (List.forall_mem_cons.mpr ⟨refuted725 model stepList, (List.forall_mem_cons.mpr ⟨refuted726 model stepList, (List.forall_mem_cons.mpr ⟨refuted727 model stepList, (List.forall_mem_cons.mpr ⟨refuted728 model stepList, (List.forall_mem_cons.mpr ⟨refuted729 model stepList, (List.forall_mem_cons.mpr ⟨refuted730 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch732 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, 1] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([1, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted732 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch732 :=
  refute_frontier model stepList 2 branch732 [branch704, branch713, branch722, branch731]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted704 model stepList, (List.forall_mem_cons.mpr ⟨refuted713 model stepList, (List.forall_mem_cons.mpr ⟨refuted722 model stepList, (List.forall_mem_cons.mpr ⟨refuted731 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch733 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 1, -2] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted733 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch733 :=
  refute_frontier model stepList 3 branch733 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch734 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 1, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted734 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch734 :=
  refute_frontier model stepList 3 branch734 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch735 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 2, -3] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted735 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch735 :=
  refute_frontier model stepList 3 branch735 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch736 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(11, ([0, 3, -4] : List ℤ).toArray.toVector), (0, ([0, 3, -3] : List ℤ).toArray.toVector), (5, ([0, 3, -2] : List ℤ).toArray.toVector), (4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted736 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch736 :=
  refute_frontier model stepList 3 branch736 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch737 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 0] : List ℤ).toArray.toVector), (1, ([0, 4, -1] : List ℤ).toArray.toVector)], [(4, ([0, 3, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted737 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch737 :=
  refute_frontier model stepList 3 branch737 [branch733, branch734, branch735, branch736]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted733 model stepList, (List.forall_mem_cons.mpr ⟨refuted734 model stepList, (List.forall_mem_cons.mpr ⟨refuted735 model stepList, (List.forall_mem_cons.mpr ⟨refuted736 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch738 : CayleyFrontier.State 3 := ⟨[(0, ([2, 0, 1] : List ℤ).toArray.toVector)], [(3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted738 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch738 :=
  refute_frontier model stepList 2 branch738 [branch683, branch684, branch685, branch690, branch695, branch732, branch737]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted683 model stepList, (List.forall_mem_cons.mpr ⟨refuted684 model stepList, (List.forall_mem_cons.mpr ⟨refuted685 model stepList, (List.forall_mem_cons.mpr ⟨refuted690 model stepList, (List.forall_mem_cons.mpr ⟨refuted695 model stepList, (List.forall_mem_cons.mpr ⟨refuted732 model stepList, (List.forall_mem_cons.mpr ⟨refuted737 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch739 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted739 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch739 :=
  refute_frontier model stepList 3 branch739 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch740 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted740 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch740 :=
  refute_frontier model stepList 3 branch740 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch741 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 3] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted741 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch741 :=
  refute_frontier model stepList 3 branch741 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch742 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted742 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch742 :=
  refute_frontier model stepList 3 branch742 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch743 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted743 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch743 :=
  refute_frontier model stepList 3 branch743 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch744 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, 2] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, 1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted744 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch744 :=
  refute_frontier model stepList 3 branch744 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch745 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 0, 7] : List ℤ).toArray.toVector), (8, ([0, 1, 4] : List ℤ).toArray.toVector), (12, ([0, 0, 5] : List ℤ).toArray.toVector), (10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted745 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch745 :=
  refute_frontier model stepList 3 branch745 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch746 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted746 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch746 :=
  refute_frontier model stepList 3 branch746 [branch745]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted745 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch747 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 1, 6] : List ℤ).toArray.toVector), (8, ([0, 0, 5] : List ℤ).toArray.toVector), (12, ([0, 1, 4] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted747 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch747 :=
  refute_frontier model stepList 3 branch747 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch748 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted748 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch748 :=
  refute_frontier model stepList 3 branch748 [branch747]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted747 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch749 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted749 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch749 :=
  refute_frontier model stepList 3 branch749 [branch746, branch748]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted746 model stepList, (List.forall_mem_cons.mpr ⟨refuted748 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch750 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 3, -1] : List ℤ).toArray.toVector)], [(5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted750 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch750 :=
  refute_frontier model stepList 3 branch750 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch751 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 1, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted751 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch751 :=
  refute_frontier model stepList 3 branch751 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch752 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 1, -10] : List ℤ).toArray.toVector), (8, ([0, 0, -7] : List ℤ).toArray.toVector), (12, ([0, 1, -8] : List ℤ).toArray.toVector), (10, ([0, 1, -6] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted752 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch752 :=
  refute_frontier model stepList 3 branch752 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch753 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -6] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted753 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch753 :=
  refute_frontier model stepList 3 branch753 [branch752]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted752 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch754 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(6, ([0, 0, -9] : List ℤ).toArray.toVector), (8, ([0, 1, -8] : List ℤ).toArray.toVector), (12, ([0, 0, -7] : List ℤ).toArray.toVector), (10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted754 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch754 :=
  refute_frontier model stepList 3 branch754 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch755 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted755 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch755 :=
  refute_frontier model stepList 3 branch755 [branch754]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted754 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch756 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -3] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted756 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch756 :=
  refute_frontier model stepList 3 branch756 [branch753, branch755]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted753 model stepList, (List.forall_mem_cons.mpr ⟨refuted755 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch757 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 1] : List ℤ).toArray.toVector)], [(3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, -1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted757 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch757 :=
  refute_frontier model stepList 3 branch757 [branch739, branch740, branch741, branch742, branch743, branch744, branch749, branch750, branch751, branch756]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted739 model stepList, (List.forall_mem_cons.mpr ⟨refuted740 model stepList, (List.forall_mem_cons.mpr ⟨refuted741 model stepList, (List.forall_mem_cons.mpr ⟨refuted742 model stepList, (List.forall_mem_cons.mpr ⟨refuted743 model stepList, (List.forall_mem_cons.mpr ⟨refuted744 model stepList, (List.forall_mem_cons.mpr ⟨refuted749 model stepList, (List.forall_mem_cons.mpr ⟨refuted750 model stepList, (List.forall_mem_cons.mpr ⟨refuted751 model stepList, (List.forall_mem_cons.mpr ⟨refuted756 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch758 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted758 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch758 :=
  refute_frontier model stepList 3 branch758 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch759 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted759 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch759 :=
  refute_frontier model stepList 3 branch759 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch760 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -13] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted760 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch760 :=
  refute_frontier model stepList 3 branch760 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch761 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -10] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted761 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch761 :=
  refute_frontier model stepList 3 branch761 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch762 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted762 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch762 :=
  refute_frontier model stepList 3 branch762 [branch758, branch759, branch760, branch761]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted758 model stepList, (List.forall_mem_cons.mpr ⟨refuted759 model stepList, (List.forall_mem_cons.mpr ⟨refuted760 model stepList, (List.forall_mem_cons.mpr ⟨refuted761 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch763 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted763 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch763 :=
  refute_frontier model stepList 3 branch763 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch764 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 1, -6] : List ℤ).toArray.toVector), (12, ([0, 0, -7] : List ℤ).toArray.toVector), (10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted764 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch764 :=
  refute_frontier model stepList 3 branch764 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch765 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted765 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch765 :=
  refute_frontier model stepList 3 branch765 [branch764]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted764 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch766 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 0, -7] : List ℤ).toArray.toVector), (12, ([0, 1, -6] : List ℤ).toArray.toVector), (10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted766 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch766 :=
  refute_frontier model stepList 3 branch766 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch767 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted767 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch767 :=
  refute_frontier model stepList 3 branch767 [branch766]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted766 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch768 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 0, 5] : List ℤ).toArray.toVector), (12, ([0, 1, 6] : List ℤ).toArray.toVector), (10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted768 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch768 :=
  refute_frontier model stepList 3 branch768 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch769 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted769 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch769 :=
  refute_frontier model stepList 3 branch769 [branch768]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted768 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch770 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 5] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted770 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch770 :=
  refute_frontier model stepList 3 branch770 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch771 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(8, ([0, 1, 6] : List ℤ).toArray.toVector), (12, ([0, 0, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted771 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch771 :=
  refute_frontier model stepList 3 branch771 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch772 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 3] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted772 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch772 :=
  refute_frontier model stepList 3 branch772 [branch771]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted771 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch773 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted773 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch773 :=
  refute_frontier model stepList 3 branch773 [branch763, branch765, branch767, branch769, branch770, branch772]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted763 model stepList, (List.forall_mem_cons.mpr ⟨refuted765 model stepList, (List.forall_mem_cons.mpr ⟨refuted767 model stepList, (List.forall_mem_cons.mpr ⟨refuted769 model stepList, (List.forall_mem_cons.mpr ⟨refuted770 model stepList, (List.forall_mem_cons.mpr ⟨refuted772 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)

private def branch774 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (2, ([0, 0, 6] : List ℤ).toArray.toVector)], [(4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, 5] : List ℤ).toArray.toVector), (2, ([0, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted774 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch774 :=
  refute_frontier model stepList 3 branch774 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch775 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted775 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch775 :=
  refute_frontier model stepList 3 branch775 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch776 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 8] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted776 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch776 :=
  refute_frontier model stepList 3 branch776 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch777 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted777 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch777 :=
  refute_frontier model stepList 3 branch777 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch778 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted778 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch778 :=
  refute_frontier model stepList 3 branch778 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch779 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted779 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch779 :=
  refute_frontier model stepList 3 branch779 [branch775, branch776, branch777, branch778]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted775 model stepList, (List.forall_mem_cons.mpr ⟨refuted776 model stepList, (List.forall_mem_cons.mpr ⟨refuted777 model stepList, (List.forall_mem_cons.mpr ⟨refuted778 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch780 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 5] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted780 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch780 :=
  refute_frontier model stepList 3 branch780 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch781 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 8] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted781 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch781 :=
  refute_frontier model stepList 3 branch781 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch782 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 9] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted782 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch782 :=
  refute_frontier model stepList 3 branch782 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch783 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(11, ([0, 0, 11] : List ℤ).toArray.toVector), (0, ([0, 0, 7] : List ℤ).toArray.toVector), (5, ([0, 0, 3] : List ℤ).toArray.toVector), (4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted783 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch783 :=
  refute_frontier model stepList 3 branch783 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch784 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, 4] : List ℤ).toArray.toVector)], [(4, ([0, 0, 2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted784 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch784 :=
  refute_frontier model stepList 3 branch784 [branch780, branch781, branch782, branch783]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted780 model stepList, (List.forall_mem_cons.mpr ⟨refuted781 model stepList, (List.forall_mem_cons.mpr ⟨refuted782 model stepList, (List.forall_mem_cons.mpr ⟨refuted783 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch785 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -7] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted785 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch785 :=
  refute_frontier model stepList 3 branch785 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch786 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -11] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted786 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch786 :=
  refute_frontier model stepList 3 branch786 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch787 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -13] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted787 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch787 :=
  refute_frontier model stepList 3 branch787 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch788 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(11, ([0, 0, -10] : List ℤ).toArray.toVector), (0, ([0, 0, -9] : List ℤ).toArray.toVector), (5, ([0, 0, -5] : List ℤ).toArray.toVector), (4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted788 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch788 :=
  refute_frontier model stepList 3 branch788 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch789 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 1, -4] : List ℤ).toArray.toVector)], [(4, ([0, 0, -4] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted789 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch789 :=
  refute_frontier model stepList 3 branch789 [branch785, branch786, branch787, branch788]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted785 model stepList, (List.forall_mem_cons.mpr ⟨refuted786 model stepList, (List.forall_mem_cons.mpr ⟨refuted787 model stepList, (List.forall_mem_cons.mpr ⟨refuted788 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch790 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 1, 4] : List ℤ).toArray.toVector), (12, ([0, 0, 5] : List ℤ).toArray.toVector), (10, ([0, 1, 2] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted790 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch790 :=
  refute_frontier model stepList 3 branch790 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch791 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted791 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch791 :=
  refute_frontier model stepList 3 branch791 [branch790]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted790 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch792 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 0, 5] : List ℤ).toArray.toVector), (12, ([0, 1, 4] : List ℤ).toArray.toVector), (10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted792 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch792 :=
  refute_frontier model stepList 3 branch792 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch793 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 2] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted793 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch793 :=
  refute_frontier model stepList 3 branch793 [branch792]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted792 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch794 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, 3] : List ℤ).toArray.toVector), (0, ([0, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 1, -1] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted794 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch794 :=
  refute_frontier model stepList 3 branch794 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch795 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -7] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted795 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch795 :=
  refute_frontier model stepList 3 branch795 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch796 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 1, -8] : List ℤ).toArray.toVector), (12, ([0, 0, -7] : List ℤ).toArray.toVector), (10, ([0, 1, -6] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted796 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch796 :=
  refute_frontier model stepList 3 branch796 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch797 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted797 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch797 :=
  refute_frontier model stepList 3 branch797 [branch796]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted796 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch798 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(8, ([0, 0, -7] : List ℤ).toArray.toVector), (12, ([0, 1, -8] : List ℤ).toArray.toVector), (10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [6, 7, 9]⟩
private theorem refuted798 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch798 :=
  refute_frontier model stepList 3 branch798 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch799 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(11, ([0, 1, -6] : List ℤ).toArray.toVector), (0, ([0, 1, -5] : List ℤ).toArray.toVector), (5, ([0, 1, -3] : List ℤ).toArray.toVector), (4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [10, 12, 8, 6, 7, 9]⟩
private theorem refuted799 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch799 :=
  refute_frontier model stepList 3 branch799 [branch798]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted798 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch800 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector), (1, ([0, 2, -2] : List ℤ).toArray.toVector)], [(4, ([0, 1, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted800 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch800 :=
  refute_frontier model stepList 3 branch800 [branch791, branch793, branch794, branch795, branch797, branch799]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted791 model stepList, (List.forall_mem_cons.mpr ⟨refuted793 model stepList, (List.forall_mem_cons.mpr ⟨refuted794 model stepList, (List.forall_mem_cons.mpr ⟨refuted795 model stepList, (List.forall_mem_cons.mpr ⟨refuted797 model stepList, (List.forall_mem_cons.mpr ⟨refuted799 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)

private def branch801 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 2] : List ℤ).toArray.toVector)], [(3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -2] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted801 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch801 :=
  refute_frontier model stepList 2 branch801 [branch762, branch773, branch774, branch779, branch784, branch789, branch800]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted762 model stepList, (List.forall_mem_cons.mpr ⟨refuted773 model stepList, (List.forall_mem_cons.mpr ⟨refuted774 model stepList, (List.forall_mem_cons.mpr ⟨refuted779 model stepList, (List.forall_mem_cons.mpr ⟨refuted784 model stepList, (List.forall_mem_cons.mpr ⟨refuted789 model stepList, (List.forall_mem_cons.mpr ⟨refuted800 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch802 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, 2] : List ℤ).toArray.toVector), (1, ([0, 3, 1] : List ℤ).toArray.toVector)], [(5, ([0, 2, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted802 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch802 :=
  refute_frontier model stepList 3 branch802 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch803 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 1, 8] : List ℤ).toArray.toVector), (8, ([0, 0, 5] : List ℤ).toArray.toVector), (12, ([0, 1, 6] : List ℤ).toArray.toVector), (10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted803 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch803 :=
  refute_frontier model stepList 3 branch803 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch804 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, 4] : List ℤ).toArray.toVector), (11, ([0, 0, 3] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted804 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch804 :=
  refute_frontier model stepList 3 branch804 [branch803]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted803 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch805 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 0, 7] : List ℤ).toArray.toVector), (8, ([0, 1, 6] : List ℤ).toArray.toVector), (12, ([0, 0, 5] : List ℤ).toArray.toVector), (10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted805 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch805 :=
  refute_frontier model stepList 3 branch805 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch806 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, 3] : List ℤ).toArray.toVector), (11, ([0, 1, 4] : List ℤ).toArray.toVector), (0, ([0, 0, 2] : List ℤ).toArray.toVector), (5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted806 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch806 :=
  refute_frontier model stepList 3 branch806 [branch805]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted805 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch807 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(5, ([0, 1, 1] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted807 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch807 :=
  refute_frontier model stepList 3 branch807 [branch804, branch806]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted804 model stepList, (List.forall_mem_cons.mpr ⟨refuted806 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch808 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 1, -8] : List ℤ).toArray.toVector), (8, ([0, 0, -7] : List ℤ).toArray.toVector), (12, ([0, 1, -6] : List ℤ).toArray.toVector), (10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted808 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch808 :=
  refute_frontier model stepList 3 branch808 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch809 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 1, -4] : List ℤ).toArray.toVector), (11, ([0, 0, -5] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted809 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch809 :=
  refute_frontier model stepList 3 branch809 [branch808]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted808 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch810 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(6, ([0, 0, -9] : List ℤ).toArray.toVector), (8, ([0, 1, -6] : List ℤ).toArray.toVector), (12, ([0, 0, -7] : List ℤ).toArray.toVector), (10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [7, 9]⟩
private theorem refuted810 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch810 :=
  refute_frontier model stepList 3 branch810 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch811 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(10, ([0, 0, -5] : List ℤ).toArray.toVector), (11, ([0, 1, -4] : List ℤ).toArray.toVector), (0, ([0, 1, -3] : List ℤ).toArray.toVector), (5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [12, 8, 6, 7, 9]⟩
private theorem refuted811 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch811 :=
  refute_frontier model stepList 3 branch811 [branch810]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted810 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)

private def branch812 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, 3] : List ℤ).toArray.toVector), (1, ([0, 2, 2] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted812 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch812 :=
  refute_frontier model stepList 3 branch812 [branch809, branch811]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted809 model stepList, (List.forall_mem_cons.mpr ⟨refuted811 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch813 : CayleyFrontier.State 3 := ⟨[(0, ([1, 0, 4] : List ℤ).toArray.toVector), (1, ([0, 1, 3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, -3] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 0, -4] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted813 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch813 :=
  refute_frontier model stepList 3 branch813 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch814 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(5, ([0, 1, -4] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted814 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch814 :=
  refute_frontier model stepList 3 branch814 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch815 : CayleyFrontier.State 3 := ⟨[(0, ([1, 1, -2] : List ℤ).toArray.toVector), (1, ([0, 2, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted815 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch815 :=
  refute_frontier model stepList 3 branch815 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch816 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 3, -3] : List ℤ).toArray.toVector)], [(5, ([0, 2, -4] : List ℤ).toArray.toVector), (4, ([0, 2, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted816 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch816 :=
  refute_frontier model stepList 3 branch816 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch817 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -2] : List ℤ).toArray.toVector), (1, ([0, 3, -3] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 2, -2] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted817 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch817 :=
  refute_frontier model stepList 3 branch817 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch818 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(5, ([0, 2, -3] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted818 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch818 :=
  refute_frontier model stepList 3 branch818 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch819 : CayleyFrontier.State 3 := ⟨[(0, ([1, 2, -1] : List ℤ).toArray.toVector), (1, ([0, 3, -2] : List ℤ).toArray.toVector)], [(5, ([0, 0, -2] : List ℤ).toArray.toVector), (4, ([0, 2, -1] : List ℤ).toArray.toVector), (3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted819 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch819 :=
  refute_frontier model stepList 3 branch819 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch820 : CayleyFrontier.State 3 := ⟨[(0, ([1, -1, 1] : List ℤ).toArray.toVector)], [(3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([0, 1, -1] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted820 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch820 :=
  refute_frontier model stepList 3 branch820 [branch802, branch807, branch812, branch813, branch814, branch815, branch816, branch817, branch818, branch819]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted802 model stepList, (List.forall_mem_cons.mpr ⟨refuted807 model stepList, (List.forall_mem_cons.mpr ⟨refuted812 model stepList, (List.forall_mem_cons.mpr ⟨refuted813 model stepList, (List.forall_mem_cons.mpr ⟨refuted814 model stepList, (List.forall_mem_cons.mpr ⟨refuted815 model stepList, (List.forall_mem_cons.mpr ⟨refuted816 model stepList, (List.forall_mem_cons.mpr ⟨refuted817 model stepList, (List.forall_mem_cons.mpr ⟨refuted818 model stepList, (List.forall_mem_cons.mpr ⟨refuted819 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch821 : CayleyFrontier.State 3 := ⟨[], [(3, ([0, 0, -1] : List ℤ).toArray.toVector), (2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted821 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch821 :=
  refute_frontier model stepList 1 branch821 [branch738, branch757, branch801, branch820]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted738 model stepList, (List.forall_mem_cons.mpr ⟨refuted757 model stepList, (List.forall_mem_cons.mpr ⟨refuted801 model stepList, (List.forall_mem_cons.mpr ⟨refuted820 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch822 : CayleyFrontier.State 3 := ⟨[], [(2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [3, 4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted822 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model branch822 :=
  refute_frontier model stepList 1 branch822 [branch142, branch285, branch535, branch678, branch821]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted142 model stepList, (List.forall_mem_cons.mpr ⟨refuted285 model stepList, (List.forall_mem_cons.mpr ⟨refuted535 model stepList, (List.forall_mem_cons.mpr ⟨refuted678 model stepList, (List.forall_mem_cons.mpr ⟨refuted821 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)

theorem bPrime_refute_profile_3_0 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 3) A) (stepList : model.steps = steps 3 0) :
    ¬ Realizes model ⟨[], [(2, ([1, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0] : List ℤ).toArray.toVector)], [3, 4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩ :=
  refuted822 model stepList
