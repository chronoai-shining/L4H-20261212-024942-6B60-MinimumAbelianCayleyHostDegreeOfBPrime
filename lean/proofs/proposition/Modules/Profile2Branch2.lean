import CayleyFrontier

open CayleyRelations CayleySearch CayleyFrontier

private def branch0 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted0 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch0 :=
  refute_frontier model stepList 3 branch0 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch1 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted1 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch1 :=
  refute_frontier model stepList 3 branch1 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch2 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted2 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch2 :=
  refute_frontier model stepList 3 branch2 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch3 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted3 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch3 :=
  refute_frontier model stepList 3 branch3 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch4 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted4 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch4 :=
  refute_frontier model stepList 3 branch4 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch5 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted5 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch5 :=
  refute_frontier model stepList 3 branch5 [branch1, branch2, branch3, branch4]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted1 model stepList, (List.forall_mem_cons.mpr ⟨refuted2 model stepList, (List.forall_mem_cons.mpr ⟨refuted3 model stepList, (List.forall_mem_cons.mpr ⟨refuted4 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch6 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted6 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch6 :=
  refute_frontier model stepList 3 branch6 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch7 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted7 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch7 :=
  refute_frontier model stepList 3 branch7 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch8 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted8 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch8 :=
  refute_frontier model stepList 3 branch8 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch9 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted9 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch9 :=
  refute_frontier model stepList 3 branch9 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch10 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted10 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch10 :=
  refute_frontier model stepList 3 branch10 [branch6, branch7, branch8, branch9]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted6 model stepList, (List.forall_mem_cons.mpr ⟨refuted7 model stepList, (List.forall_mem_cons.mpr ⟨refuted8 model stepList, (List.forall_mem_cons.mpr ⟨refuted9 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch11 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 0, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted11 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch11 :=
  refute_frontier model stepList 3 branch11 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch12 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 1, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted12 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch12 :=
  refute_frontier model stepList 3 branch12 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch13 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted13 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch13 :=
  refute_frontier model stepList 3 branch13 [branch11, branch12]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted11 model stepList, (List.forall_mem_cons.mpr ⟨refuted12 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch14 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted14 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch14 :=
  refute_frontier model stepList 3 branch14 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch15 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 0, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted15 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch15 :=
  refute_frontier model stepList 3 branch15 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch16 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 1, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted16 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch16 :=
  refute_frontier model stepList 3 branch16 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch17 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted17 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch17 :=
  refute_frontier model stepList 3 branch17 [branch15, branch16]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted15 model stepList, (List.forall_mem_cons.mpr ⟨refuted16 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch18 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted18 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch18 :=
  refute_frontier model stepList 3 branch18 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch19 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted19 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch19 :=
  refute_frontier model stepList 3 branch19 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch20 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted20 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch20 :=
  refute_frontier model stepList 3 branch20 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch21 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted21 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch21 :=
  refute_frontier model stepList 3 branch21 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch22 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted22 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch22 :=
  refute_frontier model stepList 3 branch22 [branch18, branch19, branch20, branch21]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted18 model stepList, (List.forall_mem_cons.mpr ⟨refuted19 model stepList, (List.forall_mem_cons.mpr ⟨refuted20 model stepList, (List.forall_mem_cons.mpr ⟨refuted21 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch23 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted23 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch23 :=
  refute_frontier model stepList 3 branch23 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch24 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted24 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch24 :=
  refute_frontier model stepList 3 branch24 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch25 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted25 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch25 :=
  refute_frontier model stepList 3 branch25 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch26 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted26 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch26 :=
  refute_frontier model stepList 3 branch26 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch27 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted27 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch27 :=
  refute_frontier model stepList 3 branch27 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch28 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted28 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch28 :=
  refute_frontier model stepList 3 branch28 [branch24, branch25, branch26, branch27]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted24 model stepList, (List.forall_mem_cons.mpr ⟨refuted25 model stepList, (List.forall_mem_cons.mpr ⟨refuted26 model stepList, (List.forall_mem_cons.mpr ⟨refuted27 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch29 : CayleyFrontier.State 4 := ⟨[(2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(3, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted29 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch29 :=
  refute_frontier model stepList 2 branch29 [branch0, branch5, branch10, branch13, branch14, branch17, branch22, branch23, branch28]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted0 model stepList, (List.forall_mem_cons.mpr ⟨refuted5 model stepList, (List.forall_mem_cons.mpr ⟨refuted10 model stepList, (List.forall_mem_cons.mpr ⟨refuted13 model stepList, (List.forall_mem_cons.mpr ⟨refuted14 model stepList, (List.forall_mem_cons.mpr ⟨refuted17 model stepList, (List.forall_mem_cons.mpr ⟨refuted22 model stepList, (List.forall_mem_cons.mpr ⟨refuted23 model stepList, (List.forall_mem_cons.mpr ⟨refuted28 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch30 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted30 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch30 :=
  refute_frontier model stepList 3 branch30 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch31 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted31 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch31 :=
  refute_frontier model stepList 3 branch31 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch32 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted32 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch32 :=
  refute_frontier model stepList 3 branch32 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch33 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted33 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch33 :=
  refute_frontier model stepList 3 branch33 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch34 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted34 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch34 :=
  refute_frontier model stepList 3 branch34 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch35 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted35 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch35 :=
  refute_frontier model stepList 3 branch35 [branch31, branch32, branch33, branch34]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted31 model stepList, (List.forall_mem_cons.mpr ⟨refuted32 model stepList, (List.forall_mem_cons.mpr ⟨refuted33 model stepList, (List.forall_mem_cons.mpr ⟨refuted34 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch36 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted36 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch36 :=
  refute_frontier model stepList 3 branch36 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch37 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted37 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch37 :=
  refute_frontier model stepList 3 branch37 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch38 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted38 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch38 :=
  refute_frontier model stepList 3 branch38 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch39 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted39 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch39 :=
  refute_frontier model stepList 3 branch39 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch40 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted40 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch40 :=
  refute_frontier model stepList 3 branch40 [branch36, branch37, branch38, branch39]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted36 model stepList, (List.forall_mem_cons.mpr ⟨refuted37 model stepList, (List.forall_mem_cons.mpr ⟨refuted38 model stepList, (List.forall_mem_cons.mpr ⟨refuted39 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch41 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted41 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch41 :=
  refute_frontier model stepList 3 branch41 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch42 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted42 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch42 :=
  refute_frontier model stepList 3 branch42 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch43 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted43 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch43 :=
  refute_frontier model stepList 3 branch43 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch44 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted44 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch44 :=
  refute_frontier model stepList 3 branch44 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch45 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted45 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch45 :=
  refute_frontier model stepList 3 branch45 [branch41, branch42, branch43, branch44]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted41 model stepList, (List.forall_mem_cons.mpr ⟨refuted42 model stepList, (List.forall_mem_cons.mpr ⟨refuted43 model stepList, (List.forall_mem_cons.mpr ⟨refuted44 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch46 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted46 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch46 :=
  refute_frontier model stepList 3 branch46 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch47 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted47 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch47 :=
  refute_frontier model stepList 3 branch47 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch48 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted48 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch48 :=
  refute_frontier model stepList 3 branch48 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch49 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted49 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch49 :=
  refute_frontier model stepList 3 branch49 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch50 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted50 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch50 :=
  refute_frontier model stepList 3 branch50 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch51 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted51 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch51 :=
  refute_frontier model stepList 3 branch51 [branch47, branch48, branch49, branch50]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted47 model stepList, (List.forall_mem_cons.mpr ⟨refuted48 model stepList, (List.forall_mem_cons.mpr ⟨refuted49 model stepList, (List.forall_mem_cons.mpr ⟨refuted50 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch52 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 0, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 0, 0] : List ℤ).toArray.toVector), (4, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted52 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch52 :=
  refute_frontier model stepList 3 branch52 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch53 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 1, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (4, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted53 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch53 :=
  refute_frontier model stepList 3 branch53 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch54 : CayleyFrontier.State 4 := ⟨[(1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted54 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch54 :=
  refute_frontier model stepList 3 branch54 [branch52, branch53]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted52 model stepList, (List.forall_mem_cons.mpr ⟨refuted53 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch55 : CayleyFrontier.State 4 := ⟨[(1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted55 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch55 :=
  refute_frontier model stepList 3 branch55 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch56 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 0, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 0, 0] : List ℤ).toArray.toVector), (4, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted56 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch56 :=
  refute_frontier model stepList 3 branch56 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch57 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 1, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (4, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted57 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch57 :=
  refute_frontier model stepList 3 branch57 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch58 : CayleyFrontier.State 4 := ⟨[(1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([-1, 0, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted58 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch58 :=
  refute_frontier model stepList 3 branch58 [branch56, branch57]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted56 model stepList, (List.forall_mem_cons.mpr ⟨refuted57 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch59 : CayleyFrontier.State 4 := ⟨[(2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(3, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted59 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch59 :=
  refute_frontier model stepList 2 branch59 [branch30, branch35, branch40, branch45, branch46, branch51, branch54, branch55, branch58]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted30 model stepList, (List.forall_mem_cons.mpr ⟨refuted35 model stepList, (List.forall_mem_cons.mpr ⟨refuted40 model stepList, (List.forall_mem_cons.mpr ⟨refuted45 model stepList, (List.forall_mem_cons.mpr ⟨refuted46 model stepList, (List.forall_mem_cons.mpr ⟨refuted51 model stepList, (List.forall_mem_cons.mpr ⟨refuted54 model stepList, (List.forall_mem_cons.mpr ⟨refuted55 model stepList, (List.forall_mem_cons.mpr ⟨refuted58 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch60 : CayleyFrontier.State 4 := ⟨[(2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(3, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted60 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch60 :=
  refute_frontier model stepList 3 branch60 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch61 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 1, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted61 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch61 :=
  refute_frontier model stepList 3 branch61 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch62 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 0, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted62 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch62 :=
  refute_frontier model stepList 3 branch62 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch63 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted63 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch63 :=
  refute_frontier model stepList 3 branch63 [branch61, branch62]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted61 model stepList, (List.forall_mem_cons.mpr ⟨refuted62 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch64 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted64 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch64 :=
  refute_frontier model stepList 3 branch64 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch65 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 1, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted65 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch65 :=
  refute_frontier model stepList 3 branch65 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch66 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 0, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted66 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch66 :=
  refute_frontier model stepList 3 branch66 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch67 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (3, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted67 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch67 :=
  refute_frontier model stepList 3 branch67 [branch65, branch66]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted65 model stepList, (List.forall_mem_cons.mpr ⟨refuted66 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch68 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted68 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch68 :=
  refute_frontier model stepList 3 branch68 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch69 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted69 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch69 :=
  refute_frontier model stepList 3 branch69 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch70 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted70 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch70 :=
  refute_frontier model stepList 3 branch70 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch71 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted71 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch71 :=
  refute_frontier model stepList 3 branch71 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch72 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted72 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch72 :=
  refute_frontier model stepList 3 branch72 [branch68, branch69, branch70, branch71]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted68 model stepList, (List.forall_mem_cons.mpr ⟨refuted69 model stepList, (List.forall_mem_cons.mpr ⟨refuted70 model stepList, (List.forall_mem_cons.mpr ⟨refuted71 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch73 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted73 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch73 :=
  refute_frontier model stepList 3 branch73 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch74 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted74 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch74 :=
  refute_frontier model stepList 3 branch74 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch75 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted75 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch75 :=
  refute_frontier model stepList 3 branch75 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch76 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted76 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch76 :=
  refute_frontier model stepList 3 branch76 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch77 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted77 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch77 :=
  refute_frontier model stepList 3 branch77 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch78 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted78 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch78 :=
  refute_frontier model stepList 3 branch78 [branch74, branch75, branch76, branch77]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted74 model stepList, (List.forall_mem_cons.mpr ⟨refuted75 model stepList, (List.forall_mem_cons.mpr ⟨refuted76 model stepList, (List.forall_mem_cons.mpr ⟨refuted77 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch79 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted79 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch79 :=
  refute_frontier model stepList 3 branch79 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch80 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted80 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch80 :=
  refute_frontier model stepList 3 branch80 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch81 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted81 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch81 :=
  refute_frontier model stepList 3 branch81 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch82 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted82 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch82 :=
  refute_frontier model stepList 3 branch82 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch83 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted83 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch83 :=
  refute_frontier model stepList 3 branch83 [branch79, branch80, branch81, branch82]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted79 model stepList, (List.forall_mem_cons.mpr ⟨refuted80 model stepList, (List.forall_mem_cons.mpr ⟨refuted81 model stepList, (List.forall_mem_cons.mpr ⟨refuted82 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch84 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted84 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch84 :=
  refute_frontier model stepList 3 branch84 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch85 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted85 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch85 :=
  refute_frontier model stepList 3 branch85 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch86 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted86 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch86 :=
  refute_frontier model stepList 3 branch86 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch87 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted87 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch87 :=
  refute_frontier model stepList 3 branch87 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch88 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted88 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch88 :=
  refute_frontier model stepList 3 branch88 [branch84, branch85, branch86, branch87]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted84 model stepList, (List.forall_mem_cons.mpr ⟨refuted85 model stepList, (List.forall_mem_cons.mpr ⟨refuted86 model stepList, (List.forall_mem_cons.mpr ⟨refuted87 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch89 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted89 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch89 :=
  refute_frontier model stepList 3 branch89 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch90 : CayleyFrontier.State 4 := ⟨[(2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(3, ([-1, 0, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted90 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch90 :=
  refute_frontier model stepList 2 branch90 [branch63, branch64, branch67, branch72, branch73, branch78, branch83, branch88, branch89]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted63 model stepList, (List.forall_mem_cons.mpr ⟨refuted64 model stepList, (List.forall_mem_cons.mpr ⟨refuted67 model stepList, (List.forall_mem_cons.mpr ⟨refuted72 model stepList, (List.forall_mem_cons.mpr ⟨refuted73 model stepList, (List.forall_mem_cons.mpr ⟨refuted78 model stepList, (List.forall_mem_cons.mpr ⟨refuted83 model stepList, (List.forall_mem_cons.mpr ⟨refuted88 model stepList, (List.forall_mem_cons.mpr ⟨refuted89 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch91 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted91 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch91 :=
  refute_frontier model stepList 3 branch91 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch92 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted92 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch92 :=
  refute_frontier model stepList 3 branch92 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch93 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted93 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch93 :=
  refute_frontier model stepList 3 branch93 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch94 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted94 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch94 :=
  refute_frontier model stepList 3 branch94 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch95 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted95 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch95 :=
  refute_frontier model stepList 3 branch95 [branch91, branch92, branch93, branch94]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted91 model stepList, (List.forall_mem_cons.mpr ⟨refuted92 model stepList, (List.forall_mem_cons.mpr ⟨refuted93 model stepList, (List.forall_mem_cons.mpr ⟨refuted94 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch96 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted96 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch96 :=
  refute_frontier model stepList 3 branch96 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch97 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted97 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch97 :=
  refute_frontier model stepList 3 branch97 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch98 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted98 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch98 :=
  refute_frontier model stepList 3 branch98 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch99 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted99 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch99 :=
  refute_frontier model stepList 3 branch99 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch100 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted100 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch100 :=
  refute_frontier model stepList 3 branch100 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch101 : CayleyFrontier.State 4 := ⟨[(0, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted101 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch101 :=
  refute_frontier model stepList 3 branch101 [branch97, branch98, branch99, branch100]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted97 model stepList, (List.forall_mem_cons.mpr ⟨refuted98 model stepList, (List.forall_mem_cons.mpr ⟨refuted99 model stepList, (List.forall_mem_cons.mpr ⟨refuted100 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch102 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 1, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (4, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted102 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch102 :=
  refute_frontier model stepList 3 branch102 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch103 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 0, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 0, 0] : List ℤ).toArray.toVector), (4, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted103 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch103 :=
  refute_frontier model stepList 3 branch103 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch104 : CayleyFrontier.State 4 := ⟨[(1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([1, 0, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted104 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch104 :=
  refute_frontier model stepList 3 branch104 [branch102, branch103]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted102 model stepList, (List.forall_mem_cons.mpr ⟨refuted103 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch105 : CayleyFrontier.State 4 := ⟨[(1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted105 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch105 :=
  refute_frontier model stepList 3 branch105 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch106 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 1, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 1, 0] : List ℤ).toArray.toVector), (4, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted106 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch106 :=
  refute_frontier model stepList 3 branch106 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch107 : CayleyFrontier.State 4 := ⟨[(0, ([2, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([1, 1, 0, 1] : List ℤ).toArray.toVector), (5, ([1, 1, 0, 0] : List ℤ).toArray.toVector), (4, ([1, 0, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted107 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch107 :=
  refute_frontier model stepList 3 branch107 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch108 : CayleyFrontier.State 4 := ⟨[(1, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([-1, 0, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted108 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch108 :=
  refute_frontier model stepList 3 branch108 [branch106, branch107]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted106 model stepList, (List.forall_mem_cons.mpr ⟨refuted107 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)

private def branch109 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted109 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch109 :=
  refute_frontier model stepList 3 branch109 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch110 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted110 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch110 :=
  refute_frontier model stepList 3 branch110 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch111 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted111 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch111 :=
  refute_frontier model stepList 3 branch111 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch112 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted112 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch112 :=
  refute_frontier model stepList 3 branch112 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch113 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 1, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted113 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch113 :=
  refute_frontier model stepList 3 branch113 [branch109, branch110, branch111, branch112]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted109 model stepList, (List.forall_mem_cons.mpr ⟨refuted110 model stepList, (List.forall_mem_cons.mpr ⟨refuted111 model stepList, (List.forall_mem_cons.mpr ⟨refuted112 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch114 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted114 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch114 :=
  refute_frontier model stepList 3 branch114 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch115 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted115 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch115 :=
  refute_frontier model stepList 3 branch115 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch116 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 0, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 1, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 1, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted116 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch116 :=
  refute_frontier model stepList 3 branch116 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch117 : CayleyFrontier.State 4 := ⟨[(0, ([1, 3, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 4, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(0, ([0, 2, 0, 1] : List ℤ).toArray.toVector), (5, ([0, 2, 0, 0] : List ℤ).toArray.toVector), (4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, 3, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted117 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch117 :=
  refute_frontier model stepList 3 branch117 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch118 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 1, 0, 0] : List ℤ).toArray.toVector), (3, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted118 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch118 :=
  refute_frontier model stepList 3 branch118 [branch114, branch115, branch116, branch117]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted114 model stepList, (List.forall_mem_cons.mpr ⟨refuted115 model stepList, (List.forall_mem_cons.mpr ⟨refuted116 model stepList, (List.forall_mem_cons.mpr ⟨refuted117 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)

private def branch119 : CayleyFrontier.State 4 := ⟨[(0, ([1, -1, 1, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(4, ([0, 0, 0, 1] : List ℤ).toArray.toVector), (3, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted119 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch119 :=
  refute_frontier model stepList 3 branch119 []
    (by with_unfolding_all rfl)
    (List.forall_mem_nil (fun state => ¬ Realizes model state))

private def branch120 : CayleyFrontier.State 4 := ⟨[(2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(3, ([0, -1, 0, 0] : List ℤ).toArray.toVector), (2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted120 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch120 :=
  refute_frontier model stepList 2 branch120 [branch95, branch96, branch101, branch104, branch105, branch108, branch113, branch118, branch119]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted95 model stepList, (List.forall_mem_cons.mpr ⟨refuted96 model stepList, (List.forall_mem_cons.mpr ⟨refuted101 model stepList, (List.forall_mem_cons.mpr ⟨refuted104 model stepList, (List.forall_mem_cons.mpr ⟨refuted105 model stepList, (List.forall_mem_cons.mpr ⟨refuted108 model stepList, (List.forall_mem_cons.mpr ⟨refuted113 model stepList, (List.forall_mem_cons.mpr ⟨refuted118 model stepList, (List.forall_mem_cons.mpr ⟨refuted119 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def branch121 : CayleyFrontier.State 4 := ⟨[(2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [3, 4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩
private theorem refuted121 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model branch121 :=
  refute_frontier model stepList 1 branch121 [branch29, branch59, branch60, branch90, branch120]
    (by with_unfolding_all rfl)
    (List.forall_mem_cons.mpr ⟨refuted29 model stepList, (List.forall_mem_cons.mpr ⟨refuted59 model stepList, (List.forall_mem_cons.mpr ⟨refuted60 model stepList, (List.forall_mem_cons.mpr ⟨refuted90 model stepList, (List.forall_mem_cons.mpr ⟨refuted120 model stepList, (List.forall_mem_nil (fun state => ¬ Realizes model state))⟩)⟩)⟩)⟩)⟩)

theorem bPrime_refute_profile_2_2 {A : Type} [AddCommGroup A]
    (model : CayleyConstraintModel (n := 4) A) (stepList : model.steps = steps 2 2) :
    ¬ Realizes model ⟨[(2, ([0, 0, 2, 0] : List ℤ).toArray.toVector), (3, ([0, 0, 0, 2] : List ℤ).toArray.toVector)], [(2, ([0, 0, 1, 0] : List ℤ).toArray.toVector), (1, ([0, 0, 0, 0] : List ℤ).toArray.toVector)], [3, 4, 5, 0, 11, 10, 12, 8, 6, 7, 9]⟩ :=
  refuted121 model stepList
