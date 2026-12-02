import OMAStatements.S_mo_334438

open OMA.S_mo_334438

theorem OMA.solution : type_of% @OMA.S_mo_334438.main := by
  exact ⟨{ toCategoryStruct := additiveCategoryStruct
           id_comp := by intros; rfl
           comp_id := by intros; rfl
           assoc := by intros; rfl }, rfl⟩
