import OMAStatements.S_mo_91183

open OMA.S_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  let z : Fin 3 → ℝ := ![1, 4, 8]
  let x : Fin 3 → ℝ × ℝ := fun i => (z i, 0)
  let u : Fin 3 → ℝ := fun i => z i / 9
  refine ⟨x, u, z, 9, 1, ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j h
    have e := congrArg Prod.fst h
    fin_cases i <;> fin_cases j <;> norm_num [x, z, Matrix.cons_val_succ] at *
  · norm_num [u, z, Fin.sum_univ_succ, Matrix.cons_val_succ]
  · intro i
    fin_cases i <;> norm_num [column, x, u, z, Matrix.cons_val_succ]
  · norm_num [loss, column, x, z, Fin.sum_univ_succ, Matrix.cons_val_succ]
  · norm_num [loss, column, x, u, z, Fin.sum_univ_succ, Matrix.cons_val_succ]
