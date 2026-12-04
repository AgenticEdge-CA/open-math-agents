import OMAStatements.S_mo_297758

theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ext_iff, Complex.mul_re, Complex.mul_im]
