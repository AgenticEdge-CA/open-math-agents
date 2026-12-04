import OMAStatements.S_mo_215586

theorem OMA.solution : type_of% @OMA.S_mo_215586.main := by
  intro n A B hA
  rw [Matrix.det_mul, mul_right_comm, Matrix.det_nonsing_inv_mul_det A hA, one_mul]
