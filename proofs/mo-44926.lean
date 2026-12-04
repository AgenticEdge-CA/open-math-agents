import OMAStatements.S_mo_44926

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  simpa only [Fintype.card_fin] using hA.det_mul_star_det
