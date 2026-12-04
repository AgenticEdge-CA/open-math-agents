import OMAStatements.S_mo_376132

-- Credit: @AgenticEdge-CA

theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, contDiff_const, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [HasCompactSupport, tsupport, Function.support]
  · intro x
    simp
  · intro x hx
    simp [deriv_const']
  · intro x hx
    simp [deriv_const']
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro h
    have hzero : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    rw [h] at hzero
    exact (lt_irrefl (0 : ℝ)) hzero
