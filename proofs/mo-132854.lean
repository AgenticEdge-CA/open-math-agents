import OMAStatements.S_mo_132854

theorem OMA.solution : type_of% @OMA.S_mo_132854.main := by
  intro E F _ _ _ _ J K ω η hω hη invω invη
  constructor
  · intro e f h
    by_cases he : e = 0
    · subst e
      simpa using hη f (h.resolve_left (by simp))
    by_cases hf : f = 0
    · subst f
      simpa using hω e he
    exact add_pos (hω e he) (hη f hf)
  · intro x y u v
    rw [invω, invη]
