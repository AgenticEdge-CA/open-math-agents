import OMAStatements.S_mo_56749

theorem OMA.solution : type_of% @OMA.S_mo_56749.main := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    omega
  · intro ht
    by_cases hm : t ≤ m
    · exact ⟨t, 0, hm, Nat.zero_le n, (Nat.add_zero t).symm⟩
    · refine ⟨m, t - m, le_rfl, ?_, ?_⟩
      · omega
      · omega
