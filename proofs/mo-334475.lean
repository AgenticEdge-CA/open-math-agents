import OMAStatements.S_mo_334475

theorem OMA.solution : type_of% @OMA.S_mo_334475.main := by
  intro n
  constructor
  · rintro ⟨d, lower, upper, divides⟩
    refine ⟨d, ?_⟩
    rw [Nat.gcd_eq_left divides]
    exact ⟨lower, upper⟩
  · rintro ⟨x, lower, upper⟩
    exact ⟨Nat.gcd x n, lower, upper, Nat.gcd_dvd_right x n⟩
