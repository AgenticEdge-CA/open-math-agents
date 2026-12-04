import OMAStatements.S_mo_220938

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  have h : (n + 1) * catalan n = Nat.choose (2 * n) n :=
    succ_mul_catalan_eq_centralBinom n
  simpa only [Nat.cast_mul] using congrArg (fun k : ℕ => (k : ℚ)) h
