import OMAStatements.S_mo_297153

-- Problem: Closed form of a Fredholm number
-- Upstream: formal-conjectures statements/mo-297153.lean:0 (declaration OMA.S_mo_297153.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by
  intro β n
  have shift (i : ℕ) : β ^ (2 ^ (i + 1) : ℕ) = (β ^ 2) ^ (2 ^ i : ℕ) := by
    rw [pow_succ (2 : ℕ) i, Nat.mul_comm (2 ^ i) 2, pow_mul]
  simpa only [pow_zero, pow_one, shift, add_comm] using
    Finset.sum_range_succ' (fun i : ℕ => β ^ (2 ^ i : ℕ)) n
