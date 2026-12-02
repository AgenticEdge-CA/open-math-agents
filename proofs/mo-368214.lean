import OMAStatements.S_mo_368214

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ hcomm
  -- The commutator with a positive power grows linearly in its exponent.
  have comm_pow (n : ℕ) :
      Q * P ^ (n + 1) - P ^ (n + 1) * Q =
        ((n + 1 : ℕ) : ℂ) • (Complex.I • P ^ n) := by
    induction n with
    | zero => simpa using hcomm
    | succ n ih =>
      calc
        Q * P ^ (n + 1 + 1) - P ^ (n + 1 + 1) * Q =
            (Q * P - P * Q) * P ^ (n + 1) +
              P * (Q * P ^ (n + 1) - P ^ (n + 1) * Q) := by
          rw [pow_succ' P (n + 1)]
          noncomm_ring
        _ = ((n + 1 + 1 : ℕ) : ℂ) • (Complex.I • P ^ (n + 1)) := by
          rw [hcomm, ih, smul_mul_assoc, one_mul, mul_smul_comm, mul_smul_comm,
            ← pow_succ' P n]
          simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          abel
  have norm_comm_pow (n : ℕ) :
      ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ = ((n : ℝ) + 1) * ‖P ^ n‖ := by
    rw [comm_pow, norm_smul, norm_smul, Complex.norm_I, one_mul,
      Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have pow_ne (n : ℕ) : P ^ n ≠ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hzero
      have h := norm_comm_pow n
      rw [hzero, mul_zero, zero_mul, sub_self, norm_zero] at h
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hp : 0 < ‖P ^ n‖ := norm_pos_iff.mpr ih
      exact (ne_of_gt (mul_pos hn hp)) h.symm
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hp : 0 < ‖P ^ n‖ := norm_pos_iff.mpr (pow_ne n)
  have hbound : ((n : ℝ) + 1) * ‖P ^ n‖ ≤ (2 * ‖Q‖ * ‖P‖) * ‖P ^ n‖ := by
    calc
      ((n : ℝ) + 1) * ‖P ^ n‖ = ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ :=
        (norm_comm_pow n).symm
      _ ≤ ‖Q * P ^ (n + 1)‖ + ‖P ^ (n + 1) * Q‖ := norm_sub_le _ _
      _ ≤ ‖Q‖ * ‖P ^ (n + 1)‖ + ‖P ^ (n + 1)‖ * ‖Q‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = (2 * ‖Q‖) * ‖P ^ (n + 1)‖ := by ring
      _ ≤ (2 * ‖Q‖) * (‖P‖ * ‖P ^ n‖) := by
        rw [pow_succ' P n]
        exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
      _ = (2 * ‖Q‖ * ‖P‖) * ‖P ^ n‖ := by ring
  have := le_of_mul_le_mul_right hbound hp
  linarith
