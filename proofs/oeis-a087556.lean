import OMAStatements.S_oeis_a087556

open OMA.S_oeis_a087556

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087556.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hs, hp⟩ := h 4477 (by decide) (by decide)
  have h1 : b < 10 ^ (Nat.digits 10 b).length := Nat.lt_base_pow_length_digits (by norm_num)
  have h2 : 10 ^ (Nat.digits 10 b).length ≤ 10 * b :=
    Nat.base_pow_length_digits_le 10 b (by norm_num) hb.ne'
  unfold concat at hp
  rw [Nat.ofDigits_digits_append_digits] at hp
  obtain ⟨k, hk⟩ : ∃ k, k = (Nat.digits 10 b).length := ⟨_, rfl⟩
  rw [← hk] at h1 h2 hp
  obtain rfl : a = 4477 - b := by omega
  have hk5 : k < 5 := by
    by_contra hc
    have := Nat.pow_le_pow_right (show 0 < 10 by norm_num) (not_lt.1 hc)
    omega
  interval_cases k
  · omega
  · have : b < 10 := by omega
    interval_cases b <;> norm_num at hp
  · rcases hp.eq_one_or_self_of_dvd 11 (by omega) <;> omega
  · rcases hp.eq_one_or_self_of_dvd 37 (by omega) <;> omega
  · rcases hp.eq_one_or_self_of_dvd 11 (by omega) <;> omega
