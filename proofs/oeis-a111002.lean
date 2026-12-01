import OMAStatements.S_oeis_a111002

open OMA.S_oeis_a111002 in
theorem OMA.solution : type_of% @OMA.S_oeis_a111002.main := by
  have hc : ∀ n : ℕ, a n = (n ^ 2 + n + 1) * (if n % 7 = 3 then 7 else 1) := by
    rintro (_ | k)
    · decide
    have key : ∀ x : ZMod 7, (x ^ 2 + x + 1 = 0 ∧ x ^ 2 + 5 * x + 7 = 0) ↔ x = 2 := by decide
    have hB := Nat.gcd_dvd_left (k ^ 2 + k + 1) (k ^ 2 + 5 * k + 7)
    have hC := Nat.gcd_dvd_right (k ^ 2 + k + 1) (k ^ 2 + 5 * k + 7)
    have h14 : Nat.gcd (k ^ 2 + k + 1) (k ^ 2 + 5 * k + 7) ∣ 14 := by
      refine (Nat.dvd_add_right (dvd_mul_of_dvd_right hC (2 * k))).mp ?_
      rw [show 2 * k * (k ^ 2 + 5 * k + 7) + 14
        = (2 * k + 7) * (k ^ 2 + k + 1) + (k ^ 2 + 5 * k + 7) by ring]
      exact dvd_add (dvd_mul_of_dvd_right hB _) hC
    have ho : ¬ 2 ∣ k ^ 2 + k + 1 := by
      have : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases this with h | h <;> simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h]
    have h7 : (7 ∣ k ^ 2 + k + 1 ∧ 7 ∣ k ^ 2 + 5 * k + 7) ↔ k % 7 = 2 := by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [key]
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast] at hv
        exact hv
      · intro h
        exact (ZMod.natCast_mod k 7).symm.trans (congrArg (Nat.cast : ℕ → ZMod 7) h)
    have a2 : k % 7 = 2 → 7 ∣ Nat.gcd (k ^ 2 + k + 1) (k ^ 2 + 5 * k + 7) :=
      fun h => Nat.dvd_gcd (h7.mpr h).1 (h7.mpr h).2
    have a3 : 7 ∣ Nat.gcd (k ^ 2 + k + 1) (k ^ 2 + 5 * k + 7) → k % 7 = 2 :=
      fun h => h7.mp ⟨h.trans hB, h.trans hC⟩
    unfold a f
    rw [show (k + 1) ^ 4 + (k + 1) ^ 2 + 1 = (k ^ 2 + 3 * k + 3) * (k ^ 2 + k + 1) by ring,
      show (k + 1 + 1) ^ 4 + (k + 1 + 1) ^ 2 + 1
        = (k ^ 2 + 3 * k + 3) * (k ^ 2 + 5 * k + 7) by ring,
      Nat.gcd_mul_left, show (k + 1) ^ 2 + (k + 1) + 1 = k ^ 2 + 3 * k + 3 by ring]
    congr 1
    have a1 : ¬ 2 ∣ Nat.gcd (k ^ 2 + k + 1) (k ^ 2 + 5 * k + 7) := fun h => ho (h.trans hB)
    have hl := Nat.le_of_dvd (by norm_num) h14
    generalize Nat.gcd (k ^ 2 + k + 1) (k ^ 2 + 5 * k + 7) = g at *
    split_ifs <;> interval_cases g <;> omega
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 21 := ⟨n - 21, by omega⟩
  rw [show m + 21 - 7 = m + 14 by omega, show m + 21 - 14 = m + 7 by omega,
    Nat.add_sub_cancel, hc, hc, hc, hc]
  split_ifs <;> first | omega | (push_cast; ring)
