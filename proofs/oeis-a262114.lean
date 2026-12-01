import OMAStatements.S_oeis_a262114
import Mathlib

open OMA.S_oeis_a262114 List PowerSeries

lemma dg (b : ℕ) : digit b = fun k => b ^ k % 5 * b / 5 := by
  ext k
  rw [digit, ← Nat.mod_mul_right_div_self, pow_succ, Nat.mul_mod_mul_right]

lemma rr (b r n : ℕ) (hb : b % 5 = r + 1 := by omega)
    (ho : orderOf ((r + 1 : ℕ) : ZMod 5) = n := by rw [orderOf_eq_iff (by simp)]; decide) :
    row b = (range n).map fun k => (r + 1) ^ k % 5 * b / 5 := by
  rw [row, if_neg (by omega), ← ZMod.natCast_mod b 5, hb, ho, dg]
  simp_rw [Nat.pow_mod b, hb]

def bl (j t : ℕ) : ℕ :=
  [1, 2, 4, 3, 1, 3, 4, 2, 1, 4, 1, 1].getD t 0 * j + [0, 0, 1, 1, 0, 1, 2, 1, 0, 3, 1, 1].getD t 0

noncomputable def LL (N : ℕ) : List ℕ := (range N).flatMap fun k => row (k + 2)

lemma S (j : ℕ) : LL (5 * (j + 1)) = LL (5 * j) ++ (range 12).map (bl j) := by
  simp [LL, range_succ, mul_add]
  rw [rr _ 1 4, rr _ 2 4, rr _ 3 2, row, if_pos (by omega), dg, rr _ 0 1]
  simp [bl, range_succ]
  omega

lemma ln : ∀ j, (LL (5 * j)).length = 12 * j
  | 0 => rfl
  | j + 1 => by rw [S, length_append, ln j]; rfl

lemma H (n : ℕ) : a (n + 1) = bl (n / 12) (n % 12) := by
  by_cases h : n < 4
  · interval_cases n <;> simp [a, range_succ, rr 2 1 4, bl]
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (by omega : 5 * (n / 12 + 1) ≤ n + 1)
    show (LL _).getD n 0 = _
    rw [he, LL, range_add, flatMap_append, ← LL, getD_append _ _ _ _ (by rw [ln]; omega), S,
      getD_append_right _ _ _ _ (by rw [ln]; omega), ln, ← Nat.mod_def]
    simp [Nat.mod_lt]

lemma cn (c n : ℕ) [c.AtLeastTwo] (p : ℤ⟦X⟧) :
    coeff n (no_index (OfNat.ofNat c) * p) = OfNat.ofNat c * coeff n p := by
  rw [← map_ofNat (C (R := ℤ)), coeff_C_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a262114.main := by
  have hm : ∀ m, (a (m + 25) : ℤ) = 2 * a (m + 13) - a (m + 1) := fun m => by
    rw [H, H, H]
    simp only [show (m + 24) / 12 = m / 12 + 2 by omega, show (m + 24) % 12 = m % 12 by omega,
      show (m + 12) / 12 = m / 12 + 1 by omega, show (m + 12) % 12 = m % 12 by omega, bl]
    push_cast
    ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 25 := ⟨n - 25, by omega⟩
    exact hm m
  ext n
  rw [mul_add, mul_sub, mul_one, mul_left_comm]
  simp only [map_add, map_sub, coeff_mul_X_pow', cn, coeff_mk]
  by_cases hn : n < 25
  · interval_cases n <;> simp [H, bl, show a 0 = 0 by simp [a], coeff_X_pow, coeff_X_pow_mul',
      coeff_X, cn]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 25 := ⟨n - 25, by omega⟩
    simp [coeff_X_pow, coeff_X_pow_mul', coeff_X, cn, hm m]
