import OMAStatements.S_oeis_a176675
import Mathlib

open PowerSeries OMA.S_oeis_a176675 Finset Derivation

private lemma aList_eq : ∀ n, aList n = (List.range (n + 1)).map a
  | 0 | 1 => rfl
  | n + 2 => by
    rw [List.range_succ, List.map_append, ← aList_eq (n + 1)]
    change aList (n + 1) ++ [_] = _
    congr 2; simp [a, aList, aList_eq (n + 1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a176675.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  set F : ℤ⟦X⟧ := mk a with hF
  have hc (k : ℕ) : coeff (k + 1) (F - 1 - X * F ^ 2) = -1 := by
    rw [map_sub, map_sub, coeff_succ_X_mul, sq, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [hF]
    cases k with
    | zero => simp [a, aList]
    | succ k =>
      rw [sub_eq_iff_eq_add]
      conv_lhs => simp [a, aList, aList_eq (k + 1)]
      rw [sub_eq_neg_add]
      exact congrArg (-1 + ·) (sum_congr rfl fun p hp => by simp [a, mem_range.1 hp])
  have he : (1 - X) * (F - 1 - X * F ^ 2) = -X := by
    ext (_ | _ | k) <;> simp [sub_mul, coeff_succ_X_mul, coeff_X, hc] <;> simp [hF, a, aList]
  set H : ℤ⟦X⟧ := X * F with hH
  have hs : (1 - X) * (1 - 2 * H) ^ 2 = 1 - 5 * X + 8 * X ^ 2 := by
    linear_combination (-4 * X) * he
  have z (k : ℕ) [k.AtLeastTwo] : derivative ℤ (OfNat.ofNat k : ℤ⟦X⟧) = 0 := map_natCast _ k
  have hd := congrArg (derivative ℤ) hs
  simp [leibniz, leibniz_pow, z] at hd
  have hE : (1 - 6 * X + 13 * X ^ 2 - 8 * X ^ 3) * derivative ℤ H
      + (2 - 8 * X + 4 * X ^ 2) * H - (1 - 4 * X + 2 * X ^ 2) = 0 :=
    (mul_eq_zero.1 (by
      linear_combination (1 - 5 * X + 8 * X ^ 2) * hd - (-5 + 16 * X) * hs
        : (-4 * (1 - 2 * H)) * _ = 0)).resolve_left fun h => by
      simpa [hH, map_ofNat] using congrArg constantCoeff h
  have dH (k : ℕ) : coeff k (derivative ℤ H) = (k + 1) * a k := by
    rw [coeff_derivative]; simp [hH, hF, mul_comm]
  have cH (k : ℕ) : coeff (k + 1) H = a k := by simp [hH, hF]
  simp only [← map_ofNat (C (R := ℤ))] at hE
  have c := congrArg (coeff (m + 3)) hE
  simp [mul_add, add_mul, sub_mul, mul_assoc, pow_succ, dH, cH,
    coeff_succ_X_mul, coeff_X, coeff_C_mul, -eq_intCast] at c ⊢
  linarith
