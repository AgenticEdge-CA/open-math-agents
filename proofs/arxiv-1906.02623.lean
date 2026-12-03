import OMAStatements.S_arxiv_1906_02623

open OMA.S_arxiv_1906_02623

private theorem entry_sum (i j n : ℕ) (hj : j < n) :
    (i + 1 + j).choose (i + 1) =
      ∑ k ∈ Finset.range n, i.choose k * (j + 1).choose (k + 1) := by
  calc
    _ = (i + (j + 1)).choose j := by
      rw [show i + 1 + j = i + (j + 1) by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    _ = ∑ k ∈ Finset.range (j + 1), i.choose k * (j + 1).choose (j - k) := by
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    _ = ∑ k ∈ Finset.range (j + 1), i.choose k * (j + 1).choose (k + 1) := by
      apply Finset.sum_congr rfl
      intro k hk
      have := Finset.mem_range.mp hk
      rw [Nat.choose_symm_of_eq_add (n := j + 1) (a := j - k) (b := k + 1) (by omega)]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hj)
      intro k _ hk
      simp only [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (show j + 1 < k + 1 by omega), mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  let L : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => (i.val.choose k.val : ℤ)
  let U : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun k j => ((j.val + 1).choose (k.val + 1) : ℤ)
  have hL : L.IsLowerTriangular := by
    intro i k h
    have h' : i.val < k.val := h
    simp [L, Nat.choose_eq_zero_of_lt h']
  have hU : U.IsUpperTriangular := by
    intro k j h
    have h' : j.val < k.val := h
    simp [U, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ h')]
  have factor : binomMatrix n = L * U := by
    ext i j
    simp only [binomMatrix, Matrix.of_apply, Matrix.mul_apply, L, U]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (i.val.choose k : ℤ) * ((j.val + 1).choose (k + 1) : ℤ)) n]
    exact_mod_cast entry_sum i.val j.val n j.isLt
  rw [factor, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL,
    Matrix.det_of_isUpperTriangular hU]
  simp [L, U]
