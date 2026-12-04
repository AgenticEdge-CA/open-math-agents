import OMAStatements.S_mo_401389

-- Problem: Finite version of Mehlers formula?
-- Upstream: formal-conjectures statements/mo-401389.lean:0 (declaration OMA.S_mo_401389.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Proves exactly the stated target.

open OMA.S_mo_401389

namespace OMA.MO401389

theorem hrec (n : ℕ) (x : ℝ) :
    hermite (n + 2) x = 2 * x * hermite (n + 1) x - 2 * ((n : ℝ) + 1) * hermite n x := by
  have h := hermite.eq_3 x n
  push_cast at h
  exact h

/-- Christoffel-Darboux step, off the diagonal. -/
theorem step_ne (n : ℕ) (x y : ℝ) (h : x ≠ y) :
    boundary (n + 1) x y = boundary n x y +
      hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr h
  have hf : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [boundary, boundary, if_neg h, if_neg h, hrec n x, hrec n y, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Confluent Christoffel-Darboux step, on the diagonal. -/
theorem step_eq (n : ℕ) (x : ℝ) :
    boundary (n + 1) x x = boundary n x x +
      hermite (n + 1) x * hermite (n + 1) x / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
  cases n with
  | zero =>
    have h0 := hermite.eq_1 x
    have h1 := hermite.eq_2 x
    have h2 := hrec 0 x
    rw [boundary, boundary, if_pos rfl, if_pos rfl]
    simp only [zero_add] at h2 ⊢
    rw [h2, h1, h0]
    norm_num [Nat.factorial]
    ring
  | succ m =>
    have hf : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
    have e3 := hrec (m + 1) x
    have e2 := hrec m x
    rw [boundary, boundary, if_pos rfl, if_pos rfl]
    simp only [Nat.add_sub_cancel]
    rw [e3, e2, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp
    ring

theorem step (n : ℕ) (x y : ℝ) :
    boundary (n + 1) x y = boundary n x y +
      hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
  by_cases h : x = y
  · subst h
    exact step_eq n x
  · exact step_ne n x y h

theorem base (x y : ℝ) : boundary 0 x y = 1 := by
  have h0x := hermite.eq_1 x
  have h0y := hermite.eq_1 y
  have h1x := hermite.eq_2 x
  have h1y := hermite.eq_2 y
  by_cases h : x = y
  · subst h
    rw [boundary, if_pos rfl]
    simp only [zero_add] at h1x ⊢
    rw [h0x]
    norm_num [Nat.factorial]
  · have hxy : x - y ≠ 0 := sub_ne_zero.mpr h
    rw [boundary, if_neg h]
    simp only [zero_add] at h1x h1y ⊢
    rw [h0x, h0y, h1x, h1y]
    norm_num [Nat.factorial]
    field_simp

end OMA.MO401389

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_zero, OMA.MO401389.base, hermite.eq_1, hermite.eq_1]
    norm_num [Nat.factorial]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, OMA.MO401389.step N x y]
    ring
