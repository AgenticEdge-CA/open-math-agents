import OMAStatements.S_mo_354390
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

-- Problem: When is $\lfloor C^n \rfloor \mod b$ efficiently computable?
-- Upstream: formal-conjectures statements/mo-354390.lean:0 (declaration OMA.S_mo_354390.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Idea: since α^(n+3) - 2α^(n+2) + α^(n+1) - α^n = 0, the integer combination of floors
-- equals 2*f2 + f0 - f3 - f1 with fractional parts f_k in [0,1), so it lies strictly
-- between -2 and 3, hence is one of -1, 0, 1, 2, all of which are in Icc (-2) 3.

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _ h n
  have key : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
    have e : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n
        = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
    rw [e, h, mul_zero]
  have a0 := Int.floor_le (α ^ n)
  have b0 := Int.lt_floor_add_one (α ^ n)
  have a1 := Int.floor_le (α ^ (n + 1))
  have b1 := Int.lt_floor_add_one (α ^ (n + 1))
  have a2 := Int.floor_le (α ^ (n + 2))
  have b2 := Int.lt_floor_add_one (α ^ (n + 2))
  have a3 := Int.floor_le (α ^ (n + 3))
  have b3 := Int.lt_floor_add_one (α ^ (n + 3))
  have lo : (-2 : ℤ) < ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ := by
    have : ((-2 : ℤ) : ℝ) < ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hi : ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ < (3 : ℤ) := by
    have : ((⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋ : ℤ) : ℝ) < ((3 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  refine Finset.prod_eq_zero
    (i := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋) ?_ (sub_self _)
  rw [Finset.mem_Icc]
  constructor <;> omega
