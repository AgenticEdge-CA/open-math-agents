import OMAStatements.S_mo_368780
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_368780.main := by
  refine ⟨by simp, mul_zero _, by simp, by simp, ?_⟩
  norm_num
