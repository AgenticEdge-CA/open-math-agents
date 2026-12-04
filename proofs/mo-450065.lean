import OMAStatements.S_mo_450065
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  dsimp
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro t ht
  have hdelay : max (t - 1) 0 = 0 := max_eq_right (sub_nonpos.mpr ht.2)
  rw [hdelay]
  constructor
  · norm_num
  · have h := ((hasDerivAt_id' t).const_mul (9 / 4 : ℝ)).const_sub (1 / 2 : ℝ)
    norm_num at h ⊢
    exact h
