import OMAStatements.S_mo_235586
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by
  intro a b
  constructor
  · intro preserves
    have h : (1 : ℝ) - 0 = ((1 : ℤ) : ℝ) := by simp
    simpa using preserves 1 0 ⟨1, h⟩
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    refine ⟨k * n, ?_⟩
    calc
      ((k : ℝ) * x + b) - ((k : ℝ) * y + b) = (k : ℝ) * (x - y) := by ring
      _ = ((k * n : ℤ) : ℝ) := by rw [hn, Int.cast_mul]
