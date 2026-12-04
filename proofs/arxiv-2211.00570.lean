import OMAStatements.S_arxiv_2211_00570

-- Problem: SO(3)-Knot States and the Volume Conjecture
-- Upstream: formal-conjectures statements/arxiv-2211.00570.lean:0 (declaration OMA.S_arxiv_2211_00570.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2211_00570 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00570.main := by
  intro r _ n
  have hn : n ≠ 0 := by
    have h : ((2 * r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact h
  refine ⟨?_, ?_⟩
  · intro τ
    funext p q
    simp only [meridian, thetaSection]
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  · intro f p q
    simp only [meridian, longitude]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    field_simp
    ring
