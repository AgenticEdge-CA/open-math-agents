import OMAStatements.S_mo_280601

-- Problem: Isometric embedding of regular simplex into Riemannian manifold
-- Upstream: formal-conjectures statements/mo-280601.lean:0 (declaration OMA.S_mo_280601.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs hs2
  have hne : s ≠ 0 := ne_of_gt hs
  have h : s⁻¹ * s⁻¹ = 1 / 3 := by
    rw [← mul_inv, ← pow_two, hs2]
    norm_num
  have key : ∀ a b c d e f : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      (d = 1 ∨ d = -1) → (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) →
      a / s * (d / s) + b / s * (e / s) + c / s * (f / s) = (a * d + b * e + c * f) / 3 := by
    intro a b c d e f _ _ _ _ _ _
    have e1 : ∀ x y : ℝ, x / s * (y / s) = x * y * (s⁻¹ * s⁻¹) := by
      intro x y
      ring
    rw [e1, e1, e1, h]
    ring
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b <;>
      simp only [OMA.S_mo_280601.p, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, if_true, if_false,
        Bool.false_eq_true] <;>
      rw [key _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)] <;>
      norm_num
  · rintro ⟨a, b⟩ ⟨c, d⟩ hij
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact absurd rfl hij
      | (simp only [OMA.S_mo_280601.p, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, if_true,
          if_false, Bool.false_eq_true]
         rw [key _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
         norm_num)
