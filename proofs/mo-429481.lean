import OMAStatements.S_mo_429481

open Matrix OMA.S_mo_429481

private noncomputable def frameScale (x : Fin 3 → ℝ) : ℝ := 1 + x 2 ^ 2

private theorem frameScale_pos (x : Fin 3 → ℝ) : 0 < frameScale x :=
  add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg (x 2))

private theorem frame_smooth (i : Fin 6) (j : Fin 4) :
    ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => frame x i j) := by
  fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop

private theorem frame_tangent (x : Fin 3 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (v : Fin 4 → ℝ) :
    tangentPair x (frame x *ᵥ v) := by
  unfold tangentPair
  constructor <;> simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    grobner

private theorem frame_left (x : Fin 3 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (v : Fin 4 → ℝ) (j : Fin 4) :
    ((frame x)ᵀ *ᵥ (frame x *ᵥ v)) j = frameScale x * v j := by
  fin_cases j <;>
    simp [frame, frameScale, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> grobner

private theorem frame_right (x : Fin 3 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (w : Fin 6 → ℝ)
    (hw : tangentPair x w) :
    frame x *ᵥ ((frame x)ᵀ *ᵥ w) = frameScale x • w := by
  obtain ⟨h₀, h₁⟩ := hw
  funext i
  fin_cases i <;>
    simp [frame, frameScale, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> grobner

theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  refine ⟨frame_smooth, ?_⟩
  intro x hx
  refine ⟨frame_tangent x hx, ?_⟩
  intro w hw
  have hs := (frameScale_pos x).ne'
  let v := (frameScale x)⁻¹ • ((frame x)ᵀ *ᵥ w)
  have hv : frame x *ᵥ v = w := by
    simp [v, Matrix.mulVec_smul, frame_right x hx w hw, smul_smul, hs]
  refine ⟨v, hv, ?_⟩
  intro u hu
  funext j
  apply mul_left_cancel₀ hs
  rw [← frame_left x hx u j, ← frame_left x hx v j, hu, hv]
