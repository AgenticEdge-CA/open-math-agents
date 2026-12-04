import OMAStatements.S_mo_176020

open OMA.S_mo_176020 (F)

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  have hId : HasDerivAt (fun u : ℂ => u) 1 0 := hasDerivAt_id' _
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, hId, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [F]
    · change HasDerivAt (fun u : ℂ => u * t) t 0
      simpa only [one_mul] using hId.mul_const t
    · change HasDerivAt (fun u : ℂ => u * t ^ 2) (t ^ 2) 0
      simpa only [one_mul] using hId.mul_const (t ^ 2)
  · intro u t
    change u * (u * t ^ 2) = (u * t) ^ 2
    ring
  · intro x y z
    refine ⟨(z - y) / 2, x - z, (y + z) / 2, ?_, ?_, ?_⟩ <;> ring
