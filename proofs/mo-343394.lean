import OMAStatements.S_mo_343394

open OMA.S_mo_343394
open scoped Matrix.Norms.Elementwise

private theorem zeroTuple_semisimple :
    IsSemisimpleRing (generated (0 : Tuple 2)) := by
  have h : generated (0 : Tuple 2) = ⊥ := by
    apply le_antisymm _ bot_le
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact Subalgebra.zero_mem _
  rw [h]
  exact (Algebra.botEquiv ℝ (Mat 2)).toRingEquiv.isSemisimpleRing_iff.mpr
    (inferInstance : IsSemisimpleRing ℝ)

private def perturbation : Tuple 2 :=
  fun _ => Matrix.single 0 1 1

private theorem perturbation_admissible (t : ℝ) (ht : t ≠ 0) :
    admissible (0 : Tuple 2) (t • perturbation) := by
  rw [admissible, zero_add]
  intro hsemi
  let B := generated (t • perturbation)
  let N : Mat 2 := t • Matrix.single 0 1 1
  have hN : N ∈ B := Algebra.subset_adjoin ⟨0, rfl⟩
  let x : B := ⟨N, hN⟩
  have hxx : x * x = 0 := by
    apply Subtype.ext
    change N * N = 0
    simp [N]
  have hcomm (y : B) : Commute (y : Mat 2) N := by
    symm
    apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.property
    rintro _ ⟨i, rfl⟩
    exact Commute.refl N
  have hmem : x ∈ (⊥ : Ideal B).jacobson := by
    apply Ideal.mem_jacobson_iff.mpr
    intro y
    have hyx : y * x = x * y := Subtype.ext (hcomm y).eq
    have hsquare : y * x * (y * x) = 0 := by
      calc
        y * x * (y * x) = y * (x * y) * x := by simp only [mul_assoc]
        _ = y * (y * x) * x := by rw [hyx]
        _ = y * y * (x * x) := by simp only [mul_assoc]
        _ = 0 := by rw [hxx, mul_zero]
    refine ⟨1 - y * x, Ideal.mem_bot.mpr ?_⟩
    rw [mul_assoc, sub_mul, one_mul, hsquare, sub_zero]
    abel
  let _ : IsSemisimpleRing B := hsemi
  rw [Ideal.jacobson_bot, IsSemisimpleRing.jacobson_eq_bot] at hmem
  have hx := congrArg (fun z : B => (z : Mat 2) 0 1) (Ideal.mem_bot.mp hmem)
  exact ht (by simpa [x, N] using hx)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  have hzero : ¬ admissible (0 : Tuple 2) 0 := by
    rw [admissible, zero_add]
    exact fun hbad => hbad zeroTuple_semisimple
  let p : Seminorm ℝ (Tuple 2) := normSeminorm ℝ (Tuple 2)
  have hp (v : Tuple 2) (hv : p v = 0) : v = 0 := norm_eq_zero.mp hv
  obtain ⟨E, hE, hmin⟩ := h 2 0 (fun _ _ => Commute.refl 0)
    zeroTuple_semisimple p hp ⟨1 • perturbation, perturbation_admissible 1 one_ne_zero⟩
  have hpositive : 0 < p E := by
    apply lt_of_le_of_ne (apply_nonneg p E)
    intro he
    have hz := hp E he.symm
    subst E
    exact hzero hE
  have hbase : 0 < p perturbation := by
    apply lt_of_le_of_ne (apply_nonneg p perturbation)
    intro hb
    have hz := hp perturbation hb.symm
    have he := perturbation_admissible 1 one_ne_zero
    rw [hz, smul_zero] at he
    exact hzero he
  let t : ℝ := p E / 2 / p perturbation
  have ht : 0 < t := div_pos (div_pos hpositive (by norm_num)) hbase
  have hle := hmin (t • perturbation) (perturbation_admissible t ht.ne')
  have hscale : p (t • perturbation) = p E / 2 := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]
    exact div_mul_cancel₀ _ hbase.ne'
  rw [hscale] at hle
  linarith
