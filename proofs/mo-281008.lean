import OMAStatements.S_mo_281008

open OMA.S_mo_281008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281008.main) := by
  classical
  rintro ⟨c, hc, bound⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 : ℝ) (32 / c^2))
  have hm2 : 2 < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hmnat : 0 < m := by exact_mod_cast hmpos
  let a : Fin m := ⟨0, hmnat⟩
  let x : Fin m → ℝ := fun i => if i = a then 1 else 0
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    by_cases h : i = a <;> simp [x, h]
  have mean : sampleMean m 1 x = 1 / (m : ℝ) := by
    simp [sampleMean, x]
  have threshold : (1 + (m : ℝ) / 2) * sampleMean m 1 x ≤ ({a} : Finset (Fin m)).sum x := by
    rw [mean]
    simp only [Finset.sum_singleton]
    change (1 + (m : ℝ) / 2) * (1 / m) ≤ (if a = a then 1 else 0)
    rw [if_pos rfl, ← mul_div_assoc]
    apply (div_le_iff₀ hmpos).2
    linarith
  have tail : 1 / (m : ℝ) ≤ sampleTail m 1 x ((m : ℝ) / 2) := by
    unfold sampleTail
    rw [Nat.choose_one_right]
    apply div_le_div_of_nonneg_right _ hmpos.le
    exact_mod_cast Finset.card_pos.mpr
      ⟨{a}, Finset.mem_filter.mpr ⟨by simp, threshold⟩⟩
  have upper := bound m 1 x (by decide) hmnat hx ((m : ℝ) / 2) (by positivity)
  rw [mean] at upper
  have exponent : -c * ((m : ℝ) / 2)^2 * (1 / m) = -(c * m / 4) := by
    field_simp
    ring
  rw [exponent, Real.exp_neg] at upper
  have size : 32 < (m : ℝ) * c^2 :=
    (div_lt_iff₀ (sq_pos_of_pos hc)).mp (lt_of_le_of_lt (le_max_right _ _) hm)
  have series := Real.pow_div_factorial_le_exp (c * (m : ℝ) / 4) (show 0 ≤ c * (m : ℝ) / 4 by positivity) 2
  norm_num at series
  have large : (m : ℝ) < Real.exp (c * m / 4) := by
    nlinarith [mul_lt_mul_of_pos_right size hmpos]
  have impossible := (div_le_div_iff₀ hmpos (Real.exp_pos _)).mp
    (show 1 / (m : ℝ) ≤ 1 / Real.exp (c * m / 4) from tail.trans (by simpa only [one_div] using upper))
  linarith
