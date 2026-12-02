import OMAStatements.S_mo_131616

open scoped BigOperators
open OMA.S_mo_131616

private theorem diagonal_energy_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x : ℝ) :
    min b 1 * |x| - a * ((b + 1) / (2 * a)) ^ 2 ≤
      a * Real.exp (x + x) - b * x := by
  let k := (b + 1) / (2 * a)
  have hk : 2 * a * k = b + 1 := by
    dsimp [k]
    field_simp
  change min b 1 * |x| - a * k ^ 2 ≤ _
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, Real.exp_add]
    have hxexp : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hsq : x ^ 2 ≤ Real.exp x * Real.exp x := by
      simpa only [pow_two] using mul_le_mul hxexp hxexp hx (Real.exp_pos x).le
    have hcost : 0 ≤ a * x ^ 2 - (b + 1) * x + a * k ^ 2 := by
      calc
        0 ≤ a * (x - k) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
        _ = a * x ^ 2 - (2 * a * k) * x + a * k ^ 2 := by ring
        _ = _ := by rw [hk]
    linarith [mul_le_mul_of_nonneg_right (min_le_right b (1 : ℝ)) hx,
      mul_le_mul_of_nonneg_left hsq ha.le]
  · rw [abs_of_nonpos (le_of_not_ge hx)]
    have hp : 0 ≤ a * Real.exp (x + x) := mul_nonneg ha.le (Real.exp_pos _).le
    have hc : 0 ≤ a * k ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right (min_le_left b (1 : ℝ))
      (neg_nonneg.mpr (le_of_not_ge hx))]

private theorem energy_has_minimum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) :
    ∃ y, ∀ z, energy A b y ≤ energy A b z := by
  let c : Fin n → ℝ := fun i => min (b i) 1
  let C : Fin n → ℝ := fun i =>
    (A i i / 2) * ((b i + 1) / (2 * (A i i / 2))) ^ 2
  let M := energy A b 0 + ∑ i, C i
  have hc (i : Fin n) : 0 < c i := lt_min (hb i) zero_lt_one
  have hbound (z : Fin n → ℝ) : (∑ i, c i * |z i|) ≤ energy A b z + ∑ i, C i := by
    have hdiag : (∑ i, (A i i / 2) * Real.exp (z i + z i)) ≤
        (∑ i, ∑ j, A i j * Real.exp (z i + z j)) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (Finset.single_le_sum (f := fun j => A i j * Real.exp (z i + z j))
          (fun j _ => mul_nonneg (hA i j).le (Real.exp_pos _).le) (Finset.mem_univ i))
        (by norm_num)
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => diagonal_energy_bound (A i i / 2) (b i)
        (half_pos (hA i i)) (hb i) (z i))
    change (∑ i, (c i * |z i| - C i)) ≤
      ∑ i, ((A i i / 2) * Real.exp (z i + z i) - b i * z i) at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
    unfold energy
    linarith
  let R : Fin n → ℝ := fun i => M / c i
  let box : Set (Fin n → ℝ) := Set.Icc (fun i => -R i) R
  have hmem (z : Fin n → ℝ) (hz : energy A b z ≤ energy A b 0) : z ∈ box := by
    have hcoord (i : Fin n) : |z i| ≤ R i := by
      apply (le_div_iff₀ (hc i)).2
      calc
        |z i| * c i = c i * |z i| := mul_comm _ _
        _ ≤ ∑ j, c j * |z j| := Finset.single_le_sum
          (fun j _ => mul_nonneg (hc j).le (abs_nonneg (z j))) (Finset.mem_univ i)
        _ ≤ energy A b z + ∑ j, C j := hbound z
        _ ≤ M := by dsimp [M]; linarith
    exact ⟨fun i => (abs_le.mp (hcoord i)).1, fun i => (abs_le.mp (hcoord i)).2⟩
  have hcompact : IsCompact box := isCompact_Icc
  have hcont : Continuous (energy A b) := by
    unfold energy
    fun_prop
  obtain ⟨y, _, hy⟩ := hcompact.exists_isMinOn ⟨0, hmem 0 le_rfl⟩ hcont.continuousOn
  have hy0 : energy A b y ≤ energy A b 0 := hy (hmem 0 le_rfl)
  refine ⟨y, fun z => ?_⟩
  by_cases hz : energy A b z ≤ energy A b 0
  · exact hy (hmem z hz)
  · exact hy0.trans (le_of_not_ge hz)

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  classical
  intro n A b hA hsym hb
  obtain ⟨y, hy⟩ := energy_has_minimum A b hA hb
  refine ⟨y, hy, fun i => ?_⟩
  let d : Fin n → ℝ := fun j => if j = i then 1 else 0
  let z (t : ℝ) (j : Fin n) := y j + d j * t
  let K (j k : Fin n) := A j k * Real.exp (y j + y k)
  have hK (j k : Fin n) : K j k = K k j := by
    dsimp [K]
    rw [hsym j k, add_comm (y j) (y k)]
  have hz (j : Fin n) : HasDerivAt (fun t => z t j) (d j) 0 := by
    simpa [z] using ((hasDerivAt_id (0 : ℝ)).const_mul (d j)).const_add (y j)
  have hterm (j k : Fin n) :
      HasDerivAt (fun t => A j k * Real.exp (z t j + z t k))
        (K j k * (d j + d k)) 0 := by
    simpa [K, z, mul_assoc] using (((hz j).add (hz k)).exp.const_mul (A j k))
  have hquad : HasDerivAt (fun t => (∑ j, ∑ k, A j k * Real.exp (z t j + z t k)) / 2)
      ((∑ j, ∑ k, K j k * (d j + d k)) / 2) 0 :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm j k).div_const 2
  have hlin : HasDerivAt (fun t => ∑ j, b j * z t j) (∑ j, b j * d j) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hz j).const_mul (b j)
  have hmin : IsLocalMin (fun t => energy A b (z t)) 0 := by
    have hz0 : z 0 = y := by funext j; simp [z]
    exact (show IsMinOn (fun t => energy A b (z t)) Set.univ 0 from
      fun t _ => by
        change energy A b (z 0) ≤ energy A b (z t)
        rw [hz0]
        exact hy (z t)).isLocalMin Filter.univ_mem
  have hzero := hmin.hasDerivAt_eq_zero (show HasDerivAt
      (fun t => energy A b (z t))
      ((∑ j, ∑ k, K j k * (d j + d k)) / 2 - ∑ j, b j * d j) 0
      from hquad.sub hlin)
  have hrow : (∑ j, ∑ k, K j k * d j) = ∑ k, K i k := by
    simp [d, mul_ite]
  have hcol : (∑ j, ∑ k, K j k * d k) = ∑ k, K i k := by
    rw [Finset.sum_comm]
    simpa only [hK] using hrow
  simp only [mul_add, Finset.sum_add_distrib, hrow, hcol] at hzero
  have hb' : (∑ j, b j * d j) = b i := by simp [d, mul_ite]
  rw [hb'] at hzero
  have heq : (∑ k, K i k) = b i := by linarith
  simpa [K, Real.exp_add, mul_assoc] using heq
