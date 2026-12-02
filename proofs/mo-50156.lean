import OMAStatements.S_mo_50156
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

open OMA.S_mo_50156

private def total : Vec →ₗ[ℝ] ℝ where
  toFun x := x 0 + x 1 + x 2
  map_add' x y := by simp only [Pi.add_apply]; abel
  map_smul' r x := by simp [mul_add]

private lemma plane_dim : Module.finrank ℝ (LinearMap.ker total) = 2 := by
  have hr : LinearMap.range total = ⊤ := LinearMap.range_eq_top.mpr (by
    intro a
    exact ⟨![a, 0, 0], by simp [total]⟩)
  have h := total.finrank_range_add_finrank_ker
  rw [hr] at h
  simp at h
  omega

private lemma compact_ball (W : Submodule ℝ Vec) : IsCompact (testBall W) := by
  have hc : Continuous (fun y : Vec => ∑ j, |y j|) := by fun_prop
  apply (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset
  · exact W.closed_of_finiteDimensional.inter (isClosed_le hc continuous_const)
  · intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
    intro i
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)).trans hy.2

private def peak (i : Fin 3) : Vec := fun j => if j = i then 2 else -1

private lemma peak_mem (i : Fin 3) : peak i ∈ LinearMap.ker total := by
  fin_cases i <;> simp (disch := decide) [LinearMap.mem_ker, total, peak] <;> norm_num

-- A vector in the unit ball attaining the peak has all its mass on one axis.
private lemma unique_peak {a b c : ℝ} (h : |a| + |b| + |c| ≤ 1)
    (hp : 2 ≤ 2*a - b - c) : a = 1 ∧ b = 0 ∧ c = 0 := by
  have hb : |b| = 0 := by
    linarith [le_abs_self a, neg_abs_le b, neg_abs_le c, abs_nonneg b, abs_nonneg c]
  have hc : |c| = 0 := by
    linarith [le_abs_self a, neg_abs_le b, neg_abs_le c, abs_nonneg c]
  obtain rfl := abs_eq_zero.mp hb
  obtain rfl := abs_eq_zero.mp hc
  simp_all only [abs_zero, add_zero, sub_zero, and_self, and_true]
  linarith [le_abs_self a]

private lemma axis_of_peak (W : Submodule ℝ Vec) (i : Fin 3)
    (hn : ‖peak i‖ = sSup (pairing (peak i) '' testBall W)) :
    Pi.single i (1 : ℝ) ∈ W := by
  have hne : (testBall W).Nonempty := ⟨0, W.zero_mem, by simp⟩
  obtain ⟨y, hy, hmax⟩ := (compact_ball W).exists_sSup_image_eq hne
    (f := pairing (peak i)) (by unfold pairing; fun_prop)
  have hp : 2 ≤ pairing (peak i) y := by
    rw [← hmax, ← hn]
    simpa [peak, Real.norm_eq_abs] using (norm_le_pi_norm (peak i) i)
  have hb := hy.2
  rw [Fin.sum_univ_three] at hb
  have he : y = Pi.single i (1 : ℝ) := by
    fin_cases i <;> simp (disch := decide) [pairing, peak, Fin.sum_univ_three] at hp
    · obtain ⟨ha, hb', hc⟩ := unique_peak (a := y 0) (b := y 1) (c := y 2) hb (by linarith)
      funext j; fin_cases j <;> simp (disch := decide) [ha, hb', hc]
    · obtain ⟨ha, hb', hc⟩ := unique_peak (a := y 1) (b := y 0) (c := y 2) (by linarith) (by linarith)
      funext j; fin_cases j <;> simp (disch := decide) [ha, hb', hc]
    · obtain ⟨ha, hb', hc⟩ := unique_peak (a := y 2) (b := y 0) (c := y 1) (by linarith) (by linarith)
      funext j; fin_cases j <;> simp (disch := decide) [ha, hb', hc]
  exact he ▸ hy.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50156.main) := by
  intro H
  obtain ⟨W, hw, hn⟩ := H _ plane_dim
  have axes (i : Fin 3) := axis_of_peak W i (hn _ (peak_mem i))
  -- The three forced maximizers span the ambient space.
  have ht : W = ⊤ := by
    apply top_unique
    intro x _
    have hs : (∑ i, x i • Pi.single i (1 : ℝ)) ∈ W :=
      W.sum_mem fun i _ => W.smul_mem _ (axes i)
    convert hs using 1
    ext j
    simp [Pi.single_apply]
  rw [ht] at hw
  norm_num [Vec] at hw
