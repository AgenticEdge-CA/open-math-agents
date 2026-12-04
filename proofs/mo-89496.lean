import OMAStatements.S_mo_89496

open scoped lp
open Submodule Filter
open OMA.S_mo_89496

private lemma eventually_zero_of_span
    (x : ℓ²(ℕ, ℝ)) (hx : x ∈ span ℝ (Set.range (fun i : ℕ =>
      (lp.single 2 i 1 : ℓ²(ℕ, ℝ))))) : ∀ᶠ n in atTop, x n = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    filter_upwards [eventually_gt_atTop i] with n hn
    simp [lp.single_apply, Pi.single_eq_of_ne hn.ne']
  | zero => simp
  | add y z _ _ hy hz =>
    filter_upwards [hy, hz] with n hn hm
    simp [hn, hm]
  | smul c y _ hy =>
    filter_upwards [hy] with n hn
    simp [lp.coeFn_smul, hn]

private lemma geometric_mem : Memℓp (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
  apply memℓp_gen
  have h := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)^2) (by norm_num) (by norm_num)
  convert h using 1
  ext n
  norm_num [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ)^n),
    ← pow_mul, Nat.mul_comm]
  rw [Nat.mul_comm, pow_mul]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_89496.main := by
  classical
  constructor
  · intro E ι _ _ _ T b a hT hb
    unfold positiveSpace
    apply le_antisymm
    · apply Submodule.topologicalClosure_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      apply (le_iSup (fun r : {r : ℝ // 0 < r} => LinearMap.ker (T.toLinearMap - (r : ℝ) • LinearMap.id)) ⟨a i, hi⟩ : _ ≤ _) (show b i ∈ LinearMap.ker (T.toLinearMap - a i • LinearMap.id) from ?_)
      simpa [LinearMap.mem_ker, sub_eq_zero] using hb i
    · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
      apply iSup_le
      intro r x hx
      have he : T x = (r : ℝ) • x := by
        simpa [LinearMap.mem_ker, sub_eq_zero] using hx
      apply mem_closure_of_tendsto (b.hasSum_repr x) (Eventually.of_forall ?_)
      intro s
      apply Submodule.sum_mem
      intro i _
      by_cases hi : 0 < a i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hs := hT.isSymmetric (b i) x
        change inner ℝ (T (b i)) x = inner ℝ (b i) (T x) at hs
        rw [hb, he, real_inner_smul_left, real_inner_smul_right] at hs
        have hz : inner ℝ (b i) x = 0 := by
          apply (mul_eq_zero.mp (show (a i - r.val) * inner ℝ (b i) x = 0 by linarith)).resolve_left
          have := r.property
          linarith
        simp [b.repr_apply_apply, hz]
  · let x : ℓ²(ℕ, ℝ) := ⟨_, geometric_mem⟩
    have hcoord (n : ℕ) : x n ≠ 0 := by
      change (1 / 2 : ℝ)^n ≠ 0
      positivity
    have hx : x ≠ 0 := fun h => hcoord 0 (by simp [h])
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, hx]
    have ho : Orthonormal ℝ ((↑) : ({u} : Set ℓ²(ℕ, ℝ)) → ℓ²(ℕ, ℝ)) := by
      apply orthonormal_subsingleton_iff.mpr
      rintro ⟨y, hy⟩
      simpa [Set.mem_singleton_iff.mp hy] using hu
    obtain ⟨w, d, hw, hd⟩ := ho.exists_hilbertBasis_extension
    let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := ⟨LinearIsometryEquiv.refl ℝ _⟩
    refine ⟨ℕ, w, b, d, ?_⟩
    intro eqspan
    have hm : u ∈ span ℝ (Set.range b) := by
      rw [eqspan]
      apply Submodule.subset_span
      exact ⟨⟨u, hw (Set.mem_singleton u)⟩, by rw [hd]⟩
    have hbfun : ⇑b = fun i : ℕ => (lp.single 2 i 1 : ℓ²(ℕ, ℝ)) := by
      funext i
      rw [← b.repr_symm_single]
      rfl
    rw [hbfun] at hm
    have hev := eventually_zero_of_span u hm
    obtain ⟨n, hn⟩ := hev.exists
    exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) (hcoord n)) hn
