import OMAStatements.S_mo_396911

open OMA.S_mo_396911
open scoped BigOperators

private def signValue (b : Bool) : ℝ := if b then 1 else -1

private lemma sign_sq (b : Bool) : signValue b ^ 2 = 1 := by
  cases b <;> norm_num [signValue]

private lemma sum_sign {m : ℕ} (i : Fin m) :
    (∑ s : Fin m → Bool, signValue (s i)) = 0 := by
  classical
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun s j => !(s j)
      invFun := fun s j => !(s j)
      left_inv := by intro s; funext j; simp
      right_inv := by intro s; funext j; simp }
  have negated (s : Fin m → Bool) : signValue (flip s i) = -signValue (s i) := by
    change signValue (!(s i)) = -signValue (s i)
    cases s i <;> norm_num [signValue]
  have h := flip.sum_comp (fun s => signValue (s i))
  simp only [negated, Finset.sum_neg_distrib] at h
  linarith

private lemma sign_exp_bound {m : ℕ} (a : Fin m → ℝ) :
    (∑ s : Fin m → Bool, Real.exp (∑ j, a j * signValue (s j))) ≤
      2 ^ m * Real.exp (∑ j, (a j)^2 / 2) := by
  classical
  have coord (x : ℝ) : (∑ b, Real.exp (x * signValue b)) ≤
      2 * Real.exp (x^2 / 2) := by
    have h := Real.cosh_le_exp_half_sq x
    rw [Real.cosh_eq] at h
    simp [signValue]
    linarith
  calc
    _ = ∏ j, ∑ b : Bool, Real.exp (a j * signValue b) := by
      simp only [Real.exp_sum, Fintype.prod_sum]
    _ ≤ ∏ j, (2 * Real.exp ((a j)^2 / 2)) := by
      apply Finset.prod_le_prod
      · intro j hj
        positivity
      · intro j hj
        exact coord (a j)
    _ = _ := by simp [Finset.prod_mul_distrib, Real.exp_sum]

private def blockValue {m : ℕ} (b : Bool) (s : Fin m → Bool) (i : Bool × Fin m) : ℝ :=
  if i.1 = b then signValue (s i.2) else 0

private lemma block_dot {m : ℕ} (v : Bool × Fin m → ℝ) (b : Bool) (s : Fin m → Bool) :
    (∑ i, v i * blockValue b s i) = ∑ j, v (b,j) * signValue (s j) := by
  cases b <;> simp [Fintype.sum_prod_type, blockValue]

private lemma block_mgf {m : ℕ} (v : Bool × Fin m → ℝ) (t : ℝ) :
    mean (fun b s => Real.exp (t * ∑ i, v i * blockValue b s i)) ≤
      Real.exp (t^2 * (∑ i, (v i)^2) / 2) := by
  have bound (b : Bool) :
      (∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * blockValue b s i)) ≤
        2 ^ m * Real.exp (t^2 * (∑ i, (v i)^2) / 2) := by
    simp only [block_dot, Finset.mul_sum, ← mul_assoc]
    apply (sign_exp_bound (fun j => t * v (b,j))).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have part : (∑ j, (v (b,j))^2) ≤ ∑ i, (v i)^2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases b <;> linarith [Finset.sum_nonneg (s := Finset.univ)
        (fun (j : Fin m) _ => sq_nonneg (v (true,j))), Finset.sum_nonneg (s := Finset.univ)
        (fun (j : Fin m) _ => sq_nonneg (v (false,j)))]
    simp only [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]
    gcongr
  unfold mean
  apply (div_le_iff₀ (by positivity)).2
  linarith [bound false, bound true]


private lemma mean_blocks {m : ℕ} (f : Bool → ℝ) :
    mean (m := m) (fun b _ => f b) = (f false + f true) / 2 := by
  simp [mean, Fintype.card_pi]
  field_simp

private lemma block_square {m : ℕ} (b : Bool) (s : Fin m → Bool) (i : Bool × Fin m) :
    blockValue b s i ^ 2 = if i.1 = b then 1 else 0 := by
  by_cases h : i.1 = b <;> simp [blockValue, h, sign_sq]

private lemma mean_square {m : ℕ} (i : Bool × Fin m) :
    mean (fun b s => blockValue b s i ^ 2) = 1 / 2 := by
  simp only [block_square, mean_blocks]
  rcases i with ⟨b,j⟩
  cases b <;> norm_num

private noncomputable def weight {m : ℕ} (n : ℕ) (i : Bool × Fin m) : ℝ :=
  if i.1 then 0 else (n : ℝ)⁻¹

theorem OMA.solution : type_of% @OMA.S_mo_396911.main := by
  classical
  intro K hK
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K)
  have hnR : 0 < (n : ℝ) := by linarith
  have hnN : 0 < n := by exact_mod_cast hnR
  refine ⟨n^2, by positivity, blockValue, weight n, ?_, ?_, ?_, ?_, block_mgf, ?_⟩
  · rintro ⟨b,j⟩
    cases b <;> simp [weight, hnR.le]
  · simp [weight, Fintype.sum_prod_type, hnR.ne']
  · rintro ⟨b,j⟩
    cases b <;> simp [mean, blockValue, sum_sign]
  · intro b s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp [block_square]
  · have fluct (b : Bool) (s : Fin (n^2) → Bool) :
        |∑ i, weight n i * (blockValue b s i ^ 2 -
          mean (fun c r => blockValue c r i ^ 2))| = (n : ℝ) / 2 := by
      have centered : (∑ i, weight n i * (blockValue b s i ^ 2 -
          mean (fun c r => blockValue c r i ^ 2))) =
          (if b then -((n : ℝ) / 2) else (n : ℝ) / 2) := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [mean_square]
        simp only [block_square]
        cases b <;> (simp [weight]; field_simp <;> ring)
      rw [centered]
      cases b <;> simp [abs_of_nonneg (show 0 ≤ (n : ℝ) / 2 by positivity)]
    simp only [fluct, mean_blocks]
    have hratio : 1 < (n : ℝ) / 2 / K := by
      apply (lt_div_iff₀ hK).2
      linarith
    linarith [Real.add_one_le_exp ((n : ℝ) / 2 / K)]

