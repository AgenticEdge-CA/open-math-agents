import OMAStatements.S_mo_351785

-- Problem: Naive generalization of determinant from matrices to higher rank tensors
-- Upstream: formal-conjectures statements/mo-351785.lean:0 (declaration OMA.S_mo_351785.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

open OMA.S_mo_351785 in
theorem OMA.sol_sign_mul {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    sign (a * b) = sign a * sign b := by
  simp [sign, Equiv.Perm.sign_mul]

open OMA.S_mo_351785 in
theorem OMA.sol_sign_sq {n : ℕ} (a : Equiv.Perm (Fin n)) :
    sign a * sign a = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;> simp [sign, h]

open OMA.S_mo_351785 in
theorem OMA.sol_part1 (n r : ℕ) (T : (Fin r → Fin n) → ℝ) (τ : Fin r → Equiv.Perm (Fin n)) :
    cayley n r (fun x => T (fun j => τ j (x j))) =
      (∏ j, sign (τ j)) * cayley n r T := by
  unfold cayley
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun j => Equiv.mulLeft (τ j))) _ _ ?_
  intro σ
  have h1 : (∏ j, sign ((Equiv.piCongrRight (fun j => Equiv.mulLeft (τ j))) σ j)) =
      (∏ j, sign (τ j)) * ∏ j, sign (σ j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro j _
    simp [OMA.sol_sign_mul]
  have h2 : (∏ j, sign (τ j)) * (∏ j, sign (τ j)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun j _ => OMA.sol_sign_sq (τ j))
  rw [h1]
  have h3 : (∏ i, T (fun j => ((Equiv.piCongrRight (fun j => Equiv.mulLeft (τ j))) σ j) i)) =
      ∏ i, T (fun j => τ j (σ j i)) := by
    refine Finset.prod_congr rfl ?_
    intro i _
    simp
  rw [h3]
  calc (∏ j, sign (σ j)) * ∏ i, T (fun j => τ j (σ j i))
      = ((∏ j, sign (τ j)) * (∏ j, sign (τ j))) *
          ((∏ j, sign (σ j)) * ∏ i, T (fun j => τ j (σ j i))) := by rw [h2, one_mul]
    _ = _ := by ring

open OMA.S_mo_351785 in
theorem OMA.sol_part2 (n r : ℕ) (T : (Fin r → Fin n) → ℝ) (hn : 2 ≤ n) (hr : Odd r) :
    cayley n r T = 0 := by
  unfold cayley
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    simp [Fin.ext_iff] at h
  have hs : sign (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) = -1 := by
    simp [sign, Equiv.Perm.sign_swap hne]
  have key : (∑ σ : Fin r → Equiv.Perm (Fin n), (∏ j, sign (σ j)) * ∏ i, T (fun j => σ j i)) =
      -(∑ σ : Fin r → Equiv.Perm (Fin n), (∏ j, sign (σ j)) * ∏ i, T (fun j => σ j i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin r =>
      Equiv.mulRight (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩))) _ _ ?_
    intro σ
    have h1 : (∏ j, sign ((Equiv.piCongrRight (fun _ : Fin r =>
        Equiv.mulRight (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩))) σ j)) =
        -(∏ j, sign (σ j)) := by
      have : ∀ j, sign ((Equiv.piCongrRight (fun _ : Fin r =>
          Equiv.mulRight (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩))) σ j) =
          sign (σ j) * (-1) := by
        intro j
        simp [OMA.sol_sign_mul, hs]
      simp only [this]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hr.neg_one_pow]
      ring
    have h3 : (∏ i, T (fun j => ((Equiv.piCongrRight (fun _ : Fin r =>
        Equiv.mulRight (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩))) σ j) i)) =
        ∏ i, T (fun j => σ j i) := by
      rw [← Equiv.prod_comp (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)
        (fun i => T (fun j => σ j i))]
      refine Finset.prod_congr rfl ?_
      intro i _
      simp
    rw [h1, h3]
    ring
  have h0 : (∑ σ : Fin r → Equiv.Perm (Fin n), (∏ j, sign (σ j)) * ∏ i, T (fun j => σ j i)) = 0 := by
    linarith
  rw [h0, zero_div]

theorem OMA.solution : type_of% @OMA.S_mo_351785.main :=
  ⟨OMA.sol_part1, OMA.sol_part2⟩
