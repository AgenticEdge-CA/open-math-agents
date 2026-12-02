import OMAStatements.S_arxiv_2202_13259

open scoped Matrix Kronecker

private theorem crossGram_kronecker {V W : Type} [Fintype V] [Fintype W]
    (A C : Matrix V V ℂ) (B D : Matrix W W ℂ) :
    (A ⊗ₖ B)ᴴ * (C ⊗ₖ D) = (Aᴴ * C) ⊗ₖ (Bᴴ * D) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13259.main := by
  intro V W _ _ _ _ _ _ k hV hW
  obtain ⟨A, hAUnitary, hAUnbiased⟩ := hV
  obtain ⟨B, hBUnitary, hBUnbiased⟩ := hW
  refine ⟨fun i => A i ⊗ₖ B i, ?_, ?_⟩
  · intro i
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i) = 1
    rw [crossGram_kronecker]
    have hA : (A i)ᴴ * A i = 1 := Matrix.mem_unitaryGroup_iff'.mp (hAUnitary i)
    have hB : (B i)ᴴ * B i = 1 := Matrix.mem_unitaryGroup_iff'.mp (hBUnitary i)
    rw [hA, hB, Matrix.one_kronecker_one]
  · intro i j hij a b
    change ‖((A i ⊗ₖ B i)ᴴ * (A j ⊗ₖ B j)) a b‖ = _
    rw [crossGram_kronecker]
    change ‖((A i)ᴴ * A j) a.1 b.1 * ((B i)ᴴ * B j) a.2 b.2‖ = _
    rw [norm_mul, hAUnbiased i j hij, hBUnbiased i j hij, Fintype.card_prod,
      Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), div_mul_div_comm, one_mul]
