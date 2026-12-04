import OMAStatements.S_arxiv_2009_04585

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  classical
  intro ι N _ _ v q hq w
  let embed (b : ι → Fin ((q w).toNat + 1)) : ι → ℕ := fun i => (b i).val
  refine (Set.finite_univ.image embed).subset ?_
  intro a ha
  change (∑ i, a i • v i) = w at ha
  have hsum : (∑ i, (a i : ℤ) * q (v i)) = q w := by
    simpa only [map_sum, map_nsmul, nsmul_eq_mul] using congrArg q ha
  have hbound (i : ι) : a i < (q w).toNat + 1 := by
    have hweight (j : ι) : 1 ≤ q (v j) := by
      have := hq j
      omega
    have hnonneg (j : ι) : 0 ≤ (a j : ℤ) * q (v j) :=
      mul_nonneg (Int.natCast_nonneg _) (le_trans (by decide) (hweight j))
    have hle : (a i : ℤ) ≤ q w := calc
      (a i : ℤ) = (a i : ℤ) * 1 := (mul_one _).symm
      _ ≤ (a i : ℤ) * q (v i) :=
        mul_le_mul_of_nonneg_left (hweight i) (Int.natCast_nonneg _)
      _ ≤ ∑ j, (a j : ℤ) * q (v j) :=
        Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
      _ = q w := hsum
    omega
  exact ⟨fun i => ⟨a i, hbound i⟩, Set.mem_univ _, rfl⟩
