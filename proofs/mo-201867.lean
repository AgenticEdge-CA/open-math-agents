import OMAStatements.S_mo_201867

open OMA.S_mo_201867
open scoped BigOperators Matrix

private lemma term_le_total {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)

private lemma orth_bound {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hv : Orthogonal V) (i j : Fin k) : |V i j| ≤ 1 := by
  have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M j j) hv
  change (Vᵀ * V) j j = (1 : Matrix (Fin k) (Fin k) ℝ) j j at h
  simp [Matrix.mul_apply, ← sq] at h
  have ht := term_le_total (fun a => V a j ^ 2) (fun a => sq_nonneg _) i
  rw [h] at ht
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma box_compact {n k : ℕ} (r : ℝ) :
    IsCompact {M : Matrix (Fin n) (Fin k) ℝ | ∀ i j, |M i j| ≤ r} := by
  have hc := isCompact_univ_pi (fun _ : Fin n => isCompact_univ_pi
    (fun _ : Fin k => isCompact_Icc (a := -r) (b := r)))
  change IsCompact {M : Fin n → Fin k → ℝ | ∀ i j, |M i j| ≤ r}
  have he : {M : Fin n → Fin k → ℝ | ∀ i j, |M i j| ≤ r} =
      Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (-r) r)) := by
    ext M
    change (∀ i j, |M i j| ≤ r) ↔ ∀ i ∈ (Set.univ : Set (Fin n)), ∀ j ∈ (Set.univ : Set (Fin k)), M i j ∈ Set.Icc (-r) r
    simp only [Set.mem_univ, forall_const, Set.mem_Icc, abs_le]
  rw [he]
  exact hc

theorem OMA.solution : type_of% @OMA.S_mo_201867.main := by
  classical
  intro n k _ D
  let E := ∑ a, ∑ b, D a b ^ 2
  let A := ∑ a, ∑ b, |D a b|
  let B := E + A + 1
  have hB : 0 ≤ B := by dsimp [B,E,A]; positivity
  let P := Matrix (Fin n) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ
  let C : Set P := {p | Toeplitz p.1 ∧ Orthogonal p.2}
  let S : Set P := ({M | ∀ i j, |M i j| ≤ B} ×ˢ {V | ∀ i j, |V i j| ≤ 1}) ∩ C
  have hc : IsClosed C := by
    apply IsClosed.inter
    · change IsClosed {p : P | ∀ i j i' j', _ → p.1 i j = p.1 i' j'}
      simp only [Set.ofPred_forall]
      repeat' (apply isClosed_iInter; intro)
      dsimp [P]
      apply isClosed_eq <;> fun_prop
    · change IsClosed {p : P | p.2ᵀ * p.2 = 1}
      dsimp [P]
      apply isClosed_eq <;> fun_prop
  have hs : IsCompact S := ((box_compact B).prod (box_compact 1)).inter_right hc
  have ho : Orthogonal (1 : Matrix (Fin k) (Fin k) ℝ) := by simp [Orthogonal]
  have hz : ((0,1) : P) ∈ S :=
    ⟨⟨by simpa using fun (_ : Fin n) (_ : Fin k) => hB, orth_bound ho⟩,
      (fun _ _ _ _ _ => rfl), ho⟩
  have hcont : Continuous (fun p : P => loss D p.1 p.2) := by
    dsimp [P, loss]
    fun_prop
  obtain ⟨p, hp, hm⟩ := hs.exists_isMinOn ⟨_, hz⟩ hcont.continuousOn
  refine ⟨p.1, p.2, hp.2.1, hp.2.2, hp.1.1, hp.1.2, ?_⟩
  intro U V hu hv
  have hbase : loss D 0 1 = E := by simp [loss,E]
  by_cases h : loss D U V ≤ E
  · apply hm (a := (U,V))
    refine ⟨⟨?_, orth_bound hv⟩, hu, hv⟩
    intro i j
    have hrow (a : Fin n) := term_le_total (fun b => (U a b - (D * V) a b)^2)
      (fun _ => sq_nonneg _) j
    have hsq := (hrow i).trans (term_le_total
      (fun a => ∑ b, (U a b - (D * V) a b)^2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) i)
    have herr : |U i j - (D * V) i j| ≤ E + 1 := by
      have hh := hsq.trans h
      rw [← sq_abs] at hh
      nlinarith [sq_nonneg (|U i j - (D * V) i j| - 1)]
    have hd : |(D * V) i j| ≤ A := by
      rw [Matrix.mul_apply]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply le_trans (Finset.sum_le_sum (g := fun b => |D i b|) ?_)
      · exact term_le_total (fun a => ∑ b, |D a b|) (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) i
      · intro b _
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (orth_bound hv b j) (abs_nonneg (D i b))
    have ht := abs_add_le (U i j - (D * V) i j) ((D * V) i j)
    rw [sub_add_cancel] at ht
    change |U i j| ≤ E + A + 1
    linarith
  · exact (hm hz).trans (hbase.le.trans (le_of_not_ge h))
