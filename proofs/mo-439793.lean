import OMAStatements.S_mo_439793

-- Problem: Generating a random matrix with large spark (i.e., each $k$-tuple of columns is linearly independent)
-- Upstream: formal-conjectures statements/mo-439793.lean:0 (declaration OMA.S_mo_439793.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target, fully and honestly.

-- Pigeonhole over F2^2: a 2x4 matrix over ZMod 2 has 4 columns, but only 3
-- nonzero vectors exist in (ZMod 2)^2, and a linearly independent pair of
-- columns must be nonzero and distinct.
theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  intro ⟨A, hA⟩
  -- (1) No column can be zero: if A.col i = 0, then the pair (i, j) is dependent.
  have hnz : ∀ i, A.col i ≠ 0 := by
    intro i h0
    have ⟨j, hij⟩ : ∃ j : Fin 4, i ≠ j := by
      by_cases h : i = 0
      · exact ⟨1, fun h1 => (by decide : (0 : Fin 4) ≠ 1) (h.symm.trans h1)⟩
      · exact ⟨0, fun h1 => h h1⟩
    have hLI := hA i j hij
    have h1 : (1 : ZMod 2) • A.col i + (0 : ZMod 2) • A.col j = 0 := by simp [h0]
    exact (by norm_num : (1 : ZMod 2) ≠ 0) (hLI.eq_zero_of_pair (s := 1) (t := 0) h1).1
  -- (2) Distinct columns must be different vectors: if A.col i = A.col j then
  -- 1 • c + 1 • c = 0 (characteristic 2) is a nontrivial relation.
  have hdist : ∀ i j, i ≠ j → A.col i ≠ A.col j := by
    intro i j hij heq
    have hLI := hA i j hij
    have h1 : (1 : ZMod 2) • A.col i + (1 : ZMod 2) • A.col j = 0 := by
      rw [heq, one_smul]
      funext k
      simp
      rw [← two_mul]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    exact (by norm_num : (1 : ZMod 2) ≠ 0) (hLI.eq_zero_of_pair (s := 1) (t := 1) h1).1
  -- (3) Pigeonhole: A.col is injective and its range misses 0, but
  -- Fin 4 and (Fin 2 → ZMod 2) both have 4 elements.
  have hinj : Function.Injective A.col := by
    intro i j heq
    by_contra hnij
    exact hdist i j hnij heq
  have hnot : (0 : Fin 2 → ZMod 2) ∉ Set.range A.col := by
    rintro ⟨i, hi⟩
    exact hnz i hi
  have hlt : Fintype.card (Fin 4) < Fintype.card (Fin 2 → ZMod 2) :=
    Fintype.card_lt_of_injective_of_notMem A.col hinj hnot
  have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
  rw [hcard, Fintype.card_fin] at hlt
  exact Nat.lt_irrefl 4 hlt
