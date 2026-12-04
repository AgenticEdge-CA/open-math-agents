import OMAStatements.S_arxiv_1912_10385

open OMA.S_arxiv_1912_10385

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_10385.main := by
  intro ι inst parent arrows paths rank hpaths hrank hstage
  classical
  simp only [Boxes, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_comm]
  apply congrArg (rank i * ·)
  have hp := hpaths i
  have hs := hstage i
  cases h : parent i with
  | none =>
    simp [previous, width, h] at hp hs ⊢
    omega
  | some j =>
    have hj := hrank j
    simp [previous, width, h] at hp hs ⊢
    omega
