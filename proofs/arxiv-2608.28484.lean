import OMAStatements.S_arxiv_2608_28484

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  classical
  unfold Matrix.permanent
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro σ _
  exact (Fintype.prod_sum (fun j e => w (σ j) j e)).symm
