import OMAStatements.S_arxiv_2607_14837

open MvPolynomial OMA.S_arxiv_2607_14837

private theorem graphPolynomial_homogeneous {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphPolynomial G).IsHomogeneous (orderedEdges G).card := by
  unfold graphPolynomial
  simpa using
    (IsHomogeneous.prod (orderedEdges G)
      (fun e => (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ)) (fun _ => 1)
      (fun e _ => (isHomogeneous_X ℚ e.1).sub (isHomogeneous_X ℚ e.2)))

private theorem eval_graphPolynomial_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → ℚ) (hx : eval x (graphPolynomial G) ≠ 0)
    {i j : Fin n} (hij : G.Adj i j) : x i ≠ x j := by
  classical
  simp only [graphPolynomial, map_prod, map_sub, eval_X] at hx
  have distinct {a b : Fin n} (hab : a < b) (h : G.Adj a b) : x a ≠ x b := by
    have he : (a, b) ∈ orderedEdges G := by
      simp [orderedEdges, hab, h]
    intro eq
    exact hx (Finset.prod_eq_zero he (sub_eq_zero.mpr eq))
  rcases lt_or_gt_of_ne hij.ne with h | h
  · exact distinct h hij
  · exact (distinct h hij.symm).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main := by
  classical
  intro n G t ht C L hL
  have hhom := graphPolynomial_homogeneous G
  have hdeg : t.degree = (orderedEdges G).card := by
    by_contra h
    exact ht (hhom.coeff_eq_zero h)
  have hpoly : graphPolynomial G ≠ 0 := by
    intro h
    exact ht (by simp [h])
  -- Encode only the colors that occur in the lists.
  let colors : Finset C := Finset.univ.biUnion L
  have memColors (i : Fin n) {c : C} (hc : c ∈ L i) : c ∈ colors :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc⟩
  let e := Fintype.equivFin ↥colors
  let encode (i : Fin n) : ↥(L i) ↪ ℚ :=
    ⟨fun c => ((e ⟨c.val, memColors i c.property⟩).val : ℚ), by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun c : ↥colors => c.val)
        (e.injective (Fin.ext (Nat.cast_injective hab)))⟩
  let S (i : Fin n) : Finset ℚ := (L i).attach.map (encode i)
  have hS (i : Fin n) : t i < (S i).card := by
    simpa [S] using (hL i)
  obtain ⟨x, hx, hne⟩ :=
    combinatorial_nullstellensatz_exists_eval_nonzero (graphPolynomial G) t ht
      ((hhom.totalDegree hpoly).trans hdeg.symm) S hS
  have lifts (i : Fin n) : ∃ c : ↥(L i), encode i c = x i := by
    obtain ⟨c, _, hc⟩ := Finset.mem_map.mp (hx i)
    exact ⟨c, hc⟩
  choose c hc using lifts
  refine ⟨SimpleGraph.Coloring.mk (fun i => (c i).val) ?_, fun i => (c i).property⟩
  intro i j hij eq
  apply eval_graphPolynomial_adj G x hne hij
  rw [← hc i, ← hc j]
  change (↑(e ⟨(c i).val, _⟩).val : ℚ) = ↑(e ⟨(c j).val, _⟩).val
  exact congrArg (fun a : ↥colors => ((e a).val : ℚ)) (Subtype.ext eq)
