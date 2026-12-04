import OMAStatements.S_mo_419675

open OMA.S_mo_419675

private def height (missing color : Fin 3) : ℤ :=
  if color = missing + 2 then 1 else 0

private theorem increment :
    ∀ m a b : Fin 3, a ≠ m → b ≠ m → inc a b = height m b - height m a := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer _ _ hrot _ hcolor houter hinner
  classical
  by_contra hn
  push Not at hn
  choose missing hmissing using hn
  have avoids (d : D) : c d ≠ missing (vertex d) := hmissing _ d rfl
  let p (d : D) := height (missing (vertex d)) (c d)
  let w (d : D) := inc (c d) (c (rot (flip d)))
  have diff (d : D) : w d = p (rot (flip d)) - p (flip d) := by
    dsimp [w, p]
    rw [hrot, ← hcolor d]
    apply increment
    · exact avoids _
    · simpa only [hrot] using avoids (rot (flip d))
  have total : (∑ d, w d) = 0 := by
    simp only [diff, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (((Equiv.sum_comp (flip.trans rot) p)).trans (Equiv.sum_comp flip p).symm)
  apply houter
  calc
    _ = ∑ f : F, ∑ d : D, if face d = f then w d else 0 := by
      symm
      apply Finset.sum_eq_single outer
      · intro f _ hf
        exact hinner f hf
      · simp
    _ = ∑ d : D, w d := by rw [Finset.sum_comm]; simp
    _ = 0 := total
