import OMAStatements.S_arxiv_2303_13398

open OMA.S_arxiv_2303_13398

private theorem magneticTranslate_comp_apply (r : ℕ) (a b c d : ℤ)
    (φ : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r c d (magneticTranslate r a b φ) p q =
      phase r ^ (a * d - b * c) * magneticTranslate r (a + c) (b + d) φ p q := by
  have hp :
      p + (c : ℝ) / (2 * (r : ℝ) + 1) + (a : ℝ) / (2 * (r : ℝ) + 1) =
        p + ((a + c : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by
    push_cast
    ring
  have hq :
      q + (d : ℝ) / (2 * (r : ℝ) + 1) + (b : ℝ) / (2 * (r : ℝ) + 1) =
        q + ((b + d : ℤ) : ℝ) / (2 * (r : ℝ) + 1) := by
    push_cast
    ring
  unfold magneticTranslate phase
  rw [hp, hq]
  simp only [← mul_assoc, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem magneticTranslate_neg_sum (r : ℕ) (a b : ℤ)
    (f g : ℝ → ℝ → ℂ) (p q : ℝ) :
    magneticTranslate r a b (fun x y => -(f x y + g x y)) p q =
      -(magneticTranslate r a b f p q + magneticTranslate r a b g p q) := by
  simp only [magneticTranslate, mul_neg, mul_add]

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_13398.main := by
  intro r a b c d φ p q
  have inner : curve r a b φ = (fun x y =>
      -(magneticTranslate r a b φ x y + magneticTranslate r (-a) (-b) φ x y)) := rfl
  rw [inner]
  simp only [curve, magneticTranslate_neg_sum, magneticTranslate_comp_apply]
  simp only [sub_eq_add_neg, neg_add, neg_mul, mul_neg, neg_neg, add_comm]
  ring
