import OMAStatements.S_arxiv_2201_06543

-- Problem: The Power Word Problem in Graph Products
-- Upstream: formal-conjectures statements/arxiv-2201.06543.lean:0 (declaration OMA.S_arxiv_2201_06543.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2201_06543

private lemma project_cons_of_mem {A : Type} {S : Set A} {a : A} (h : a ∈ S) (w : List A) :
    project S (a :: w) = a :: project S w := by
  unfold project
  simp [h]

private lemma project_cons_of_not_mem {A : Type} {S : Set A} {a : A} (h : a ∉ S) (w : List A) :
    project S (a :: w) = project S w := by
  unfold project
  simp [h]

private lemma project_append {A : Type} (S : Set A) (u v : List A) :
    project S (u ++ v) = project S u ++ project S v := by
  unfold project
  exact List.filter_append u v

private lemma mem_project {A : Type} {S : Set A} {a : A} {w : List A} :
    a ∈ project S w ↔ a ∈ w ∧ a ∈ S := by
  unfold project
  simp

private lemma eqvGen_swap_cons {A : Type} {I : SimpleGraph A} (a : A) {u v : List A}
    (h : Relation.EqvGen (Swap I) u v) :
    Relation.EqvGen (Swap I) (a :: u) (a :: v) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | step pre b c post hbc =>
      exact Relation.EqvGen.rel _ _ (Swap.step (a :: pre) b c post hbc)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma eqvGen_swap_to_front {A : Type} {I : SimpleGraph A} (a : A) (v₁ v₂ : List A)
    (h : ∀ x ∈ v₁, I.Adj x a) :
    Relation.EqvGen (Swap I) (a :: (v₁ ++ v₂)) (v₁ ++ a :: v₂) := by
  induction v₁ with
  | nil => exact Relation.EqvGen.refl _
  | cons x xs ih =>
    have hx : I.Adj a x := (I.adj_comm a x).mpr (h x (by simp))
    have h1 : Relation.EqvGen (Swap I) (a :: x :: (xs ++ v₂)) (x :: a :: (xs ++ v₂)) :=
      Relation.EqvGen.rel _ _ (Swap.step [] a x (xs ++ v₂) hx)
    have h2 : Relation.EqvGen (Swap I) (x :: a :: (xs ++ v₂)) (x :: (xs ++ a :: v₂)) :=
      eqvGen_swap_cons x (ih (fun y hy => h y (by simp [hy])))
    exact Relation.EqvGen.trans _ _ _ h1 h2

private lemma split_first_mem {A : Type} {a : A} {v : List A} (hv : a ∈ v) :
    ∃ v₁ v₂, v = v₁ ++ a :: v₂ ∧ a ∉ v₁ := by
  induction v with
  | nil => simp at hv
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      exact ⟨[], xs, rfl, by simp⟩
    · have hxs : a ∈ xs := by
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact False.elim (hxa rfl)
        · exact hmem
      rcases ih hxs with ⟨v₁, v₂, rfl, hnot⟩
      refine ⟨x :: v₁, v₂, rfl, ?_⟩
      simp [Ne.symm hxa, hnot]

private lemma project_eq_of_eqvGen_swap {A : Type} {I : SimpleGraph A} {k : ℕ} {S : Fin k → Set A}
    (hS : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i)
    {u v : List A} (h : Relation.EqvGen (Swap I) u v) (i : Fin k) :
    project (S i) u = project (S i) v := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | step pre a b post hab =>
      have hnot : ¬ (a ∈ S i ∧ b ∈ S i) := fun hboth =>
        ((hS a b).mpr ⟨i, hboth⟩) hab
      rw [project_append, project_append]
      by_cases ha : a ∈ S i
      · by_cases hb : b ∈ S i
        · exact False.elim (hnot ⟨ha, hb⟩)
        · rw [project_cons_of_mem ha, project_cons_of_not_mem hb,
              project_cons_of_not_mem hb, project_cons_of_mem ha]
      · by_cases hb : b ∈ S i
        · rw [project_cons_of_not_mem ha, project_cons_of_mem hb,
              project_cons_of_mem hb, project_cons_of_not_mem ha]
        · rw [project_cons_of_not_mem ha, project_cons_of_not_mem hb,
              project_cons_of_not_mem hb, project_cons_of_not_mem ha]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  intro A I k S hS u v
  constructor
  · intro h i
    exact project_eq_of_eqvGen_swap hS h i
  · intro h
    induction u generalizing v with
    | nil =>
      cases v with
      | nil => exact Relation.EqvGen.refl []
      | cons b bs =>
        rcases (hS b b).mp I.irrefl with ⟨i, hb, _⟩
        have hi := h i
        rw [project_cons_of_mem hb] at hi
        simp [project] at hi
    | cons a u' ih =>
      rcases (hS a a).mp I.irrefl with ⟨i₀, ha₀, _⟩
      have ha_mem : a ∈ v := by
        have hi₀ := h i₀
        rw [project_cons_of_mem ha₀] at hi₀
        have : a ∈ project (S i₀) v := by
          rw [← hi₀]
          exact List.mem_cons_self
        exact (mem_project.mp this).1
      rcases split_first_mem ha_mem with ⟨v₁, v₂, rfl, ha_not_v₁⟩
      have hadj : ∀ x ∈ v₁, I.Adj x a := by
        intro x hx
        by_contra hnot
        rcases (hS x a).mp hnot with ⟨i, hxi, hai⟩
        have hi := h i
        rw [project_cons_of_mem hai, project_append, project_cons_of_mem hai] at hi
        have hx_proj : x ∈ project (S i) v₁ := mem_project.mpr ⟨hx, hxi⟩
        cases hproj : project (S i) v₁ with
        | nil =>
          rw [hproj] at hx_proj
          simp at hx_proj
        | cons y ys =>
          rw [hproj] at hi
          simp only [List.cons_append, List.cons.injEq] at hi
          have hy_v₁ : y ∈ v₁ := by
            have hy_proj : y ∈ project (S i) v₁ := by
              rw [hproj]
              exact List.mem_cons_self
            exact (mem_project.mp hy_proj).1
          exact ha_not_v₁ (hi.1 ▸ hy_v₁)
      have hswap : Relation.EqvGen (Swap I) (a :: (v₁ ++ v₂)) (v₁ ++ a :: v₂) :=
        eqvGen_swap_to_front a v₁ v₂ hadj
      have hproj' : ∀ i, project (S i) u' = project (S i) (v₁ ++ v₂) := by
        intro i
        have hi : project (S i) (a :: u') = project (S i) (a :: (v₁ ++ v₂)) :=
          (h i).trans (project_eq_of_eqvGen_swap hS hswap i).symm
        by_cases hai : a ∈ S i
        · rw [project_cons_of_mem hai, project_cons_of_mem hai] at hi
          exact (List.cons.inj hi).2
        · rw [project_cons_of_not_mem hai, project_cons_of_not_mem hai] at hi
          exact hi
      have huv' : Relation.EqvGen (Swap I) u' (v₁ ++ v₂) := ih (v₁ ++ v₂) hproj'
      exact Relation.EqvGen.trans _ _ _ (eqvGen_swap_cons a huv') hswap
