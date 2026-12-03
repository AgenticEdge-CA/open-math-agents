import OMAStatements.S_mo_499500

open OMA.S_mo_499500 Polynomial

noncomputable section

private def numerals : ℕ → Formula
  | 0 => .falsum
  | n + 1 => .implies (.implies (.vanishes (X - C (n : ℤ))) .falsum) (numerals n)

private theorem holds_numerals {R : Type} [Ring R] (x : R) (n : ℕ) :
    (numerals n).Holds x ↔ ∃ k < n, x = (k : R) := by
  classical
  induction n with
  | zero => simp [numerals, Formula.Holds]
  | succ n ih =>
    simp only [numerals, Formula.Holds, eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero, ih]
    change ((¬ x = ((n : ℤ) : R)) → _) ↔ _
    rw [Int.cast_natCast]
    constructor
    · intro h
      by_cases hx : x = (n : R)
      · exact ⟨n, by omega, hx⟩
      · obtain ⟨k, hk, he⟩ := h hx
        exact ⟨k, by omega, he⟩
    · rintro ⟨k, hk, rfl⟩ hn
      have hne : k ≠ n := fun e => hn (congrArg (fun t : ℕ => (t : R)) e)
      exact ⟨k, by omega, rfl⟩

private def enumerated (n : ℕ) : Sentence := ⟨.forallX (numerals n), trivial⟩

private theorem enumerated_forces (n : ℕ) : ForcesCommutativity (enumerated n) := by
  intro R _ h x y
  obtain ⟨a, _, rfl⟩ := (holds_numerals x n).mp (h x)
  exact (Nat.cast_commute a y).eq

private def atoms : Formula → List (Polynomial ℤ)
  | .falsum => []
  | .vanishes f => [f]
  | .implies u v => atoms u ++ atoms v
  | .forallX u => atoms u

private theorem transfer {R S : Type} [Ring R] [Ring S] (rel : R → S → Prop)
    (forth : ∀ x, ∃ y, rel x y) (back : ∀ y, ∃ x, rel x y) (u : Formula)
    (agree : ∀ f ∈ atoms u, ∀ x y, rel x y →
      ((Formula.vanishes f).Holds x ↔ (Formula.vanishes f).Holds y)) :
    ∀ x y, rel x y → (u.Holds x ↔ u.Holds y) := by
  induction u with
  | falsum => intros; rfl
  | vanishes f => exact agree f (by simp [atoms])
  | implies a b ia ib =>
    intro x y h
    exact imp_congr (ia (fun f hf => agree f (by simp [atoms, hf])) x y h)
      (ib (fun f hf => agree f (by simp [atoms, hf])) x y h)
  | forallX u ih =>
    intro _ _ _
    constructor
    · intro h y
      obtain ⟨x, hr⟩ := back y
      exact (ih agree x y hr).mp (h x)
    · intro h x
      obtain ⟨y, hr⟩ := forth x
      exact (ih agree x y hr).mpr (h y)

private def bad (K : Type) [Field K] [DecidableEq K] : List (Polynomial ℤ) → Finset K
  | [] => ∅
  | f :: fs => (f.map (Int.castRingHom K)).roots.toFinset ∪ bad K fs

private theorem bad_bound (K : Type) [Field K] [DecidableEq K] (fs : List (Polynomial ℤ)) :
    (bad K fs).card ≤ (fs.map natDegree).sum := by
  induction fs with
  | nil => simp [bad]
  | cons f fs ih =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Multiset.toFinset_card_le _).trans (card_roots_map_le_natDegree f)) ih)

private theorem good_eval {K : Type} [Field K] [DecidableEq K] {fs : List (Polynomial ℤ)} {z : K}
    (hz : z ∉ bad K fs) {f : Polynomial ℤ} (hf : f ∈ fs) :
    f.eval₂ (Int.castRingHom K) z = 0 ↔ f.map (Int.castRingHom K) = 0 := by
  rw [eval₂_eq_eval_map]
  constructor
  · intro h
    by_contra hn
    have hr := (mem_roots hn).mpr h
    induction fs with
    | nil => simp at hf
    | cons g gs ih =>
      simp only [bad, Finset.mem_union, not_or] at hz
      rcases List.mem_cons.mp hf with rfl | hm
      · exact hz.1 (Multiset.mem_toFinset.mpr hr)
      · exact ih hz.2 hm
  · intro h
    simp [h]

private abbrev Words (K : Type) [Field K] := MonoidAlgebra K (FreeMonoid Bool)

private def restricted (K : Type) [Field K] : Subring (Polynomial (Words K)) :=
  (algebraMap K (Words K)).range.comap constantCoeff

private def scalar (K : Type) [Field K] : K →+* restricted K :=
  (C.comp (algebraMap K (Words K))).codRestrict _ fun k =>
    ⟨k, by simp [constantCoeff]⟩

private theorem eval_hom {A B : Type} [Ring A] [Ring B] (i : A →+* B)
    (f : Polynomial ℤ) (a : A) :
    i (f.eval₂ (Int.castRingHom A) a) = f.eval₂ (Int.castRingHom B) (i a) := by
  rw [hom_eval₂, (i.comp (Int.castRingHom A)).eq_intCast']

private theorem nonscalar_eval {K : Type} [Field K] (y : restricted K)
    (hy : ∀ k, scalar K k ≠ y) (f : Polynomial ℤ) :
    f.eval₂ (Int.castRingHom (restricted K)) y = 0 ↔ f.map (Int.castRingHom K) = 0 := by
  let i := algebraMap K (Words K)
  have hinj := (restricted K).subtype_injective
  have he := eval_hom (restricted K).subtype f y
  have hcomp : ((f.map (Int.castRingHom K)).map i).comp y.val =
      f.eval₂ (Int.castRingHom (Polynomial (Words K))) y.val := by
    change ((f.map _).map i).eval₂ C y.val = _
    rw [eval₂_map, eval₂_map, ((C.comp i).comp (Int.castRingHom K)).eq_intCast']
  have hn : y.val ≠ C (y.val.coeff 0) := by
    intro hc
    obtain ⟨k, hk⟩ := y.property
    exact hy k (Subtype.ext (by change C (i k) = y.val; exact (congrArg C hk).trans hc.symm))
  rw [← map_eq_zero_iff _ hinj, he]
  change f.eval₂ _ y.val = 0 ↔ _
  rw [← hcomp, comp_eq_zero_iff]
  simp [hn, Polynomial.map_eq_zero_iff i.injective]

private def letter (K : Type) [Field K] (b : Bool) : restricted K :=
  ⟨C (MonoidAlgebra.of K _ (FreeMonoid.of b)) * X, by
    change constantCoeff _ ∈ (algebraMap K (Words K)).range
    simp⟩

private theorem letters_differ (K : Type) [Field K] :
    letter K false * letter K true ≠ letter K true * letter K false := by
  intro h
  let a := MonoidAlgebra.of K (FreeMonoid Bool)
  have step (u v : Words K) :
      C u * X * (C v * X) = C (u * v) * X ^ 2 := by
    rw [map_mul, pow_two, ← mul_assoc, mul_assoc (C u) X, X_mul,
      ← mul_assoc, mul_assoc]
  have e := congrArg (fun t : restricted K => t.val.coeff 2) h
  change (C (a _) * X * (C (a _) * X)).coeff 2 =
    (C (a _) * X * (C (a _) * X)).coeff 2 at e
  simp only [step, coeff_C_mul_X_pow, ← map_mul] at e
  have w := MonoidAlgebra.of_injective e
  exact Bool.false_ne_true (List.cons.inj (show [false, true] = [true, false] from w)).1

private theorem field_transfer (K : Type) [Field K] [DecidableEq K] (u : Formula)
    (z : K) (hz : z ∉ bad K (atoms u)) :
    u.Holds (0 : K) → u.Holds (0 : restricted K) := by
  classical
  let rel (x : K) (y : restricted K) :=
    ∀ f ∈ atoms u, ((Formula.vanishes f).Holds x ↔ (Formula.vanishes f).Holds y)
  have sc (x : K) : rel x (scalar K x) := by
    intro f _
    change _ = 0 ↔ f.eval₂ _ _ = 0
    rw [← eval_hom (scalar K)]
    exact (map_eq_zero_iff _ (scalar K).injective).symm
  have back (y : restricted K) : ∃ x, rel x y := by
    by_cases h : ∃ k, scalar K k = y
    · obtain ⟨k, rfl⟩ := h
      exact ⟨k, sc k⟩
    · refine ⟨z, fun f hf => ?_⟩
      exact (good_eval hz hf).trans ((nonscalar_eval y (by simpa using h) f).symm)
  have h0 : rel 0 0 := by simpa only [map_zero] using sc 0
  exact (transfer rel (fun x => ⟨_, sc x⟩) back u (fun f hf _ _ h => h f hf) 0 0 h0).mp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499500.main) := by
  classical
  rintro ⟨u, forces, greatest⟩
  let fs := atoms u.val
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes ((fs.map natDegree).sum + 1)
  let _ : Fact p.Prime := ⟨hp⟩
  have counted : (enumerated p).val.Holds (0 : ZMod p) := by
    intro x
    exact (holds_numerals x p).mpr ⟨x.val, x.val_lt, (ZMod.natCast_zmod_val x).symm⟩
  have hu := greatest (enumerated p) (enumerated_forces p) (ZMod p) counted
  have hb := bad_bound (ZMod p) fs
  have hlt : (bad (ZMod p) fs).card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    omega
  obtain ⟨z, hz⟩ : ∃ z, z ∉ bad (ZMod p) fs := by
    by_contra! ha
    exact ((Finset.card_lt_iff_ne_univ _).mp hlt) (Finset.eq_univ_of_forall ha)
  have comm := forces _ (field_transfer (ZMod p) u.val z hz hu)
  exact letters_differ (ZMod p) (comm _ _)
