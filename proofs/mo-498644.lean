import OMAStatements.S_mo_498644
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

-- Problem: Does there exist a Q-factorial, normal, projective variety, with finite class group over a char p>0, with a non-integral Cox ring?
-- Upstream: formal-conjectures statements/mo-498644.lean:0 (declaration OMA.S_mo_498644.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

private lemma exists_T_mul_eq_toLaurent {K : Type} [Field K] (u : LaurentPolynomial K) :
    ∃ (k : ℕ) (p : Polynomial K), LaurentPolynomial.T (k : ℤ) * u = Polynomial.toLaurent p := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add f g ihf ihg =>
    rcases ihf with ⟨k₁, p, hp⟩
    rcases ihg with ⟨k₂, q, hq⟩
    refine ⟨k₁ + k₂, Polynomial.X ^ k₂ * p + Polynomial.X ^ k₁ * q, ?_⟩
    have hcast : ((k₁ + k₂ : ℕ) : ℤ) = (k₁ : ℤ) + (k₂ : ℤ) := by push_cast; ring
    simp only [map_add, map_mul, Polynomial.toLaurent_X_pow]
    rw [← hp, ← hq, mul_add, hcast, LaurentPolynomial.T_add]
    ring
  | single m r =>
    refine ⟨m.natAbs, Polynomial.C r * Polynomial.X ^ ((m.natAbs : ℤ) + m).toNat, ?_⟩
    have hm : 0 ≤ (m.natAbs : ℤ) + m := by omega
    have hpow : (((m.natAbs : ℤ) + m).toNat : ℤ) = (m.natAbs : ℤ) + m :=
      Int.toNat_of_nonneg hm
    simp only [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow, hpow]
    change LaurentPolynomial.T (m.natAbs : ℤ) * (AddMonoidAlgebra.single m r : LaurentPolynomial K) = _
    rw [LaurentPolynomial.single_eq_C_mul_T, mul_left_comm, ← LaurentPolynomial.T_add]

private lemma irreducible_toLaurent_of_irreducible {K : Type} [Field K]
    {f : Polynomial K} (hf : Irreducible f) (hf0 : f.eval 0 ≠ 0) :
    Irreducible (Polynomial.toLaurent f) := by
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hu1 : Polynomial.toLaurent f * (u⁻¹ : (LaurentPolynomial K)ˣ) = 1 := by
      rw [← hu]; simp
    obtain ⟨k, q, hq⟩ := exists_T_mul_eq_toLaurent (↑u⁻¹ : LaurentPolynomial K)
    have hEq : Polynomial.toLaurent (f * q) = Polynomial.toLaurent (Polynomial.X ^ k) := by
      rw [map_mul, ← hq, Polynomial.toLaurent_X_pow]
      calc Polynomial.toLaurent f * (LaurentPolynomial.T (k : ℤ) * (↑u⁻¹ : LaurentPolynomial K))
        _ = (Polynomial.toLaurent f * (↑u⁻¹ : LaurentPolynomial K)) * LaurentPolynomial.T (k : ℤ) := by ring
        _ = LaurentPolynomial.T (k : ℤ) := by rw [hu1, one_mul]
    have hfq : f * q = Polynomial.X ^ k := Polynomial.toLaurent_injective hEq
    have hfdvd : f ∣ Polynomial.X ^ k := ⟨q, hfq.symm⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero] at hfdvd
      exact hf.not_isUnit (isUnit_of_dvd_one hfdvd)
    · have hfX : f ∣ Polynomial.X := hf.prime.dvd_of_dvd_pow hfdvd
      have hXf : Polynomial.X ∣ f := by
        rcases hfX with ⟨g, hg⟩
        have hg_unit : IsUnit g :=
          ((Polynomial.irreducible_X (R := K)).isUnit_or_isUnit hg).resolve_left hf.not_isUnit
        rcases hg_unit with ⟨u, rfl⟩
        exact ⟨↑u⁻¹, by rw [hg, mul_assoc, Units.mul_inv, mul_one]⟩
      rcases hXf with ⟨g, rfl⟩
      simp at hf0
  · intro u v huv
    obtain ⟨k₁, p, hp⟩ := exists_T_mul_eq_toLaurent u
    obtain ⟨k₂, q, hq⟩ := exists_T_mul_eq_toLaurent v
    have hEq : Polynomial.toLaurent (f * Polynomial.X ^ (k₁ + k₂)) = Polynomial.toLaurent (p * q) := by
      rw [map_mul, map_mul, Polynomial.toLaurent_X_pow, ← hp, ← hq, huv]
      push_cast
      rw [LaurentPolynomial.T_add]
      ring
    have hfpq : f * Polynomial.X ^ (k₁ + k₂) = p * q := Polynomial.toLaurent_injective hEq
    have hfdvd : f ∣ p * q := ⟨Polynomial.X ^ (k₁ + k₂), hfpq.symm⟩
    rcases hf.prime.dvd_or_dvd hfdvd with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · right
      have hX : Polynomial.X ^ (k₁ + k₂) = r * q := by
        apply mul_left_cancel₀ hf.ne_zero
        calc f * Polynomial.X ^ (k₁ + k₂) = f * r * q := hfpq
          _ = f * (r * q) := by ring
      have hv_dvd : v ∣ LaurentPolynomial.T ((k₁ + k₂ : ℕ) : ℤ) := by
        refine ⟨Polynomial.toLaurent r * LaurentPolynomial.T (k₂ : ℤ), Eq.symm (calc
          v * (Polynomial.toLaurent r * LaurentPolynomial.T (k₂ : ℤ))
          _ = Polynomial.toLaurent r * (LaurentPolynomial.T (k₂ : ℤ) * v) := by ring
          _ = Polynomial.toLaurent (r * q) := by rw [hq, map_mul]
          _ = Polynomial.toLaurent (Polynomial.X ^ (k₁ + k₂)) := by rw [← hX]
          _ = LaurentPolynomial.T ((k₁ + k₂ : ℕ) : ℤ) := Polynomial.toLaurent_X_pow _)⟩
      exact isUnit_of_dvd_unit hv_dvd (LaurentPolynomial.isUnit_T _)
    · left
      have hX : Polynomial.X ^ (k₁ + k₂) = p * r := by
        apply mul_left_cancel₀ hf.ne_zero
        calc f * Polynomial.X ^ (k₁ + k₂) = p * (f * r) := hfpq
          _ = f * (p * r) := by ring
      have hu_dvd : u ∣ LaurentPolynomial.T ((k₁ + k₂ : ℕ) : ℤ) := by
        refine ⟨Polynomial.toLaurent r * LaurentPolynomial.T (k₁ : ℤ), Eq.symm (calc
          u * (Polynomial.toLaurent r * LaurentPolynomial.T (k₁ : ℤ))
          _ = (LaurentPolynomial.T (k₁ : ℤ) * u) * Polynomial.toLaurent r := by ring
          _ = Polynomial.toLaurent (p * r) := by rw [hp, map_mul]
          _ = Polynomial.toLaurent (Polynomial.X ^ (k₁ + k₂)) := by rw [← hX]
          _ = LaurentPolynomial.T ((k₁ + k₂ : ℕ) : ℤ) := Polynomial.toLaurent_X_pow _)⟩
      exact isUnit_of_dvd_unit hu_dvd (LaurentPolynomial.isUnit_T _)

private lemma irreducible_X_pow_sub_C_of_roots_of_unity {K : Type} [Field K]
    (hζ : ∀ m : ℕ, 0 < m → ∃ ζ : K, IsPrimitiveRoot ζ m)
    {c : K} (hc : ∀ b : K, ∀ d : ℕ, 2 ≤ d → b ^ d ≠ c)
    {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (Polynomial.X ^ n - Polynomial.C c) := by
  have hc0 : c ≠ 0 := by
    intro h
    exact hc 0 2 (by norm_num) (by simp [h])
  let f : Polynomial K := Polynomial.X ^ n - Polynomial.C c
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C c (by omega)
  have hf_deg : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hd0 := (Polynomial.isUnit_iff_degree_eq_zero.mp hu)
    have hnd0 : f.natDegree = 0 :=
      Polynomial.natDegree_eq_of_degree_eq_some (hd0.trans WithBot.coe_zero.symm)
    omega
  · intro P Q hPQ
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hPu, hQu⟩
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp only [zero_mul] at hPQ
      exact hf_monic.ne_zero hPQ
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hPQ
      exact hf_monic.ne_zero hPQ
    have hPd_pos : 0 < P.natDegree := by
      by_contra h0
      have h0' : P.natDegree = 0 := by omega
      have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hC0 : P.coeff 0 ≠ 0 := by
        intro hc0'
        rw [hc0', map_zero] at hC
        exact hP0 hC
      exact hPu (by rw [hC]; exact Polynomial.isUnit_C.mpr hC0.isUnit)
    have hQd_pos : 0 < Q.natDegree := by
      by_contra h0
      have h0' : Q.natDegree = 0 := by omega
      have hC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0'
      have hC0 : Q.coeff 0 ≠ 0 := by
        intro hc0'
        rw [hc0', map_zero] at hC
        exact hQ0 hC
      exact hQu (by rw [hC]; exact Polynomial.isUnit_C.mpr hC0.isUnit)
    have hdeg_sum : P.natDegree + Q.natDegree = n := by
      have hfn : (P * Q).natDegree = n := by rw [← hPQ]; exact hf_deg
      rw [← hfn, Polynomial.natDegree_mul hP0 hQ0]
    let d : ℕ := P.natDegree
    have hd1 : 1 ≤ d := hPd_pos
    have hdn : d < n := by omega
    let P₀ : Polynomial K := Polynomial.C P.leadingCoeff⁻¹ * P
    have hP₀_monic : P₀.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP0)]
    have hP₀_dvd : P₀ ∣ f := by
      refine ⟨Polynomial.C P.leadingCoeff * Q, Eq.symm (calc
        P₀ * (Polynomial.C P.leadingCoeff * Q)
        _ = (Polynomial.C (P.leadingCoeff⁻¹ * P.leadingCoeff)) * (P * Q) := by
            rw [map_mul]; ring
        _ = P * Q := by rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP0), map_one, one_mul]
        _ = f := hPQ.symm)⟩
    have hP₀_deg : P₀.natDegree = d := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0))]
    let L := AlgebraicClosure K
    let ι : K →+* L := algebraMap K L
    have hι_inj : Function.Injective ι := RingHom.injective ι
    obtain ⟨ζ, hζn⟩ := hζ n (by omega)
    have hζL : IsPrimitiveRoot (ι ζ) n := hζn.map_of_injective hι_inj
    have : NeZero n := ⟨by omega⟩
    let fL : Polynomial L := f.map ι
    have hfL_splits : fL.Splits := by
      have := IsAlgClosed.splits_domain (f := RingHom.id L) fL
      simpa using this
    have hfL_monic : fL.Monic := hf_monic.map ι
    have hfL_deg : fL.degree ≠ 0 := by
      intro h0
      have hnd : fL.natDegree = 0 :=
        Polynomial.natDegree_eq_of_degree_eq_some (h0.trans WithBot.coe_zero.symm)
      rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hf_deg] at hnd
      omega
    obtain ⟨α, hα⟩ := hfL_splits.exists_eval_eq_zero hfL_deg
    have hαn : α ^ n = ι c := by
      have h1 : fL = Polynomial.X ^ n - Polynomial.C (ι c) := by
        simp [fL, f, Polynomial.map_sub, Polynomial.map_pow]
      rw [h1] at hα
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hα
      exact hα
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hαn
      exact hc0 (hι_inj (by simpa using hαn.symm))
    let P₀L : Polynomial L := P₀.map ι
    have hP₀L_dvd : P₀L ∣ fL := Polynomial.map_dvd ι hP₀_dvd
    have hP₀L_splits : P₀L.Splits := hfL_splits.of_dvd hfL_monic.ne_zero hP₀L_dvd
    have hP₀L_monic : P₀L.Monic := hP₀_monic.map ι
    have hP₀L_card : P₀L.roots.card = d := by
      rw [← hP₀L_splits.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective hι_inj, hP₀_deg]
    have hP₀L_eq : P₀L = (P₀L.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod :=
      hP₀L_splits.eq_prod_roots_of_monic hP₀L_monic
    have hP₀L_eval0 : P₀L.eval 0 = α ^ d * (P₀L.roots.map (fun r => -(r / α))).prod := by
      conv_lhs => rw [hP₀L_eq]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      have hfun : (fun x : L => Polynomial.eval 0 (Polynomial.X - Polynomial.C x)) =
          fun x : L => α * (-(x / α)) := by
        ext x
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, mul_neg,
          mul_div_cancel₀ _ hα0]
      simp only [Function.comp_def]
      rw [show (P₀L.roots.map (fun x => Polynomial.eval 0 (Polynomial.X - Polynomial.C x))) =
          P₀L.roots.map (fun x => α * (-(x / α))) by rw [hfun]]
      have hsplit : (P₀L.roots.map (fun x => α * (-(x / α)))).prod =
          (P₀L.roots.map (fun _ => α)).prod * (P₀L.roots.map (fun x => -(x / α))).prod := by
        induction P₀L.roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, ih]
          ring
      rw [hsplit, Multiset.map_const', Multiset.prod_replicate, hP₀L_card]
    have hroots_mem : ∀ x ∈ P₀L.roots.map (fun r => -(r / α)), ∃ u : K, u ≠ 0 ∧ ι u = x := by
      intro x hx
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      have hr_fL : r ∈ fL.roots :=
        Multiset.mem_of_le (Polynomial.roots.le_of_dvd hfL_monic.ne_zero hP₀L_dvd) hr
      have hr_eval : fL.eval r = 0 := (Polynomial.mem_roots hfL_monic.ne_zero).mp hr_fL
      have hrn : r ^ n = ι c := by
        have h1 : fL = Polynomial.X ^ n - Polynomial.C (ι c) := by
          simp [fL, f, Polynomial.map_sub, Polynomial.map_pow]
        rw [h1] at hr_eval
        simpa [sub_eq_zero] using hr_eval
      have hrαn : (r / α) ^ n = 1 := by
        rw [div_pow, hrn, hαn, div_self (by simpa [ι] using hι_inj.ne hc0)]
      obtain ⟨k, _, hk⟩ := hζL.eq_pow_of_pow_eq_one hrαn
      have hζ0 : ζ ≠ 0 := by
        intro h0
        have := hζn.pow_eq_one
        rw [h0, zero_pow (by omega)] at this
        exact one_ne_zero this.symm
      refine ⟨-(ζ ^ k), ?_, ?_⟩
      · exact neg_ne_zero.mpr (pow_ne_zero k hζ0)
      · rw [map_neg, map_pow, hk]
    have hprod_mem : ∀ t : Multiset L, (∀ x ∈ t, ∃ u : K, u ≠ 0 ∧ ι u = x) →
        ∃ u : K, u ≠ 0 ∧ ι u = t.prod := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => exact ⟨1, one_ne_zero, by simp⟩
      | cons a s ih =>
        obtain ⟨u₁, hu₁0, hu₁⟩ := ht a (Multiset.mem_cons_self a s)
        obtain ⟨u₂, hu₂0, hu₂⟩ := ih (fun x hx => ht x (Multiset.mem_cons_of_mem hx))
        refine ⟨u₁ * u₂, mul_ne_zero hu₁0 hu₂0, ?_⟩
        rw [Multiset.prod_cons, map_mul, hu₁, hu₂]
    obtain ⟨u, hu0, hu_eq⟩ := hprod_mem _ hroots_mem
    have hP₀_eval0 : ι (P₀.eval 0) = α ^ d * ι u := by
      rw [hu_eq, ← hP₀L_eval0]
      simp [P₀L]
    let β : K := P₀.eval 0 / u
    have hβ_eq : ι β = α ^ d := by
      rw [map_div₀, hP₀_eval0, mul_div_cancel_right₀ _ (by simpa using (hι_inj.ne hu0))]
    have hβ0 : β ≠ 0 := by
      intro h0
      have h0L : ι β = 0 := by rw [h0, map_zero]
      rw [hβ_eq] at h0L
      exact pow_ne_zero d hα0 h0L
    let g : ℕ := Nat.gcd d n
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left n (by omega)
    have hg_dvd_n : g ∣ n := Nat.gcd_dvd_right d n
    have hg_le_d : g ≤ d := Nat.gcd_le_left n (by omega)
    have hg_lt_n : g < n := lt_of_le_of_lt hg_le_d hdn
    let m : ℕ := n / g
    have hgm : g * m = n := Nat.mul_div_cancel' hg_dvd_n
    have hm2 : 2 ≤ m := by
      by_contra hm_lt
      have hm1 : m ≤ 1 := by omega
      have : g * m ≤ g * 1 := Nat.mul_le_mul_left g hm1
      omega
    let x : ℤ := Nat.gcdA d n
    let y : ℤ := Nat.gcdB d n
    have hbez : (g : ℤ) = (d : ℤ) * x + (n : ℤ) * y := Nat.gcd_eq_gcd_ab d n
    let b : K := β ^ x * c ^ y
    have hbm_L : ι (b ^ m) = ι c := by
      have hιb : ι b = (α ^ (d : ℤ)) ^ x * (α ^ (n : ℤ)) ^ y := by
        simp only [b, map_mul, map_zpow₀, hβ_eq, ← hαn, zpow_natCast]
      have hιb' : ι b = α ^ (g : ℤ) := by
        rw [hιb, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hα0, ← hbez]
      rw [map_pow, hιb', zpow_natCast, ← pow_mul, hgm, hαn]
    exact hc b m hm2 (hι_inj hbm_L)

theorem OMA.solution : type_of% @OMA.S_mo_498644.main := by
  intro K _ _ hζ a ha n hn
  have ha0 : a ≠ 0 := by
    intro h
    exact ha 0 2 (by norm_num) (by simp [h])
  have hc : ∀ b : K, ∀ d : ℕ, 2 ≤ d → b ^ d ≠ a⁻¹ := by
    intro b d hd hbd
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega)] at hbd
      exact inv_ne_zero ha0 hbd.symm
    have hinv : (b⁻¹) ^ d = a := by
      rw [inv_pow, hbd, inv_inv]
    exact ha b⁻¹ d hd hinv
  have hirr : Irreducible (Polynomial.X ^ n - Polynomial.C a⁻¹) :=
    irreducible_X_pow_sub_C_of_roots_of_unity hζ hc hn
  have hunit : IsUnit (Polynomial.C (-a)) :=
    Polynomial.isUnit_C.mpr (neg_ne_zero.mpr ha0).isUnit
  have hfac : (1 - Polynomial.C a * Polynomial.X ^ n) =
      Polynomial.C (-a) * (Polynomial.X ^ n - Polynomial.C a⁻¹) := by
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ ha0]
    simp only [map_neg, map_one]
    ring
  have hassoc : Associated (Polynomial.X ^ n - Polynomial.C a⁻¹)
      (1 - Polynomial.C a * Polynomial.X ^ n) :=
    ⟨hunit.unit, by rw [hfac, hunit.unit_spec]; ring⟩
  have hirr' : Irreducible (1 - Polynomial.C a * Polynomial.X ^ n) := hassoc.irreducible hirr
  have heval0 : (1 - Polynomial.C a * Polynomial.X ^ n).eval 0 ≠ 0 := by
    simp [show n ≠ 0 by omega]
  have hlaurent := irreducible_toLaurent_of_irreducible hirr' heval0
  simpa [map_sub, map_one, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow] using hlaurent
