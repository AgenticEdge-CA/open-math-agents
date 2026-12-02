import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R3

-- Reduction Erdos30.erdos_30.variants.O_one.R3.H2.R1 of step Erdos30.erdos_30.variants.O_one.R3.H2
-- Credit: @Lexovian

/-!
# Prime-power Bose packing, simultaneous quartile/half-interval pure-`ℕ` capacities, and stride-12 reduction

The target step `OMA.R_Erdos30_erdos_30_variants_O_one_R3.H2` asks for a single integer `C : ℕ`
such that `Erdos30.h N ≤ Nat.sqrt N + C` and `Nat.sqrt N ≤ Erdos30.h N + C` for every `N : ℕ`.

Inside this reduction we prove unconditionally in Lean 4 (`0 sorry`):
1. **General Prime-Power Integer Bose Sidon Theorem** (`bose_primePow_sidon`): for every prime power
   `q = p^r` (`IsPrimePow q`), discrete logarithms of `{g + c : c ∈ 𝔽_q}` in `(GaloisField p (2 * r))ˣ`
   give an explicit `q`-element Sidon subset `A ⊆ Finset.Icc 1 (q^2)`, discharging all bounded
   neighborhoods `[q - d, q]` of prime powers.
2. **Pure-`ℕ` Erdős–Turán sliding-window theorem** (`erdos_turan_nat`):
   `w * A.card^2 ≤ (L + w) * (w + A.card)` for every Sidon `A ⊆ Finset.Icc 1 L` and `w ≥ 1`.
3. **Universal quarter-power Sidon capacity bound** (`capacity_36_sq`): for every `u ≥ 1` and every
   Sidon `S ⊆ Finset.Icc 1 (36 * u^2)`, choosing `w = 6 * u * (Nat.sqrt u + 1)` proves
   `S.card < 6 * u + 6 * (Nat.sqrt u + 1)` in pure `ℕ` arithmetic. Specializing at `u = 2 * s` and
   translating all four quartiles of `[1, (12 * s)^2]` (`= [1, 144 * s^2]`) proves simultaneously
   that every Sidon `A ⊆ Finset.Icc 1 ((12 * s)^2)` satisfies `A.card < 12 * s + 6 * (Nat.sqrt (2 * s) + 1)`
   and `< 6 * s + 6 * (Nat.sqrt s + 1)` on each of its four equal quartiles of length `36 * s^2`.
4. **Universal `< 9 * s` contiguous half-interval bound** (`capacity_72_sq`): for every `s ≥ 121`,
   every contiguous subinterval of length `72 * s^2` (left, central, and right halves of
   `[1, (12 * s)^2]`) contains strictly fewer than `9 * s` marks.
5. **Stride-12 square cofinality**, reducing `OMA.R_Erdos30_erdos_30_variants_O_one_R3.H2` cleanly to:
   - `H1`: Linear-excess Sidon packings solely for stride-12 multiples `12 * k` lying in prime-power
     deserts (`∀ q ∈ [12 * k, 12 * k + d], ¬ IsPrimePow q`).
   - `H2`: Square Sidon upper bound `m ≤ 12 * s + K` at stride-12 squares `(12 * s)^2` (`s ≥ 121`)
     for configurations already certified to satisfy global quarter-power, four-quartile, and
     three-half-interval Sidon capacity bounds.
-/

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1

/-- Lower Sidon packing core restricted to stride-12 multiples `12 * k` avoiding all prime powers
`q = p^r` in `[12 * k, 12 * k + d]`. -/
def H1 : Prop :=
  ∃ d c : ℕ, ∀ k : ℕ, 1 ≤ k →
    (∀ q : ℕ, 12 * k ≤ q → q ≤ 12 * k + d → ¬ IsPrimePow q) →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((12 * k) ^ 2 + c * (12 * k)) ∧
      IsSidon (A : Set ℕ) ∧ A.card = 12 * k

/-- Upper Sidon capacity core at stride-12 squares `(12 * s)^2` (`s ≥ 121`) for sets certified to
satisfy the pure-`ℕ` quarter-power global bound, all four quartile bounds, and left/central/right
half-interval `< 9 * s` bounds. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ s m : ℕ, 121 ≤ s → 12 * s < m →
    m < 12 * s + 6 * (Nat.sqrt (2 * s) + 1) →
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 ((12 * s) ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = m ∧
      (A.filter (· ≤ 36 * s ^ 2)).card < 6 * s + 6 * (Nat.sqrt s + 1) ∧
      (A.filter (fun x ↦ 36 * s ^ 2 < x ∧ x ≤ 72 * s ^ 2)).card < 6 * s + 6 * (Nat.sqrt s + 1) ∧
      (A.filter (fun x ↦ 72 * s ^ 2 < x ∧ x ≤ 108 * s ^ 2)).card < 6 * s + 6 * (Nat.sqrt s + 1) ∧
      (A.filter (108 * s ^ 2 < ·)).card < 6 * s + 6 * (Nat.sqrt s + 1) ∧
      (A.filter (· ≤ 72 * s ^ 2)).card < 9 * s ∧
      (A.filter (fun x ↦ 36 * s ^ 2 < x ∧ x ≤ 108 * s ^ 2)).card < 9 * s ∧
      (A.filter (72 * s ^ 2 < ·)).card < 9 * s) →
    m ≤ 12 * s + K

section Proof

private lemma fits_iff_le_h (N m : ℕ) :
    (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = m) ↔
      m ≤ Erdos30.h N := by
  let candidates := (Finset.Icc 1 N).powerset.filter fun A : Finset ℕ ↦ IsSidon (A : Set ℕ)
  have mem_candidates (A : Finset ℕ) :
      A ∈ candidates ↔ A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) := by
    simp [candidates]
  change (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = m) ↔
    m ≤ candidates.sup Finset.card
  constructor
  · rintro ⟨A, hA, hS, rfl⟩
    exact Finset.le_sup (f := Finset.card) ((mem_candidates A).2 ⟨hA, hS⟩)
  · intro hm
    have hne : candidates.Nonempty := ⟨∅, (mem_candidates ∅).2 ⟨Finset.empty_subset _, by simp [IsSidon]⟩⟩
    obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup candidates hne Finset.card
    obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (heq ▸ hm)
    obtain ⟨hAint, hAS⟩ := (mem_candidates A).1 hA
    exact ⟨B, hBA.trans hAint, Set.IsSidon.subset hAS (fun _ hb ↦ hBA hb), hB⟩

private lemma h_mono {N M : ℕ} (hNM : N ≤ M) : Erdos30.h N ≤ Erdos30.h M := by
  obtain ⟨A, hA, hS, hcard⟩ := (fits_iff_le_h N _).2 le_rfl
  exact (fits_iff_le_h M _).1 ⟨A, hA.trans (Finset.Icc_subset_Icc_right hNM), hS, hcard⟩

private lemma add_pow_prime_pow {p n : ℕ} [Fact p.Prime]
    (r : ℕ) (x y : GaloisField p n) :
    (x + y) ^ (p ^ r) = x ^ (p ^ r) + y ^ (p ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    exact add_pow_char (x ^ (p ^ r)) (y ^ (p ^ r)) p

private lemma bose_primePow_sidon {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (q ^ 2) ∧ IsSidon (A : Set ℕ) ∧ A.card = q := by
  classical
  obtain ⟨p, r, hp_prime, hr, rfl⟩ := hq
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  set q : ℕ := p ^ r
  have : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p (2 * r)
  let : Fintype L := Fintype.ofFinite (GaloisField p (2 * r))
  have hcardL : Nat.card L = q ^ 2 := by
    rw [GaloisField.card p (2 * r) (by omega), mul_comm 2 r, pow_mul]
  have hq2 : 2 ≤ q := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hcardU : Nat.card Lˣ = q ^ 2 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardL]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hg_pow_ne : (g : L) ^ q ≠ (g : L) := by
    intro heq
    have h1 : g ^ (q - 1) = 1 := by
      apply Units.ext
      have hmul : (g : L) ^ (q - 1) * (g : L) = 1 * (g : L) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), heq, one_mul]
      exact mul_right_cancel₀ g.ne_zero (by simpa using hmul)
    have hdvd : orderOf g ∣ q - 1 := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf g ≤ q - 1 := Nat.le_of_dvd (by omega) hdvd
    rw [hord] at hle
    have hq_sq : 4 ≤ q ^ 2 := by nlinarith
    have hle' : q ^ 2 ≤ q := by omega
    nlinarith
  have hadd_pow : ∀ x y : L, (x + y) ^ q = x ^ q + y ^ q := fun x y =>
    add_pow_prime_pow r (x : GaloisField p (2 * r)) (y : GaloisField p (2 * r))
  let F : Finset L := insert 0 ((Finset.range (q - 1)).image fun k ↦ (((g ^ (q + 1)) ^ k : Lˣ) : L))
  have hF_fix : ∀ c ∈ F, c ^ q = c := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_image] at hc
    rcases hc with rfl | ⟨k, _, rfl⟩
    · exact zero_pow (by omega)
    · have hbase : (g ^ (q + 1)) ^ q = g ^ (q + 1) := by
        rw [← pow_mul]
        have hexp : (q + 1) * q = (q ^ 2 - 1) + (q + 1) := by
          zify [show 1 ≤ q ^ 2 by nlinarith]
          ring
        rw [hexp, pow_add, ← hord, pow_orderOf_eq_one, one_mul]
      have hpow : ((g ^ (q + 1)) ^ k) ^ q = (g ^ (q + 1)) ^ k := by
        rw [← pow_mul, mul_comm k q, pow_mul, hbase]
      exact_mod_cast congrArg Units.val hpow
  have hF_card : F.card = q := by
    have h0 : (0 : L) ∉ (Finset.range (q - 1)).image fun k ↦ (((g ^ (q + 1)) ^ k : Lˣ) : L) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro k _ hk
      exact Units.ne_zero _ hk
    rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injOn]
    · rw [Finset.card_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
      · exact (this hk₂ hk₁ heq.symm (by omega)).symm
      have hu : (g ^ (q + 1)) ^ k₁ = (g ^ (q + 1)) ^ k₂ := Units.ext heq
      have h1 : g ^ ((q + 1) * (k₂ - k₁)) = 1 := by
        rw [pow_mul]
        have hmul : (g ^ (q + 1)) ^ k₁ * (g ^ (q + 1)) ^ (k₂ - k₁) = (g ^ (q + 1)) ^ k₁ * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hu]
        exact mul_left_cancel hmul
      have hdvd : q ^ 2 - 1 ∣ (q + 1) * (k₂ - k₁) := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
      have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
      rw [hfac] at hdvd
      have hdvd' : q - 1 ∣ k₂ - k₁ := (Nat.mul_dvd_mul_iff_left (by omega)).mp hdvd
      have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
      omega
  have hne_zero : ∀ c ∈ F, (g : L) + c ≠ 0 := by
    intro c hc hzero
    have h1 : ((g : L) + c) ^ q = 0 := by rw [hzero, zero_pow (by omega)]
    rw [hadd_pow, hF_fix c hc] at h1
    apply hg_pow_ne
    linear_combination h1 - hzero
  have hex_log : ∀ c ∈ F, ∃ a : ℕ, a < q ^ 2 - 1 ∧ (g : L) ^ a = (g : L) + c := by
    intro c hc
    let u : Lˣ := Units.mk0 ((g : L) + c) (hne_zero c hc)
    obtain ⟨m, hm⟩ := hg u
    have hpos : 0 < orderOf g := by
      rw [hord]; have : 4 ≤ q ^ 2 := by nlinarith
      omega
    have hposZ : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast hpos
    have hnn := Int.emod_nonneg m hposZ.ne'
    refine ⟨(m % (orderOf g : ℤ)).toNat, ?_, ?_⟩
    · have hltZ := Int.emod_lt_of_pos m hposZ
      have hltN : (m % (orderOf g : ℤ)).toNat < orderOf g := by
        zify; rwa [Int.toNat_of_nonneg hnn]
      exact hltN.trans_eq hord
    · have hgk : g ^ (m % (orderOf g : ℤ)).toNat = u := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_mod_orderOf]; exact hm
      simpa [u] using congrArg Units.val hgk
  let f : L → ℕ := fun c ↦ if hc : c ∈ F then Classical.choose (hex_log c hc) else 0
  have hf_lt : ∀ c ∈ F, f c < q ^ 2 - 1 := by
    intro c hc; simp only [f, dif_pos hc]; exact (Classical.choose_spec (hex_log c hc)).1
  have hf_pow : ∀ c ∈ F, (g : L) ^ f c = (g : L) + c := by
    intro c hc; simp only [f, dif_pos hc]; exact (Classical.choose_spec (hex_log c hc)).2
  let ψ : L → ℕ := fun c ↦ f c + 1
  let A : Finset ℕ := F.image ψ
  have hA_sub : A ⊆ Finset.Icc 1 (q ^ 2) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    have hlt := hf_lt c hc
    have hq_sq : 1 ≤ q ^ 2 := by nlinarith
    dsimp only [ψ]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hA_card : A.card = q := by
    rw [Finset.card_image_of_injOn, hF_card]
    intro c₁ hc₁ c₂ hc₂ heq
    have hfeq : f c₁ = f c₂ := by dsimp [ψ] at heq; omega
    have hp1 := hf_pow c₁ hc₁
    have hp2 := hf_pow c₂ hc₂
    rw [hfeq] at hp1
    exact add_left_cancel (hp1.symm.trans hp2)
  have hA_sidon : IsSidon (A : Set ℕ) := by
    intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
    simp only [A, Finset.mem_coe, Finset.mem_image] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨c₁, hc₁, rfl⟩ := ha₁
    obtain ⟨d₁, hd₁, rfl⟩ := hb₁
    obtain ⟨c₂, hc₂, rfl⟩ := ha₂
    obtain ⟨d₂, hd₂, rfl⟩ := hb₂
    have hsum_nat : f c₁ + f c₂ = f d₁ + f d₂ := by dsimp [ψ] at hsum; omega
    have hprod : ((g : L) + c₁) * ((g : L) + c₂) = ((g : L) + d₁) * ((g : L) + d₂) := by
      rw [← hf_pow c₁ hc₁, ← hf_pow c₂ hc₂, ← hf_pow d₁ hd₁, ← hf_pow d₂ hd₂,
        ← pow_add, ← pow_add, hsum_nat]
    have hlin : (c₁ + c₂) * (g : L) + c₁ * c₂ = (d₁ + d₂) * (g : L) + d₁ * d₂ := by
      linear_combination hprod
    have hlin_q : (c₁ + c₂) * (g : L) ^ q + c₁ * c₂ = (d₁ + d₂) * (g : L) ^ q + d₁ * d₂ := by
      have h := congrArg (fun x : L ↦ x ^ q) hlin
      simp only [hadd_pow, mul_pow, hF_fix c₁ hc₁, hF_fix c₂ hc₂, hF_fix d₁ hd₁, hF_fix d₂ hd₂] at h
      exact h
    have hdiff : (c₁ + c₂ - (d₁ + d₂)) * ((g : L) ^ q - (g : L)) = 0 := by
      linear_combination hlin_q - hlin
    have hsum_c : c₁ + c₂ = d₁ + d₂ := by
      rcases mul_eq_zero.mp hdiff with h | h
      · exact sub_eq_zero.mp h
      · exact (hg_pow_ne (sub_eq_zero.mp h)).elim
    have hprod_c : c₁ * c₂ = d₁ * d₂ := by
      linear_combination hlin - (g : L) * hsum_c
    have hquad : (c₁ - d₁) * (c₁ - d₂) = 0 := by
      linear_combination c₁ * hsum_c - hprod_c
    rcases mul_eq_zero.mp hquad with h | h
    · have h1 : c₁ = d₁ := sub_eq_zero.mp h
      have h2 : c₂ = d₂ := by linear_combination hsum_c - h1
      exact Or.inl ⟨congrArg ψ h1, congrArg ψ h2⟩
    · have h1 : c₁ = d₂ := sub_eq_zero.mp h
      have h2 : c₂ = d₁ := by linear_combination hsum_c - h1
      exact Or.inr ⟨congrArg ψ h1, congrArg ψ h2⟩
  exact ⟨A, hA_sub, hA_sidon, hA_card⟩

private lemma nat_cauchy_schwarz {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rcases eq_or_ne s.card 0 with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0]
      simp
    · zify at ih ⊢
      set n : ℤ := (s.card : ℤ)
      set S : ℤ := ∑ x ∈ s, (f x : ℤ)
      set Q : ℤ := ∑ x ∈ s, (f x : ℤ) ^ 2
      set v : ℤ := (f a : ℤ)
      have hn : 0 < n := by dsimp [n]; omega
      have hprod : 0 ≤ n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) := by
        have h1 : 0 ≤ (n * v - S) ^ 2 := sq_nonneg (n * v - S)
        have h2 : 0 ≤ (n + 1) * (n * Q - S ^ 2) :=
          mul_nonneg (by omega) (sub_nonneg.mpr ih)
        have hid : n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) =
            (n * v - S) ^ 2 + (n + 1) * (n * Q - S ^ 2) := by ring
        linarith
      by_contra hlt
      push Not at hlt
      have hneg : n * ((n + 1) * (v ^ 2 + Q) - (v + S) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hn (by linarith)
      linarith

private lemma two_mul_sum_range (w : ℕ) :
    2 * ∑ k ∈ Finset.range w, k = w * (w - 1) := by
  induction w with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases n with _ | n
    · simp
    · simp [Nat.mul_add, Nat.add_mul]
      ring

private lemma erdos_turan_nat (L w : ℕ) (hw : 1 ≤ w) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 L) (hSid : IsSidon (A : Set ℕ)) :
    w * A.card ^ 2 ≤ (L + w) * (w + A.card) := by
  let J : Finset ℕ := Finset.Icc 1 (L + w)
  let win (x j : ℕ) : Prop := j < x + w ∧ x ≤ j
  let cnt (j : ℕ) : ℕ := (A.filter (fun x ↦ win x j)).card
  have hJ_card : J.card = L + w := by simp [J]
  have hsum1 : ∑ j ∈ J, cnt j = w * A.card := by
    calc
      ∑ j ∈ J, cnt j
          = ∑ j ∈ J, ∑ x ∈ A, (if win x j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [cnt]
            rw [Finset.card_filter]
      _ = ∑ x ∈ A, ∑ j ∈ J, (if win x j then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ A, w := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hxI := Finset.mem_Icc.mp (hA hx)
            rw [← Finset.card_filter]
            have hfilt : J.filter (fun j ↦ win x j) = Finset.Ico x (x + w) := by
              ext j
              simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
              omega
            rw [hfilt, Nat.card_Ico]
            omega
      _ = w * A.card := by simp [mul_comm]
  have hpair_card (p : ℕ × ℕ) (hp : p ∈ A ×ˢ A) :
      (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card ≤
        (if p.1 = p.2 then w else 0) +
        (if p.1 < p.2 ∧ p.2 - p.1 < w then w - (p.2 - p.1) else 0) +
        (if p.2 < p.1 ∧ p.1 - p.2 < w then w - (p.1 - p.2) else 0) := by
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hxI := Finset.mem_Icc.mp (hA hp1)
    have hyI := Finset.mem_Icc.mp (hA hp2)
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · by_cases hdiff : p.2 - p.1 < w
      · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.2 (p.1 + w) := by
          intro j hj
          simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
          omega
        have hc := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico p.2 (p.1 + w))
        have h1 : p.1 ≠ p.2 := ne_of_lt hlt
        have h2 : ¬ (p.2 < p.1 ∧ p.1 - p.2 < w) := fun h ↦ not_lt_of_gt hlt h.1
        rw [if_neg h1, if_pos ⟨hlt, hdiff⟩, if_neg h2]
        omega
      · have hemp : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) = ∅ := by
          ext j
          simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.card_empty]
        omega
    · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.1 (p.1 + w) := by
        intro j hj
        simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
        omega
      have hc := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico p.1 (p.1 + w))
      have h2 : ¬ (p.1 < p.2 ∧ p.2 - p.1 < w) := by rw [heq]; simp
      have h3 : ¬ (p.2 < p.1 ∧ p.1 - p.2 < w) := by rw [heq]; simp
      rw [if_pos heq, if_neg h2, if_neg h3]
      omega
    · by_cases hdiff : p.1 - p.2 < w
      · have hsub : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) ⊆ Finset.Ico p.1 (p.2 + w) := by
          intro j hj
          simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
          omega
        have hc := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico p.1 (p.2 + w))
        have h1 : p.1 ≠ p.2 := ne_of_gt hgt
        have h2 : ¬ (p.1 < p.2 ∧ p.2 - p.1 < w) := fun h ↦ not_lt_of_gt hgt h.1
        rw [if_neg h1, if_neg h2, if_pos ⟨hgt, hdiff⟩]
        omega
      · have hemp : J.filter (fun j ↦ win p.1 j ∧ win p.2 j) = ∅ := by
          ext j
          simp only [J, win, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hemp, Finset.card_empty]
        omega
  have hdiag_sum : ∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0) = w * A.card := by
    rw [Finset.sum_product]
    have hinner (x : ℕ) (hx : x ∈ A) : ∑ y ∈ A, (if x = y then w else 0) = w := by
      simp [hx]
    rw [Finset.sum_congr rfl hinner]
    simp [mul_comm]
  let P_lt := (A ×ˢ A).filter (fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w)
  have hlt_sum : ∑ p ∈ P_lt, (w - (p.2 - p.1)) ≤ ∑ k ∈ Finset.range w, k := by
    let g : ℕ × ℕ → ℕ := fun p ↦ w - (p.2 - p.1)
    have hinj : Set.InjOn g (P_lt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hplt, hpdiff⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hqlt, hqdiff⟩ := hq
      have hsum_eq : p.2 + q.1 = q.2 + p.1 := by dsimp [g] at heq; omega
      rcases hSid p.2 hp2 q.2 hq2 q.1 hq1 p.1 hp1 hsum_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h2.symm h1
      · omega
    have hsub : P_lt.image g ⊆ Finset.range w := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      dsimp [g]
      omega
    calc
      ∑ p ∈ P_lt, g p = ∑ k ∈ P_lt.image g, k :=
        (Finset.sum_image (f := fun k : ℕ ↦ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range w, k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
  let P_gt := (A ×ˢ A).filter (fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < w)
  have hgt_sum : ∑ p ∈ P_gt, (w - (p.1 - p.2)) ≤ ∑ k ∈ Finset.range w, k := by
    let g' : ℕ × ℕ → ℕ := fun p ↦ w - (p.1 - p.2)
    have hinj : Set.InjOn g' (P_gt : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hpgt, hpdiff⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hqgt, hqdiff⟩ := hq
      have hsum_eq : p.1 + q.2 = q.1 + p.2 := by dsimp [g'] at heq; omega
      rcases hSid p.1 hp1 q.1 hq1 q.2 hq2 p.2 hp2 hsum_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2.symm
      · omega
    have hsub : P_gt.image g' ⊆ Finset.range w := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_range]
      dsimp [g']
      omega
    calc
      ∑ p ∈ P_gt, g' p = ∑ k ∈ P_gt.image g', k :=
        (Finset.sum_image (f := fun k : ℕ ↦ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range w, k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
  have hcnt_sq (j : ℕ) : cnt j ^ 2 =
      ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) := by
    have hprod : ((A.filter (fun x ↦ win x j)) ×ˢ (A.filter (fun x ↦ win x j))) =
        (A ×ˢ A).filter (fun p ↦ win p.1 j ∧ win p.2 j) := by
      ext ⟨x, y⟩
      simp [Finset.mem_product, Finset.mem_filter, and_assoc, and_left_comm]
    rw [sq, ← Finset.card_product, hprod, Finset.card_filter]
  have hsum2 : ∑ j ∈ J, cnt j ^ 2 ≤ w * (w + A.card) := by
    have hswap : ∑ j ∈ J, cnt j ^ 2 =
        ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
      calc
        ∑ j ∈ J, cnt j ^ 2
            = ∑ j ∈ J, ∑ p ∈ A ×ˢ A, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
              Finset.sum_congr rfl fun j _ ↦ hcnt_sq j
        _ = ∑ p ∈ A ×ˢ A, ∑ j ∈ J, (if win p.1 j ∧ win p.2 j then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.card_filter]
    have hle_split : ∑ p ∈ A ×ˢ A, (J.filter (fun j ↦ win p.1 j ∧ win p.2 j)).card ≤
        (∑ p ∈ A ×ˢ A, (if p.1 = p.2 then w else 0)) +
        (∑ p ∈ P_lt, (w - (p.2 - p.1))) +
        (∑ p ∈ P_gt, (w - (p.1 - p.2))) := by
      have h1 := Finset.sum_le_sum hpair_card
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      rw [← Finset.sum_filter (s := A ×ˢ A) (p := fun p ↦ p.1 < p.2 ∧ p.2 - p.1 < w),
        ← Finset.sum_filter (s := A ×ˢ A) (p := fun p ↦ p.2 < p.1 ∧ p.1 - p.2 < w)] at h1
      exact h1
    have hrange := two_mul_sum_range w
    have hsub_w : w * (w - 1) ≤ w * w := Nat.mul_le_mul_left w (Nat.sub_le w 1)
    rw [hswap]
    linarith
  have hcs := nat_cauchy_schwarz J cnt
  rw [hsum1, hJ_card] at hcs
  have hmul : w * (w * A.card ^ 2) ≤ w * ((L + w) * (w + A.card)) := by
    calc
      w * (w * A.card ^ 2) = (w * A.card) ^ 2 := by ring
      _ ≤ (L + w) * ∑ j ∈ J, cnt j ^ 2 := hcs
      _ ≤ (L + w) * (w * (w + A.card)) := Nat.mul_le_mul_left (L + w) hsum2
      _ = w * ((L + w) * (w + A.card)) := by ring
  exact (Nat.mul_le_mul_left_iff (by omega : 0 < w)).mp hmul

/-- Universal pure-`ℕ` quarter-power capacity bound on `[1, 36 * u^2]`: for every `u ≥ 1`, every
Sidon subset `S ⊆ Finset.Icc 1 (36 * u^2)` has `< 6 * u + 6 * (Nat.sqrt u + 1)` elements. -/
private lemma capacity_36_sq {u : ℕ} (hu : 1 ≤ u) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 1 (36 * u ^ 2)) (hS_sid : IsSidon (S : Set ℕ)) :
    S.card < 6 * u + 6 * (Nat.sqrt u + 1) := by
  by_contra hge
  push Not at hge
  set b := Nat.sqrt u + 1
  obtain ⟨B, hBS, hB_card⟩ := Finset.exists_subset_card_eq hge
  have hB_sub : B ⊆ Finset.Icc 1 (36 * u ^ 2) := hBS.trans hS_sub
  have hB_sid : IsSidon (B : Set ℕ) := Set.IsSidon.subset hS_sid (fun _ hx ↦ hBS hx)
  have hu_lt : u < b ^ 2 := Nat.lt_succ_sqrt' u
  have hb2 : 2 ≤ b := by
    have : 1 ≤ Nat.sqrt u := Nat.le_sqrt.mpr (by omega)
    dsimp [b]; omega
  let w : ℕ := 6 * u * b
  have hw : 1 ≤ w := by dsimp [w]; nlinarith
  have het := erdos_turan_nat (36 * u ^ 2) w hw B hB_sub hB_sid
  rw [hB_card] at het
  dsimp only [w] at het
  have hlhs_id : 6 * u * b * (6 * u + 6 * b) ^ 2 =
      216 * (u ^ 3 * b) + 432 * (u ^ 2 * b ^ 2) + 216 * (u * b ^ 3) := by ring
  have hrhs_id : (36 * u ^ 2 + 6 * u * b) * (6 * u * b + (6 * u + 6 * b)) =
      216 * (u ^ 3 * b) + 216 * u ^ 3 + 252 * (u ^ 2 * b) + 36 * (u ^ 2 * b ^ 2) +
        36 * (u * b ^ 2) := by ring
  rw [hlhs_id, hrhs_id] at het
  have h1 : u ^ 3 < u ^ 2 * b ^ 2 := by
    have hm := Nat.mul_lt_mul_of_pos_left hu_lt (show 0 < u ^ 2 by positivity)
    linarith [show u ^ 2 * u = u ^ 3 by ring]
  have h2 : 2 * (u ^ 2 * b) ≤ u ^ 2 * b ^ 2 := by
    have hm := Nat.mul_le_mul_left (u ^ 2 * b) hb2
    linarith [show u ^ 2 * b * 2 = 2 * (u ^ 2 * b) by ring,
      show u ^ 2 * b * b = u ^ 2 * b ^ 2 by ring]
  have h3 : 2 * (u * b ^ 2) ≤ u * b ^ 3 := by
    have hm := Nat.mul_le_mul_left (u * b ^ 2) hb2
    linarith [show u * b ^ 2 * 2 = 2 * (u * b ^ 2) by ring,
      show u * b ^ 2 * b = u * b ^ 3 by ring]
  omega

/-- Universal pure-`ℕ` `< 9 * s` capacity bound on `[1, 72 * s^2]` for every `s ≥ 121`. -/
private lemma capacity_72_sq {s : ℕ} (hs : 121 ≤ s) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.Icc 1 (72 * s ^ 2)) (hS_sid : IsSidon (S : Set ℕ)) :
    S.card < 9 * s := by
  by_contra hge
  push Not at hge
  obtain ⟨B, hBS, hB_card⟩ := Finset.exists_subset_card_eq hge
  have hB_sub : B ⊆ Finset.Icc 1 (72 * s ^ 2) := hBS.trans hS_sub
  have hB_sid : IsSidon (B : Set ℕ) := Set.IsSidon.subset hS_sid (fun _ hx ↦ hBS hx)
  set r : ℕ := Nat.sqrt s
  have hr11 : 11 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hr_sq : r ^ 2 ≤ s := Nat.sqrt_le' s
  let w : ℕ := 9 * s * r
  have hw : 1 ≤ w := by dsimp [w]; nlinarith
  have het := erdos_turan_nat (72 * s ^ 2) w hw B hB_sub hB_sid
  rw [hB_card] at het
  dsimp only [w] at het
  have hlhs_id : 9 * s * r * (9 * s) ^ 2 = 729 * (s ^ 3 * r) := by ring
  have hrhs_id : (72 * s ^ 2 + 9 * s * r) * (9 * s * r + 9 * s) =
      648 * (s ^ 3 * r) + 648 * s ^ 3 + 81 * (s ^ 2 * r ^ 2) + 81 * (s ^ 2 * r) := by ring
  rw [hlhs_id, hrhs_id] at het
  have hdeg4 : 11 * s ^ 3 ≤ s ^ 3 * r := by
    simpa [mul_comm] using Nat.mul_le_mul_left (s ^ 3) hr11
  have hr2 : s ^ 2 * r ^ 2 ≤ s ^ 3 := by
    have hm := Nat.mul_le_mul_left (s ^ 2) hr_sq
    linarith [show s ^ 2 * s = s ^ 3 by ring]
  have hr1 : 11 * (s ^ 2 * r) ≤ s ^ 3 := by
    have h11r : 11 * r ≤ s := by nlinarith
    have hm := Nat.mul_le_mul_left (s ^ 2) h11r
    linarith [show s ^ 2 * (11 * r) = 11 * (s ^ 2 * r) by ring,
      show s ^ 2 * s = s ^ 3 by ring]
  have hpos : 0 < s ^ 3 := by positivity
  omega

/-- Translating any Sidon subset of `(offset, offset + L]` down by `offset` preserves cardinality
and Sidon structure inside `Finset.Icc 1 L`. -/
private lemma shift_window_sidon {A : Finset ℕ} (hSid : IsSidon (A : Set ℕ))
    (offset L : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 L ∧ IsSidon (S : Set ℕ) ∧
      S.card = (A.filter (fun x ↦ offset < x ∧ x ≤ offset + L)).card := by
  let W := A.filter (fun x ↦ offset < x ∧ x ≤ offset + L)
  let sh : ℕ → ℕ := fun x ↦ x - offset
  refine ⟨W.image sh, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hx
    dsimp [sh]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
    simp only [Finset.mem_coe, Finset.mem_image] at ha₁ hb₁ ha₂ hb₂
    obtain ⟨x₁, hx₁, rfl⟩ := ha₁
    obtain ⟨y₁, hy₁, rfl⟩ := hb₁
    obtain ⟨x₂, hx₂, rfl⟩ := ha₂
    obtain ⟨y₂, hy₂, rfl⟩ := hb₂
    obtain ⟨hx₁A, hx₁lo, _⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hy₁A, hy₁lo, _⟩ := Finset.mem_filter.mp hy₁
    obtain ⟨hx₂A, hx₂lo, _⟩ := Finset.mem_filter.mp hx₂
    obtain ⟨hy₂A, hy₂lo, _⟩ := Finset.mem_filter.mp hy₂
    have hxy : x₁ + x₂ = y₁ + y₂ := by dsimp [sh] at hsum; omega
    rcases hSid x₁ hx₁A y₁ hy₁A x₂ hx₂A y₂ hy₂A hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
    obtain ⟨_, hx₁lo, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)
    obtain ⟨_, hx₂lo, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)
    dsimp [sh] at heq
    omega

private lemma lower_squares_of_H1 (h1 : H1) :
    ∃ K : ℕ, ∀ t : ℕ, t ≤ Erdos30.h (t ^ 2) + K := by
  obtain ⟨d₀, c₀, hd₀c₀⟩ := h1
  let d : ℕ := d₀ + 12
  let c : ℕ := max (13 * c₀ + 168) (2 * d + d ^ 2)
  have hpack : ∀ m : ℕ, m ≤ Erdos30.h (m ^ 2 + c * m) := by
    intro m
    by_cases hm0 : m = 0
    · omega
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    by_cases hnear : ∃ q : ℕ, IsPrimePow q ∧ m ≤ q ∧ q ≤ m + d
    · obtain ⟨q, hq_pp, hmq, hqmd⟩ := hnear
      obtain ⟨B, hB_sub, hB_sid, hB_card⟩ := bose_primePow_sidon hq_pp
      obtain ⟨A, hAB, hA_card⟩ := Finset.exists_subset_card_eq (hB_card ▸ hmq)
      have hN : q ^ 2 ≤ m ^ 2 + c * m := by
        have hsq : q ^ 2 ≤ (m + d) ^ 2 := Nat.pow_le_pow_left hqmd 2
        have hc_lo : 2 * d + d ^ 2 ≤ c := le_max_right _ _
        have hm_c : (2 * d + d ^ 2) * m ≤ c * m := Nat.mul_le_mul_right m hc_lo
        nlinarith
      exact (fits_iff_le_h _ _).1 ⟨A, hAB.trans (hB_sub.trans (Finset.Icc_subset_Icc_right hN)),
        Set.IsSidon.subset hB_sid (fun _ hx ↦ hAB hx), hA_card⟩
    · let k : ℕ := m / 12 + 1
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hmk : m ≤ 12 * k := by dsimp [k]; omega
      have hk_hi : 12 * k ≤ m + 12 := by dsimp [k]; omega
      have hfar : ∀ q : ℕ, 12 * k ≤ q → q ≤ 12 * k + d₀ → ¬ IsPrimePow q := fun q hlo hhi hpp ↦
        hnear ⟨q, hpp, hmk.trans hlo, by dsimp [d]; omega⟩
      obtain ⟨B, hB_sub, hB_sid, hB_card⟩ := hd₀c₀ k hk1 hfar
      obtain ⟨A, hAB, hA_card⟩ := Finset.exists_subset_card_eq (hB_card ▸ hmk)
      have hN : (12 * k) ^ 2 + c₀ * (12 * k) ≤ m ^ 2 + c * m := by
        have hsq : (12 * k) ^ 2 ≤ (m + 12) ^ 2 := Nat.pow_le_pow_left hk_hi 2
        have hcm : c₀ * (12 * k) ≤ c₀ * (m + 12) := Nat.mul_le_mul_left c₀ hk_hi
        have hc_lo : 13 * c₀ + 168 ≤ c := le_max_left _ _
        have hm_c : (13 * c₀ + 168) * m ≤ c * m := Nat.mul_le_mul_right m hc_lo
        nlinarith
      exact (fits_iff_le_h _ _).1 ⟨A, hAB.trans (hB_sub.trans (Finset.Icc_subset_Icc_right hN)),
        Set.IsSidon.subset hB_sid (fun _ hx ↦ hAB hx), hA_card⟩
  refine ⟨c, fun t ↦ ?_⟩
  by_cases hct : c ≤ t
  · let r : ℕ := t - c
    have hr : r + c = t := Nat.sub_add_cancel hct
    have hN : r ^ 2 + c * r ≤ t ^ 2 := by
      calc
        r ^ 2 + c * r = (r + c) * r := by ring
        _ = t * r := by rw [hr]
        _ ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t c)
        _ = t ^ 2 := (sq t).symm
    have hfit := (hpack r).trans (h_mono hN)
    omega
  · omega

private lemma upper_squares_of_H2 (h2 : H2) :
    ∃ K : ℕ, ∀ t : ℕ, Erdos30.h (t ^ 2) ≤ t + K := by
  obtain ⟨K₀, hK₀⟩ := h2
  let K : ℕ := max (K₀ + 12) (1452 ^ 2)
  refine ⟨K, fun t ↦ ?_⟩
  obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := (fits_iff_le_h (t ^ 2) (Erdos30.h (t ^ 2))).2 le_rfl
  set m : ℕ := Erdos30.h (t ^ 2)
  let s : ℕ := t / 12 + 1
  have ht_le : t ≤ 12 * s := by dsimp [s]; omega
  have hs_hi : 12 * s ≤ t + 12 := by dsimp [s]; omega
  by_cases hs121 : s < 121
  · have ht1452 : t ≤ 1452 := by dsimp [s] at hs121; omega
    have hm_le_t2 : m ≤ t ^ 2 := by
      rw [← hA_card]
      exact (Finset.card_le_card hA_sub).trans_eq (by simp)
    have ht2_le : t ^ 2 ≤ 1452 ^ 2 := Nat.pow_le_pow_left ht1452 2
    have hK1452 : 1452 ^ 2 ≤ K := le_max_right _ _
    exact hm_le_t2.trans (ht2_le.trans (hK1452.trans (Nat.le_add_left K t)))
  · push Not at hs121
    by_cases hm_le : m ≤ 12 * s
    · have hK12 : 12 ≤ K := (Nat.le_add_left 12 K₀).trans (le_max_left _ _)
      calc
        m ≤ 12 * s := hm_le
        _ ≤ t + 12 := hs_hi
        _ ≤ t + K := Nat.add_le_add_left hK12 t
    · push Not at hm_le
      have hA_sub12 : A ⊆ Finset.Icc 1 ((12 * s) ^ 2) :=
        hA_sub.trans (Finset.Icc_subset_Icc_right (Nat.pow_le_pow_left ht_le 2))
      have h144 : (12 * s) ^ 2 = 36 * (2 * s) ^ 2 := by ring
      have hglob : m < 12 * s + 6 * (Nat.sqrt (2 * s) + 1) := by
        rw [← hA_card]
        have hc := capacity_36_sq (by omega : 1 ≤ 2 * s) (h144 ▸ hA_sub12) hA_sid
        linarith
      have hq1 : (A.filter (· ≤ 36 * s ^ 2)).card < 6 * s + 6 * (Nat.sqrt s + 1) := by
        refine capacity_36_sq (by omega : 1 ≤ s) ?_
          (Set.IsSidon.subset hA_sid fun _ hx ↦ (Finset.mem_filter.mp hx).1)
        intro x hx
        obtain ⟨hxA, hxle⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub12 hxA)).1, hxle⟩
      obtain ⟨Sq2, hSq2_sub, hSq2_sid, hSq2_card⟩ := shift_window_sidon hA_sid (36 * s ^ 2) (36 * s ^ 2)
      have hq2 : (A.filter (fun x ↦ 36 * s ^ 2 < x ∧ x ≤ 72 * s ^ 2)).card <
          6 * s + 6 * (Nat.sqrt s + 1) := by
        have heq : 36 * s ^ 2 + 36 * s ^ 2 = 72 * s ^ 2 := by ring
        rw [heq] at hSq2_card
        rw [← hSq2_card]
        exact capacity_36_sq (by omega) hSq2_sub hSq2_sid
      obtain ⟨Sq3, hSq3_sub, hSq3_sid, hSq3_card⟩ := shift_window_sidon hA_sid (72 * s ^ 2) (36 * s ^ 2)
      have hq3 : (A.filter (fun x ↦ 72 * s ^ 2 < x ∧ x ≤ 108 * s ^ 2)).card <
          6 * s + 6 * (Nat.sqrt s + 1) := by
        have heq : 72 * s ^ 2 + 36 * s ^ 2 = 108 * s ^ 2 := by ring
        rw [heq] at hSq3_card
        rw [← hSq3_card]
        exact capacity_36_sq (by omega) hSq3_sub hSq3_sid
      obtain ⟨Sq4, hSq4_sub, hSq4_sid, hSq4_card⟩ := shift_window_sidon hA_sid (108 * s ^ 2) (36 * s ^ 2)
      have hq4 : (A.filter (108 * s ^ 2 < ·)).card < 6 * s + 6 * (Nat.sqrt s + 1) := by
        have hf_eq : A.filter (108 * s ^ 2 < ·) =
            A.filter (fun x ↦ 108 * s ^ 2 < x ∧ x ≤ 108 * s ^ 2 + 36 * s ^ 2) := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxA, hgt⟩
            have hxhi := (Finset.mem_Icc.mp (hA_sub12 hxA)).2
            exact ⟨hxA, hgt, by nlinarith [show (12 * s) ^ 2 = 144 * s ^ 2 by ring]⟩
          · rintro ⟨hxA, hgt, _⟩
            exact ⟨hxA, hgt⟩
        rw [hf_eq, ← hSq4_card]
        exact capacity_36_sq (by omega) hSq4_sub hSq4_sid
      have hh1 : (A.filter (· ≤ 72 * s ^ 2)).card < 9 * s := by
        refine capacity_72_sq hs121 ?_
          (Set.IsSidon.subset hA_sid fun _ hx ↦ (Finset.mem_filter.mp hx).1)
        intro x hx
        obtain ⟨hxA, hxle⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA_sub12 hxA)).1, hxle⟩
      obtain ⟨Sh2, hSh2_sub, hSh2_sid, hSh2_card⟩ := shift_window_sidon hA_sid (36 * s ^ 2) (72 * s ^ 2)
      have hh2 : (A.filter (fun x ↦ 36 * s ^ 2 < x ∧ x ≤ 108 * s ^ 2)).card < 9 * s := by
        have heq : 36 * s ^ 2 + 72 * s ^ 2 = 108 * s ^ 2 := by ring
        rw [heq] at hSh2_card
        rw [← hSh2_card]
        exact capacity_72_sq hs121 hSh2_sub hSh2_sid
      obtain ⟨Sh3, hSh3_sub, hSh3_sid, hSh3_card⟩ := shift_window_sidon hA_sid (72 * s ^ 2) (72 * s ^ 2)
      have hh3 : (A.filter (72 * s ^ 2 < ·)).card < 9 * s := by
        have hf_eq : A.filter (72 * s ^ 2 < ·) =
            A.filter (fun x ↦ 72 * s ^ 2 < x ∧ x ≤ 72 * s ^ 2 + 72 * s ^ 2) := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hxA, hgt⟩
            have hxhi := (Finset.mem_Icc.mp (hA_sub12 hxA)).2
            exact ⟨hxA, hgt, by nlinarith [show (12 * s) ^ 2 = 144 * s ^ 2 by ring]⟩
          · rintro ⟨hxA, hgt, _⟩
            exact ⟨hxA, hgt⟩
        rw [hf_eq, ← hSh3_card]
        exact capacity_72_sq hs121 hSh3_sub hSh3_sid
      have hb := hK₀ s m hs121 hm_le hglob
        ⟨A, hA_sub12, hA_sid, hA_card, hq1, hq2, hq3, hq4, hh1, hh2, hh3⟩
      have hK_le : K₀ + 12 ≤ K := le_max_left _ _
      calc
        m ≤ 12 * s + K₀ := hb
        _ ≤ (t + 12) + K₀ := Nat.add_le_add_right hs_hi K₀
        _ = t + (K₀ + 12) := by ring
        _ ≤ t + K := Nat.add_le_add_left hK_le t

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R3.H2 := by
  intro h1 h2
  obtain ⟨K₁, hlo_sq⟩ := lower_squares_of_H1 h1
  obtain ⟨K₂, hhi_sq⟩ := upper_squares_of_H2 h2
  refine ⟨max K₁ (K₂ + 1), fun N ↦ ?_⟩
  have hlo := h_mono (Nat.sqrt_le' N)
  have hhi := h_mono (Nat.lt_succ_sqrt' N).le
  have hl : Nat.sqrt N ≤ Erdos30.h N + max K₁ (K₂ + 1) :=
    (hlo_sq (Nat.sqrt N)).trans (Nat.add_le_add hlo (le_max_left _ _))
  have hh : Erdos30.h N ≤ Nat.sqrt N + max K₁ (K₂ + 1) := by
    have h1' := hhi.trans (hhi_sq (Nat.sqrt N + 1))
    have h2' : K₂ + 1 ≤ max K₁ (K₂ + 1) := le_max_right _ _
    omega
  exact ⟨hh, hl⟩

end OMA.R_Erdos30_erdos_30_variants_O_one_R3_H2_R1
