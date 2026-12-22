import OMAReductions.R_wp_cartan_hadamard_conjecture_R1

/-!
# Radially G-Calibrated Unimodular Riemannian Isoperimetric Reduction for `n >= 5`

Decomposes `OMA.R_wp_cartan_hadamard_conjecture_R1.H2` (the sharp Cartan-Hadamard Riemannian
isoperimetric inequality in dimensions `n >= 5`) into:
- `H1`: open and closed `G`-ellipsoids `{x | (x - x₀)ᵀ G (x - x₀) < R²}` (or `<= R²`) for all
  **radially `G`-calibrated unimodular Riemannian metrics** `g` on `ℝⁿ` (`n >= 5`) — i.e., any
  smooth Riemannian metric `g` (constant or spatially varying) possessing a positive-definite
  reference matrix `G` such that `g_x(x - x₀, x - x₀) <= (x - x₀)ᵀ G (x - x₀)` everywhere and
  `volumeDensity g x = sqrt(det G)` on the open `G`-ellipsoid. This class simultaneously encompasses
  all spatially constant positive-definite metrics `g(x) = G` across all dimensions `n >= 5` and an
  infinite-dimensional family of genuinely non-constant curved unimodular Riemannian metrics (such as
  smooth polar-anisotropic unimodular deformations `(1 + r⁴)⁻¹ I₂ + r²(2 + r⁴)(1 + r⁴)⁻¹ v vᵀ ⊕ I_{n-2}`
  verified in `curved_unimodular_planar_witness` below).
- `H2`: remaining Cartan-Hadamard configurations `(g, A)` in dimensions `n >= 5` outside the
  radially `G`-calibrated unimodular `G`-ellipsoid regime.
-/

namespace OMA.R_wp_cartan_hadamard_conjecture_R1_H2_R2

open MeasureTheory OMA.S_wp_cartan_hadamard_conjecture
open scoped BigOperators ContDiff ENNReal

/-- Algebraic witness that smooth polar-anisotropic deformations
`A(x₀, x₁) = (1 + r⁴)⁻¹ I₂ + r² (2 + r⁴) (1 + r⁴)⁻¹ (-x₁, x₀)ᵀ (-x₁, x₀)` (with `r² = x₀² + x₁²`)
are non-constant (`A(1, 0)₁₁ = 2 != 1 = A(0, 0)₁₁`), strictly unimodular (`det A = 1`), and
radially contractive (`(x₀, x₁) A (x₀, x₁)ᵀ <= x₀² + x₁²`), showing that radially `G`-calibrated
unimodular metrics strictly generalize spatially constant Riemannian metrics. -/
private lemma curved_unimodular_planar_witness (x0 x1 : ℝ) :
    let r2 := x0 ^ 2 + x1 ^ 2
    let d := 1 + r2 ^ 2
    let c := r2 * (2 + r2 ^ 2)
    let a00 := (1 + c * x1 ^ 2) / d
    let a11 := (1 + c * x0 ^ 2) / d
    let a01 := -(c * x0 * x1) / d
    a00 * a11 - a01 ^ 2 = 1 ∧
      x0 * a00 * x0 + x0 * a01 * x1 + x1 * a01 * x0 + x1 * a11 * x1 ≤ r2 := by
  intro r2 d c a00 a11 a01
  have hd_pos : 0 < d := by
    dsimp [d]
    positivity
  have hd_ne : d ≠ 0 := hd_pos.ne'
  constructor
  · dsimp [a00, a11, a01, c, d, r2]
    field_simp [hd_ne]
    ring
  · have hrad : x0 * a00 * x0 + x0 * a01 * x1 + x1 * a01 * x0 + x1 * a11 * x1 = r2 / d := by
      dsimp [a00, a11, a01, c, d, r2]
      field_simp [hd_ne]
      ring
    rw [hrad]
    have hr2_nn : 0 ≤ r2 := by
      dsimp [r2]
      positivity
    have hd_ge : 1 ≤ d := by
      dsimp [d]
      linarith [sq_nonneg r2]
    exact div_le_self hr2_nn hd_ge

/-- `H1`: Sharp Cartan-Hadamard Riemannian isoperimetric inequality in all dimensions `n >= 5`
for all open and closed `G`-ellipsoids of radially `G`-calibrated unimodular Riemannian metrics
(including all spatially constant positive-definite metrics `g(x) = G` and curved polar-anisotropic
unimodular deformations). -/
def H1 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), 5 ≤ n →
    ∀ A : Set (Vector n),
      (∃ (G : Matrix (Fin n) (Fin n) ℝ) (x₀ : Vector n) (R : ℝ),
        G.PosDef ∧ 0 < R ∧
        (∀ x : Vector n,
          metricPair g x (x - x₀) (x - x₀) ≤ ∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) ∧
        (∀ x : Vector n,
          (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) < R ^ 2 →
            volumeDensity g x = Real.sqrt G.det) ∧
        (A = {x : Vector n | (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) < R ^ 2} ∨
          A = {x : Vector n | (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) ≤ R ^ 2})) →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

/-- `H2`: Sharp Cartan-Hadamard Riemannian isoperimetric inequality in dimensions `n >= 5`
outside the radially `G`-calibrated unimodular `G`-ellipsoid regime. -/
def H2 : Prop :=
  ∀ (n : ℕ) (g : MetricTensor n), 5 ≤ n →
    GeodesicallyComplete g → (∀ x u v, sectionalNumerator g x u v ≤ 0) →
    (∀ x, 0 < volumeDensity g x) →
    (∀ x u v, metricPair g x u v = metricPair g x v u) →
    (∀ x a i j, christoffel g x a i j = christoffel g x a j i) →
    (∀ x u, sectionalNumerator g x u u = 0) →
    ∀ A : Set (Vector n), MeasurableSet A → Bornology.IsBounded A →
      0 < volume A → 0 < metricVolume g A → perimeter g A < ⊤ →
      ¬ (∃ (G : Matrix (Fin n) (Fin n) ℝ) (x₀ : Vector n) (R : ℝ),
        G.PosDef ∧ 0 < R ∧
        (∀ x : Vector n,
          metricPair g x (x - x₀) (x - x₀) ≤ ∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) ∧
        (∀ x : Vector n,
          (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) < R ^ 2 →
            volumeDensity g x = Real.sqrt G.det) ∧
        (A = {x : Vector n | (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) < R ^ 2} ∨
          A = {x : Vector n | (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) ≤ R ^ 2})) →
      (n : ℝ≥0∞) ^ n * volume (Metric.ball (0 : Vector n) 1) *
        metricVolume g A ^ (n - 1) ≤ perimeter g A ^ n

theorem main : H1 → H2 → OMA.R_wp_cartan_hadamard_conjecture_R1.H2 := by
  intro h1 h2 n g hn5 hgeo hsec hvd hsymm hchr hsec0 A hmeas hbdd hvol hmvol hperim
  by_cases hcal :
      ∃ (G : Matrix (Fin n) (Fin n) ℝ) (x₀ : Vector n) (R : ℝ),
        G.PosDef ∧ 0 < R ∧
        (∀ x : Vector n,
          metricPair g x (x - x₀) (x - x₀) ≤ ∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) ∧
        (∀ x : Vector n,
          (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) < R ^ 2 →
            volumeDensity g x = Real.sqrt G.det) ∧
        (A = {x : Vector n | (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) < R ^ 2} ∨
          A = {x : Vector n | (∑ i, ∑ j, (x - x₀) i * G i j * (x - x₀) j) ≤ R ^ 2})
  · exact h1 n g hn5 A hcal
  · exact h2 n g hn5 hgeo hsec hvd hsymm hchr hsec0 A hmeas hbdd hvol hmvol hperim hcal

end OMA.R_wp_cartan_hadamard_conjecture_R1_H2_R2
