import OMAStatements.S_mo_462822
import Mathlib.Tactic.Ring

namespace HeisenbergWitness

structure H where
  x : ℤ
  y : ℤ
  z : ℤ

theorem equal_coords {g h : H} (hx : g.x = h.x) (hy : g.y = h.y) (hz : g.z = h.z) : g = h := by
  cases g
  cases h
  congr

def product (g h : H) : H :=
  ⟨g.x + h.x, g.y + h.y, g.z + h.z + g.x * h.y⟩

def inverse (g : H) : H := ⟨-g.x, -g.y, g.x * g.y - g.z⟩

instance : Group H where
  one := ⟨0, 0, 0⟩
  mul := product
  inv := inverse
  mul_assoc g h k := by
    change product (product g h) k = product g (product h k)
    apply equal_coords <;> simp only [product] <;> ring
  one_mul g := by
    change product ⟨0, 0, 0⟩ g = g
    apply equal_coords <;> simp [product]
  mul_one g := by
    change product g ⟨0, 0, 0⟩ = g
    apply equal_coords <;> simp [product]
  inv_mul_cancel g := by
    change product (inverse g) g = ⟨0, 0, 0⟩
    apply equal_coords <;> simp [product, inverse]

@[simp] theorem mul_x (g h : H) : (g * h).x = g.x + h.x := rfl
@[simp] theorem mul_y (g h : H) : (g * h).y = g.y + h.y := rfl
@[simp] theorem mul_z (g h : H) : (g * h).z = g.z + h.z + g.x * h.y := rfl
@[simp] theorem inv_x (g : H) : g⁻¹.x = -g.x := rfl
@[simp] theorem inv_y (g : H) : g⁻¹.y = -g.y := rfl
@[simp] theorem inv_z (g : H) : g⁻¹.z = g.x * g.y - g.z := rfl

def axis (t : ℤ) : H := ⟨0, 0, t⟩

theorem central (t : ℤ) : axis t ∈ Subgroup.center H := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply equal_coords <;> simp [axis, add_comm]

theorem nilpotent : Group.IsNilpotent H := by
  refine ⟨2, eq_top_iff.mpr ?_⟩
  intro g _
  apply (Subgroup.mem_upperCentralSeries_succ_iff (n := 1)).mpr
  intro h
  rw [Subgroup.upperCentralSeries_one]
  convert central (g.x * h.y - h.x * g.y) using 1
  apply equal_coords <;> simp [commutatorElement_def, axis] <;> ring

def flip : H ≃* H where
  toFun g := ⟨-g.x, -g.y, g.z⟩
  invFun g := ⟨-g.x, -g.y, g.z⟩
  left_inv g := by apply equal_coords <;> simp
  right_inv g := by apply equal_coords <;> simp
  map_mul' g h := by apply equal_coords <;> simp <;> ring


theorem axis_image (t : ℤ) : Abelianization.of (axis t) = 1 := by
  let u : H := ⟨t, 0, 0⟩
  let v : H := ⟨0, 1, 0⟩
  have h : axis t = (u * v * u⁻¹) * v⁻¹ := by
    apply equal_coords <;> simp [axis, u, v]
  rw [h]
  simp

theorem abelianization_condition (g : H) :
    ∃ n : ℕ, 0 < n ∧ ∃ h : H,
      Abelianization.of (g ^ n) = Abelianization.of (flip h * h⁻¹) := by
  refine ⟨2, by decide, g⁻¹, ?_⟩
  rw [inv_inv]
  have h : g ^ 2 = (flip g⁻¹ * g) * axis (2 * g.z - g.x * g.y) := by
    apply equal_coords <;> simp [pow_two, flip, axis] <;> ring
  rw [h, map_mul, axis_image, mul_one]

theorem fixes_center (w : H) (hw : w ∈ Subgroup.center H) : flip w = w := by
  have h₁ := congrArg H.z (Subgroup.mem_center_iff.mp hw (⟨0, 1, 0⟩ : H))
  have h₂ := congrArg H.z (Subgroup.mem_center_iff.mp hw (⟨1, 0, 0⟩ : H))
  simp at h₁ h₂
  apply equal_coords <;> simp [flip, h₁, h₂]

theorem axis_pow (n : ℕ) : axis 1 ^ n = axis (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply equal_coords <;> simp [axis]

end HeisenbergWitness

open HeisenbergWitness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462822.main) := by
  intro claim
  obtain ⟨n, hn, w, hw, h⟩ :=
    claim H nilpotent flip abelianization_condition (axis 1) (central 1)
  rw [axis_pow, fixes_center w hw, mul_inv_cancel] at h
  have hz := congrArg H.z h
  change (n : ℤ) = 0 at hz
  omega
