module

public import LinePackings.Certificates.Map.GramVecStatement
public import LinePackings.Certificates.Map.OrientReal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# Unit vectors of `ℝ³`: the frame of three vectors, neighbours on a small circle, four vectors

Let `U`, `V`, `W` be unit vectors of `ℝ³` with the inner products `x = U·V`, `y = U·W`, `z = V·W`, and let
`κ`, `θ` be positive numbers and `η` a number with

  `κ² = 1 - x²`,  `η κ = z - x y`,  `θ² = 1 - y² - η²`.

Then the vectors `U`, `e₂ = (V - x U) / κ`, `e₃ = (W - y U - η e₂) / θ` are orthonormal (Gram–Schmidt), hence
a basis of `ℝ³`: the inner product of two vectors is the sum of the products of their coordinates
(`parseval3`). `frame_coords` states this with the coordinates `σ(A) = A·e₂` and `τ(A) = A·e₃` of a vector
`A`, which the relations

  `σ(A) κ = A·V - x A·U`,  `τ(A) θ = A·W - y A·U - η σ(A)`

determine. The test of the entries with coordinates (`LinePackings.Certificates.Map.GramVecKernel`) verifies ranges for `κ`,
`η`, `θ`, `σ`, `τ` by these relations.

Two further relations serve the other long entries. `neighbor_rel`: three unit vectors `U`, `J`, `K` that have
the inner products `α c`, `β c`, `γ c` with a unit vector `V`, for signs `α`, `β`, `γ`, satisfy

  `(1 - c²)(z - c²) = (x - c²)(y - c²) + β γ d₁ d₂`,  `d₁² = (1 - x)(1 + x - 2c²)`,  `d₂² = (1 - y)(1 + y - 2c²)`

with `x = α β U·J`, `y = α γ U·K`, `z = β γ J·K` and the determinants `d₁ = [V U J]`, `d₂ = [V U K]`; it is the
product formula for two determinants. `negquad_rel`: four unit vectors that form a quadrilateral with the sides
`± c` and a negative product of the four signs have diagonals `x`, `y` with `(1 - x²)(1 - y²) = 4c²(1 - c²)`;
it is the vanishing of the Gram determinant of four vectors of `ℝ³` (`gram4_zero`).
-/

public section

namespace LinePackings.Certificates.Map

theorem dot3_comm (a b : Fin 3 → ℝ) : dot3 a b = dot3 b a := by unfold dot3; ring

/-- The Gram determinant of three vectors of `ℝ³` is a square. -/
theorem gram3_nonneg (U V W : Fin 3 → ℝ) :
    0 ≤ dot3 U U * dot3 V V * dot3 W W + 2 * dot3 U V * dot3 U W * dot3 V W
      - dot3 U U * dot3 V W ^ 2 - dot3 V V * dot3 U W ^ 2 - dot3 W W * dot3 U V ^ 2 := by
  have e : dot3 U U * dot3 V V * dot3 W W + 2 * dot3 U V * dot3 U W * dot3 V W
      - dot3 U U * dot3 V W ^ 2 - dot3 V V * dot3 U W ^ 2 - dot3 W W * dot3 U V ^ 2
      = (U 0 * (V 1 * W 2 - V 2 * W 1) - U 1 * (V 0 * W 2 - V 2 * W 0) + U 2 * (V 0 * W 1 - V 1 * W 0)) ^ 2 := by
    unfold dot3; ring
  rw [e]; positivity

/-- Three orthonormal vectors of `ℝ³` are a basis: the inner product of two vectors is the sum of the products
of their coordinates. -/
theorem parseval3 {e1 e2 e3 : Fin 3 → ℝ} (h11 : dot3 e1 e1 = 1) (h22 : dot3 e2 e2 = 1) (h33 : dot3 e3 e3 = 1)
    (h12 : dot3 e1 e2 = 0) (h13 : dot3 e1 e3 = 0) (h23 : dot3 e2 e3 = 0) (a b : Fin 3 → ℝ) :
    dot3 a b = dot3 a e1 * dot3 b e1 + dot3 a e2 * dot3 b e2 + dot3 a e3 * dot3 b e3 := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e1, e2, e3]
  have h21 : dot3 e2 e1 = 0 := by rw [dot3_comm]; exact h12
  have h31 : dot3 e3 e1 = 0 := by rw [dot3_comm]; exact h13
  have h32 : dot3 e3 e2 = 0 := by rw [dot3_comm]; exact h23
  unfold dot3 at h11 h22 h33 h12 h13 h23 h21 h31 h32
  have h : E * E.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have h' : E.transpose * E = 1 := mul_eq_one_comm.mp h
  have key : ∀ i j : Fin 3, e1 i * e1 j + e2 i * e2 j + e3 i * e3 j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun h' i) j
    simpa [E, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  have k00 := key 0 0
  have k01 := key 0 1
  have k02 := key 0 2
  have k10 := key 1 0
  have k11 := key 1 1
  have k12 := key 1 2
  have k20 := key 2 0
  have k21 := key 2 1
  have k22 := key 2 2
  simp at k00 k01 k02 k10 k11 k12 k20 k21 k22
  unfold dot3
  linear_combination (-(a 0 * b 0)) * k00 - (a 0 * b 1) * k01 - (a 0 * b 2) * k02 - (a 1 * b 0) * k10
    - (a 1 * b 1) * k11 - (a 1 * b 2) * k12 - (a 2 * b 0) * k20 - (a 2 * b 1) * k21 - (a 2 * b 2) * k22

/-- **The coordinates in the frame of three unit vectors.** -/
theorem frame_coords {U V W : Fin 3 → ℝ} (hU : dot3 U U = 1) (hV : dot3 V V = 1) (hW : dot3 W W = 1)
    {κ η θ : ℝ} (hκ : 0 < κ) (hκ2 : κ ^ 2 = 1 - dot3 U V ^ 2)
    (hη : η * κ = dot3 V W - dot3 U V * dot3 U W) (hθ : 0 < θ) (hθ2 : θ ^ 2 = 1 - dot3 U W ^ 2 - η ^ 2) :
    ∃ σ τ : (Fin 3 → ℝ) → ℝ,
      (∀ A, σ A * κ = dot3 A V - dot3 U V * dot3 A U) ∧
      (∀ A, τ A * θ = dot3 A W - dot3 U W * dot3 A U - η * σ A) ∧
      (∀ A B, dot3 A B = dot3 A U * dot3 B U + σ A * σ B + τ A * τ B) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hθ0 : θ ≠ 0 := hθ.ne'
  let e2 : Fin 3 → ℝ := fun k => (V k - dot3 U V * U k) / κ
  let e3 : Fin 3 → ℝ := fun k => (W k - dot3 U W * U k - η * e2 k) / θ
  have s2 : ∀ A, dot3 A e2 * κ = dot3 A V - dot3 U V * dot3 A U := by
    intro A
    have e : dot3 A e2 = (dot3 A V - dot3 U V * dot3 A U) / κ := by
      simp only [dot3, e2]; ring
    rw [e, div_mul_cancel₀ _ hκ0]
  have s3 : ∀ A, dot3 A e3 * θ = dot3 A W - dot3 U W * dot3 A U - η * dot3 A e2 := by
    intro A
    have e : dot3 A e3 = (dot3 A W - dot3 U W * dot3 A U - η * dot3 A e2) / θ := by
      simp only [dot3, e3]; ring
    rw [e, div_mul_cancel₀ _ hθ0]
  refine ⟨fun A => dot3 A e2, fun A => dot3 A e3, s2, s3, ?_⟩
  -- the three vectors are orthonormal
  have o12 : dot3 U e2 = 0 := by
    have h := s2 U
    rw [hU] at h
    exact (mul_eq_zero.mp (by rw [h]; ring)).resolve_right hκ0
  have v2 : dot3 V e2 = κ := by
    have h := s2 V
    rw [hV, dot3_comm V U] at h
    exact mul_right_cancel₀ hκ0 (by rw [h]; linear_combination -hκ2)
  have o22 : dot3 e2 e2 = 1 := by
    have h := s2 e2
    rw [dot3_comm e2 V, v2, dot3_comm e2 U, o12] at h
    exact mul_right_cancel₀ hκ0 (by rw [h]; ring)
  have w2 : dot3 W e2 = η := by
    have h := s2 W
    rw [dot3_comm W V, dot3_comm W U] at h
    exact mul_right_cancel₀ hκ0 (by rw [h, hη])
  have o13 : dot3 U e3 = 0 := by
    have h := s3 U
    rw [hU, o12] at h
    exact (mul_eq_zero.mp (by rw [h]; ring)).resolve_right hθ0
  have o23 : dot3 e2 e3 = 0 := by
    have h := s3 e2
    rw [dot3_comm e2 W, w2, dot3_comm e2 U, o12, o22] at h
    exact (mul_eq_zero.mp (by rw [h]; ring)).resolve_right hθ0
  have w3 : dot3 W e3 = θ := by
    have h := s3 W
    rw [hW, dot3_comm W U, w2] at h
    exact mul_right_cancel₀ hθ0 (by rw [h]; linear_combination -hθ2)
  have o33 : dot3 e3 e3 = 1 := by
    have h := s3 e3
    rw [dot3_comm e3 W, w3, dot3_comm e3 U, o13, dot3_comm e3 e2, o23] at h
    exact mul_right_cancel₀ hθ0 (by rw [h]; ring)
  exact parseval3 hU o22 o33 o12 o13 o23

/-! ## Three neighbours of a vertex -/

/-- The square of the determinant of three vectors is their Gram determinant. -/
theorem det3_sq (A B C : Fin 3 → ℝ) :
    det3 A B C ^ 2 = dot3 A A * dot3 B B * dot3 C C + 2 * dot3 A B * dot3 A C * dot3 B C
      - dot3 A A * dot3 B C ^ 2 - dot3 B B * dot3 A C ^ 2 - dot3 C C * dot3 A B ^ 2 := by
  unfold dot3 det3; ring

/-- The product of the determinants of `(A, B, C)` and `(A, B, D)` is the determinant of the inner products of
the first three vectors with the second three. -/
theorem det3_mul (A B C D : Fin 3 → ℝ) :
    det3 A B C * det3 A B D
      = dot3 A A * (dot3 B B * dot3 C D - dot3 B D * dot3 B C)
        - dot3 A B * (dot3 A B * dot3 C D - dot3 B D * dot3 A C)
        + dot3 A D * (dot3 A B * dot3 B C - dot3 B B * dot3 A C) := by
  unfold dot3 det3; ring

/-- The product of the determinants of `(U, V, W)` and `(U, V, A)`, by the numbers of the frame of `U`, `V`, `W`
and the third coordinate of `A`: the third coordinate has the sign of this product. -/
theorem tau_det {U V W A : Fin 3 → ℝ} (hU : dot3 U U = 1) (hV : dot3 V V = 1) {κ η θ σA τA : ℝ}
    (hκ2 : κ ^ 2 = 1 - dot3 U V ^ 2) (hη : η * κ = dot3 V W - dot3 U V * dot3 U W)
    (hσ : σA * κ = dot3 A V - dot3 U V * dot3 A U) (hτ : τA * θ = dot3 A W - dot3 U W * dot3 A U - η * σA) :
    det3 U V W * det3 U V A = κ ^ 2 * (θ * τA) := by
  have e := det3_mul U V W A
  rw [hU, hV, dot3_comm W A, dot3_comm V A, dot3_comm U A] at e
  rw [e]
  linear_combination (-(κ ^ 2)) * hτ - (dot3 A W - dot3 U W * dot3 A U) * hκ2 + (σA * κ) * hη
    + (dot3 V W - dot3 U V * dot3 U W) * hσ

/-- **Three unit vectors with the inner products `± c` with a fourth one.** -/
theorem neighbor_rel {V U J K : Fin 3 → ℝ} (hV : dot3 V V = 1) (hU : dot3 U U = 1) (hJ : dot3 J J = 1)
    (hK : dot3 K K = 1) {c α β γ : ℝ} (hα : α * α = 1) (hβ : β * β = 1) (hγ : γ * γ = 1)
    (hu : dot3 V U = α * c) (hj : dot3 V J = β * c) (hk : dot3 V K = γ * c) :
    (α * β * det3 V U J) ^ 2 = (1 - α * β * dot3 U J) * (1 + α * β * dot3 U J - 2 * c ^ 2) ∧
    (α * γ * det3 V U K) ^ 2 = (1 - α * γ * dot3 U K) * (1 + α * γ * dot3 U K - 2 * c ^ 2) ∧
    (1 - c ^ 2) * (β * γ * dot3 J K - c ^ 2)
      = (α * β * dot3 U J - c ^ 2) * (α * γ * dot3 U K - c ^ 2) + β * γ * (det3 V U J * det3 V U K) := by
  have e1 := det3_sq V U J
  have e2 := det3_sq V U K
  have e3 := det3_mul V U J K
  rw [hV, hU, hJ, hu, hj] at e1
  rw [hV, hU, hK, hu, hk] at e2
  rw [hV, hU, hu, hj, hk] at e3
  rcases mul_self_eq_one_iff.mp hα with rfl | rfl <;> rcases mul_self_eq_one_iff.mp hβ with rfl | rfl <;>
    rcases mul_self_eq_one_iff.mp hγ with rfl | rfl <;>
    exact ⟨by linear_combination e1, by linear_combination e2,
      by first | linear_combination (-1 : ℝ) * e3 | linear_combination e3⟩

/-! ## Four vectors -/

/-- The Gram determinant of four vectors of `ℝ³` vanishes. -/
theorem gram4_zero (U V W T : Fin 3 → ℝ) :
    dot3 U U * dot3 V V * dot3 W W * dot3 T T
      - dot3 U U * dot3 V V * dot3 W T ^ 2 - dot3 U U * dot3 W W * dot3 V T ^ 2
      - dot3 U U * dot3 T T * dot3 V W ^ 2 - dot3 V V * dot3 W W * dot3 U T ^ 2
      - dot3 V V * dot3 T T * dot3 U W ^ 2 - dot3 W W * dot3 T T * dot3 U V ^ 2
      + dot3 U V ^ 2 * dot3 W T ^ 2 + dot3 U W ^ 2 * dot3 V T ^ 2 + dot3 U T ^ 2 * dot3 V W ^ 2
      + 2 * (dot3 U U * dot3 V W * dot3 V T * dot3 W T + dot3 V V * dot3 U W * dot3 U T * dot3 W T
        + dot3 W W * dot3 U V * dot3 U T * dot3 V T + dot3 T T * dot3 U V * dot3 U W * dot3 V W)
      - 2 * (dot3 U V * dot3 U W * dot3 V T * dot3 W T + dot3 U V * dot3 U T * dot3 V W * dot3 W T
        + dot3 U W * dot3 U T * dot3 V W * dot3 V T) = 0 := by
  unfold dot3; ring

/-- **The diagonals of a negative quadrilateral.** The vector `V` has the inner products `α c` and `β c` with
`U` and `W`, and `T` has the inner products `α φ c` and `-β φ c` with them, for signs `α`, `β`, `φ`. -/
theorem negquad_rel {U V W T : Fin 3 → ℝ} (hU : dot3 U U = 1) (hV : dot3 V V = 1) (hW : dot3 W W = 1)
    (hT : dot3 T T = 1) {c α β φ : ℝ} (hα : α * α = 1) (hβ : β * β = 1) (hφ : φ * φ = 1)
    (h1 : dot3 V U = α * c) (h2 : dot3 V W = β * c) (h3 : dot3 T U = α * φ * c)
    (h4 : dot3 T W = -(β * φ) * c) :
    (1 - dot3 U W ^ 2) * (1 - dot3 V T ^ 2) = 4 * c ^ 2 * (1 - c ^ 2) := by
  have g := gram4_zero U V W T
  rw [hU, hV, hW, hT, dot3_comm U V, h1, dot3_comm U T, h3, dot3_comm W T, h4, h2] at g
  rcases mul_self_eq_one_iff.mp hα with rfl | rfl <;> rcases mul_self_eq_one_iff.mp hβ with rfl | rfl <;>
    rcases mul_self_eq_one_iff.mp hφ with rfl | rfl <;> linear_combination g

end LinePackings.Certificates.Map
