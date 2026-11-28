module

public import LinePackings.Geometry.Topology.ArcVariations
import LinePackings.Geometry.Gram.GramMinors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual tangents of short spherical arcs

Orthogonal projection gives a nonzero outgoing tangent and an interior unit
tangent whose small movements stay on the actual arc. In dimension three,
unit tangents perpendicular to the same two independent unit vectors agree
up to sign. The dimension-specific statement uses a vanishing four-vector
Gram determinant, not an assumption about a chosen coordinate frame.
-/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem inner_tangentProjection {d : ℕ} {x y : Space d} (hx : ‖x‖ = 1) :
    inner ℝ x (y-inner ℝ x y • x) = 0 := by
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hx, one_pow, mul_one, sub_self]

theorem norm_sq_tangentProjection {d : ℕ} {x y : Space d}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖y-inner ℝ x y • x‖^2 = 1-(inner ℝ x y)^2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx, hy, mul_one,
    real_inner_smul_right, real_inner_comm y x, sq_abs]
  ring

theorem tangentProjection_ne_zero {d : ℕ} {x y : Space d}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hlo : -1 < inner ℝ x y) (hhi : inner ℝ x y < 1) :
    y-inner ℝ x y • x ≠ 0 := by
  have hn := norm_sq_tangentProjection hx hy
  have hp := mul_pos (by linarith : 0 < 1+inner ℝ x y) (sub_pos.mpr hhi)
  intro hzero
  rw [hzero, norm_zero] at hn
  nlinarith only [hn, hp]

theorem eventually_tangentProjection_mem_arc {d : ℕ} {p q : Space d}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < inner ℝ p q) (hhi : inner ℝ p q < 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      tangentMotion p (NormedSpace.normalize (q-inner ℝ p q • p)) t ∈
        sphericalSegment p q := by
  let z := q-inner ℝ p q • p
  have hunit : ‖NormedSpace.normalize z‖ = 1 :=
    NormedSpace.norm_normalize (tangentProjection_ne_zero hp hq hlo hhi)
  have hperp : inner ℝ p (NormedSpace.normalize z) = 0 := by
    simp only [NormedSpace.normalize, real_inner_smul_right, z,
      inner_tangentProjection hp, mul_zero]
  apply eventually_tangentMotion_mem_arc_endpoint
    (α := -‖z‖⁻¹*inner ℝ p q) (β := ‖z‖⁻¹) hp hunit hperp (by positivity)
  dsimp only [NormedSpace.normalize, z]
  module

/-- An interior point has a genuine unit great-circle tangent, with a
two-sided neighborhood of its motion contained in the same short arc. -/
theorem exists_unit_tangent_in_arc {d : ℕ} {p q x : Space d}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hlo : -1 < inner ℝ p q) (hhi : inner ℝ p q < 1)
    (hx : x ∈ sphericalSegment p q) (hxp : x ≠ p) (hxq : x ≠ q) :
    ∃ u : Space d, ‖u‖ = 1 ∧ inner ℝ x u = 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), tangentMotion x u t ∈ sphericalSegment p q := by
  obtain ⟨a, b, ha, hb, hrep⟩ := sphericalSegment_positive_coefficients hp hq hx hxp hxq
  let z := q-inner ℝ x q • x
  have hxnorm : ‖x‖ = 1 := hx.1
  have hin : inner ℝ x q = a*inner ℝ p q+b := by
    rw [hrep, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hq, one_pow, mul_one]
  have hn := norm_sq_smul_add_of_unit hp hq a b
  rw [← hrep, hxnorm, one_pow] at hn
  have hzsq : ‖z‖^2 = 1-(a*inner ℝ p q+b)^2 := by
    change ‖q-inner ℝ x q • x‖^2 = 1-(a*inner ℝ p q+b)^2
    rw [norm_sq_tangentProjection hxnorm hq, hin]
  have hpq : 0 < 1-(inner ℝ p q)^2 := by
    have ht := mul_pos (by linarith : 0 < 1+inner ℝ p q) (sub_pos.mpr hhi)
    nlinarith only [ht]
  have hprod := mul_pos (sq_pos_of_pos ha) hpq
  have hzpos : 0 < ‖z‖^2 := by nlinarith only [hn, hzsq, hprod]
  have hz : z ≠ 0 := by intro hzero; simp only [hzero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lt_self_iff_false] at hzpos
  have hunit : ‖NormedSpace.normalize z‖ = 1 := NormedSpace.norm_normalize hz
  have hperp : inner ℝ x (NormedSpace.normalize z) = 0 := by
    simp only [NormedSpace.normalize, real_inner_smul_right, z,
      inner_tangentProjection hxnorm, mul_zero]
  refine ⟨NormedSpace.normalize z, hunit, hperp, ?_⟩
  apply eventually_tangentMotion_mem_arc_of_coefficients
    (α := -‖z‖⁻¹*inner ℝ x q*a) (β := ‖z‖⁻¹*(1-inner ℝ x q*b))
    hxnorm hunit hperp ha hb hrep
  dsimp only [NormedSpace.normalize, z]
  rw [hrep]
  module

/-- This alignment fact is specific to three dimensions. -/
theorem common_unit_tangents_eq_or_neg {x y u v : Space 3}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hlo : -1 < inner ℝ x y) (hhi : inner ℝ x y < 1)
    (hxu : inner ℝ x u = 0) (hxv : inner ℝ x v = 0)
    (hyu : inner ℝ y u = 0) (hyv : inner ℝ y v = 0) :
    u = v ∨ u = -v := by
  let Z : Fin 4 → Space 3 := ![x,y,u,v]
  have hux : inner ℝ u x = 0 := (real_inner_comm _ _).trans hxu
  have hvx : inner ℝ v x = 0 := (real_inner_comm _ _).trans hxv
  have huy : inner ℝ u y = 0 := (real_inner_comm _ _).trans hyu
  have hvy : inner ℝ v y = 0 := (real_inner_comm _ _).trans hyv
  have hmatrix : Matrix.of (fun i j => inner ℝ (Z i) (Z j)) =
      !![1,inner ℝ x y,0,0; inner ℝ x y,1,0,0;
         0,0,1,inner ℝ u v; 0,0,inner ℝ u v,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Z, real_inner_self_eq_norm_sq, hx, hy, hu, hv,
        hxu, hxv, hyu, hyv, hux, hvx, huy, hvy] <;> exact real_inner_comm _ _
  have hdet := mixed_inner_det_eq_zero (by decide : 3 < 4) Z Z
  rw [hmatrix] at hdet
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.det_unique, Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.succAbove] at hdet
  have hprod : (1-(inner ℝ x y)^2)*(1-(inner ℝ u v)^2) = 0 := by
    nlinarith only [hdet]
  have hxy : 0 < 1-(inner ℝ x y)^2 := by
    have ht := mul_pos (by linarith : 0 < 1+inner ℝ x y) (sub_pos.mpr hhi)
    nlinarith only [ht]
  have hs : (inner ℝ u v)^2 = 1 := by
    have hzero := (mul_eq_zero.mp hprod).resolve_left hxy.ne'
    linarith only [hzero]
  rcases sq_eq_one_iff.mp hs with h | h
  · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one hu hv).mp h)
  · exact Or.inr ((inner_eq_neg_one_iff_of_norm_eq_one hu hv).mp h)

end LinePackings
