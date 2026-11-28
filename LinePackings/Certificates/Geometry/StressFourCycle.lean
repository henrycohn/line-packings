module

public import LinePackings.Geometry.Contact.NegativeContactCycles
public import LinePackings.Geometry.Circles.TwoCircleReconstruction
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The stress on the exceptional negative four-cycle

Order and orient the cycle so its first three edges are positive and the
closing edge is negative. At squared coherence one half its stress form
is the sum of two squared residuals. On tangent velocities it vanishes
exactly on the restrictions of a common infinitesimal rotation.
-/

@[expose] public section

namespace LinePackings

open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form of the signed cycle with unit edge weights,
multiplied by the coherence at the exceptional value. -/
noncomputable def negativeFourStressForm (c : ℝ) (u : Fin 4 → E) : ℝ :=
  ‖u 0‖^2 + ‖u 1‖^2 + ‖u 2‖^2 + ‖u 3‖^2 -
    2*c*(inner ℝ (u 1) (u 0) + inner ℝ (u 1) (u 2) +
      inner ℝ (u 3) (u 2) - inner ℝ (u 3) (u 0))

theorem negativeFourStressForm_eq_residuals {c : ℝ} (hc : c^2 = 1/2) (u : Fin 4 → E) :
    negativeFourStressForm c u = ‖u 1 - c • (u 0 + u 2)‖^2 + ‖u 3 - c • (u 2 - u 0)‖^2 := by
  simp only [negativeFourStressForm,norm_sub_sq_real,norm_add_sq_real,norm_smul,
    real_inner_smul_right,inner_add_right,inner_sub_right,mul_pow,Real.norm_eq_abs,sq_abs,hc,
    real_inner_comm (u 2) (u 0)]
  ring

theorem negativeFourStressForm_nonneg {c : ℝ} (hc : c^2 = 1/2) (u : Fin 4 → E) :
    0 ≤ negativeFourStressForm c u := by
  rw [negativeFourStressForm_eq_residuals hc]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem negativeFourStressForm_eq_zero_iff {c : ℝ} (hc : c^2 = 1/2) (u : Fin 4 → E) :
    negativeFourStressForm c u = 0 ↔ u 1 = c • (u 0 + u 2) ∧ u 3 = c • (u 2 - u 0) := by
  rw [negativeFourStressForm_eq_residuals hc,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]

/-- The contact equations alone give the two diagonal positions and the
orthogonality of the remaining two. -/
theorem negative_four_cycle_frame {c : ℝ} (hc : c^2 = 1/2) (x : Fin 4 → E)
    (hu : ∀ i, ‖x i‖ = 1)
    (h01 : inner ℝ (x 1) (x 0) = c) (h12 : inner ℝ (x 1) (x 2) = c)
    (h23 : inner ℝ (x 3) (x 2) = c) (h30 : inner ℝ (x 3) (x 0) = -c) :
    x 1 = c • (x 0 + x 2) ∧ x 3 = c • (x 2 - x 0) ∧ inner ℝ (x 0) (x 2) = 0 := by
  have h : negativeFourStressForm c x = 0 := by
    simp only [negativeFourStressForm,hu,one_pow,h01,h12,h23,h30]
    nlinarith only [hc]
  obtain ⟨h1,h3⟩ := (negativeFourStressForm_eq_zero_iff hc x).mp h
  have hn := congrArg (fun z : E => ‖z‖^2) h1
  simp only [hu,one_pow,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hc,norm_add_sq_real] at hn
  exact ⟨h1,h3,by linarith only [hn]⟩

private noncomputable def skewPair (a b : E) : E →ₗ[ℝ] E :=
  (innerₗ E a).smulRight b - (innerₗ E b).smulRight a

private theorem skewPair_apply (a b z : E) :
    skewPair a b z = inner ℝ a z • b - inner ℝ b z • a := rfl

private theorem skewPair_skew (a b y z : E) :
    inner ℝ (skewPair a b y) z + inner ℝ y (skewPair a b z) = 0 := by
  simp only [skewPair_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm y b,real_inner_comm y a]
  ring

/-- Equality in the exceptional stress form on tangent velocities is exactly
one infinitesimal rotation on the four lines, including its normal component. -/
theorem negativeFourStressForm_eq_zero_iff_rotation {c : ℝ} (hc : c^2 = 1/2) (x u : Fin 4 → E)
    (hu : ∀ i, ‖x i‖ = 1)
    (h01 : inner ℝ (x 1) (x 0) = c) (h12 : inner ℝ (x 1) (x 2) = c)
    (h23 : inner ℝ (x 3) (x 2) = c) (h30 : inner ℝ (x 3) (x 0) = -c)
    (ht : ∀ i, inner ℝ (x i) (u i) = 0) :
    negativeFourStressForm c u = 0 ↔
      ∃ B : E →ₗ[ℝ] E, (∀ y z, inner ℝ (B y) z + inner ℝ y (B z) = 0) ∧
        ∀ i, B (x i) = u i := by
  obtain ⟨hx₁,hx₃,hperp⟩ := negative_four_cycle_frame hc x hu h01 h12 h23 h30
  rw [negativeFourStressForm_eq_zero_iff hc]
  constructor
  · rintro ⟨hv₁,hv₃⟩
    have hc0 : c ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
    have hcross := ht 1
    rw [hx₁,hv₁,real_inner_smul_left,real_inner_smul_right] at hcross
    have hsym := (mul_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hc0)).resolve_left hc0
    simp only [inner_add_left,inner_add_right,ht,add_zero,zero_add] at hsym
    let g := inner ℝ (x 2) (u 0)
    let B := skewPair (x 0) (u 0) + skewPair (x 2) (u 2) - g • skewPair (x 0) (x 2)
    have h20 : inner ℝ (x 2) (x 0) = 0 := (real_inner_comm _ _).trans hperp
    have h02 : inner ℝ (u 2) (x 0) = -g := by rw [real_inner_comm]; dsimp only [g]; linarith only [hsym]
    have htan i : inner ℝ (u i) (x i) = 0 := (real_inner_comm _ _).trans (ht i)
    have hγ : inner ℝ (u 0) (x 2) = g := real_inner_comm _ _
    have hss i : inner ℝ (x i) (x i) = 1 := inner_self_eq_one_of_norm_eq_one (hu i)
    have hB₀ : B (x 0) = u 0 := by
      simp only [B,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,skewPair_apply,
        hss,h20,htan,h02,one_smul,zero_smul,sub_zero,zero_sub,
        neg_smul,neg_neg,add_sub_cancel_right]
    have hB₂ : B (x 2) = u 2 := by
      simp only [B,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,skewPair_apply,
        hss,hperp,htan,zero_smul,one_smul,zero_sub,sub_zero,
        hγ,smul_neg]
      abel
    refine ⟨B,fun y z => ?_,?_⟩
    · simp only [B,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_left,
        inner_add_left,inner_sub_right,inner_add_right,real_inner_smul_left,real_inner_smul_right]
      linear_combination skewPair_skew (x 0) (u 0) y z + skewPair_skew (x 2) (u 2) y z -
        g * skewPair_skew (x 0) (x 2) y z
    · intro i
      fin_cases i
      · exact hB₀
      · change B (x 1) = u 1
        rw [hx₁,hv₁,map_smul,map_add,hB₀,hB₂]
      · exact hB₂
      · change B (x 3) = u 3
        rw [hx₃,hv₃,map_smul,map_sub,hB₀,hB₂]
  · rintro ⟨B,_,h⟩
    constructor
    · rw [← h,← h,← h,hx₁,map_smul,map_add]
    · rw [← h,← h,← h,hx₃,map_smul,map_sub]

/-- The velocity at a point, as a linear function of the rotation axis. -/
noncomputable def angularVelocityAt (x : Space 3) : Space 3 →ₗ[ℝ] Space 3 where
  toFun a := spaceCross a x
  map_add' a b := by
    apply WithLp.ofLp_injective 2
    change crossProduct (a.ofLp+b.ofLp) x.ofLp = crossProduct a.ofLp x.ofLp + crossProduct b.ofLp x.ofLp
    rw [map_add,LinearMap.add_apply]
  map_smul' r a := by
    apply WithLp.ofLp_injective 2
    change crossProduct (r • a.ofLp) x.ofLp = r • crossProduct a.ofLp x.ofLp
    rw [map_smul,LinearMap.smul_apply]

private theorem angularVelocityAt_cross (x a b : Space 3) :
    angularVelocityAt x (spaceCross a b) = inner ℝ a x • b - inner ℝ b x • a := by
  apply WithLp.ofLp_injective 2
  have hdot (p q : Space 3) : inner ℝ p q = p.ofLp ⬝ᵥ q.ofLp := by
    simp only [PiLp.inner_apply,Real.inner_apply,dotProduct]
  change crossProduct (crossProduct a.ofLp b.ofLp) x.ofLp = inner ℝ a x • b.ofLp - inner ℝ b x • a.ofLp
  rw [hdot,hdot,cross_cross_eq_smul_sub_smul]

/-- A skew linear map on three-dimensional Euclidean space is rotation
about one axis. Summing the three double-cross identities recovers it. -/
theorem exists_rotation_axis (B : Space 3 →ₗ[ℝ] Space 3)
    (hb : ∀ y z, inner ℝ (B y) z + inner ℝ y (B z) = 0) :
    ∃ a : Space 3, ∀ z, B z = spaceCross a z := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  use (1/2 : ℝ) • ∑ i, spaceCross (e i) (B (e i))
  intro z
  change B z = angularVelocityAt z _
  simp only [map_smul,map_sum,angularVelocityAt_cross,Finset.sum_sub_distrib]
  have h₁ := congrArg B (e.sum_repr' z)
  simp only [map_sum,map_smul] at h₁
  have h₂ : ∑ i, inner ℝ (B (e i)) z • e i = -B z := by
    calc
      _ = -(∑ i, inner ℝ (e i) (B z) • e i) := by
        have skew (i : Fin 3) : inner ℝ (B (e i)) z = -inner ℝ (e i) (B z) :=
          eq_neg_of_add_eq_zero_left (hb _ z)
        simp only [skew,neg_smul,Finset.sum_neg_distrib]
      _ = _ := congrArg Neg.neg (e.sum_repr' (B z))
  rw [h₁,h₂,sub_neg_eq_add,← two_smul ℝ (B z),smul_smul]
  norm_num

theorem negativeFourStressForm_zero_gives_axis {c : ℝ} (hc : c^2 = 1/2)
    (x u : Configuration 3 4) (hunit : ∀ i, ‖x i‖ = 1)
    (h01 : inner ℝ (x 1) (x 0) = c) (h12 : inner ℝ (x 1) (x 2) = c)
    (h23 : inner ℝ (x 3) (x 2) = c) (h30 : inner ℝ (x 3) (x 0) = -c)
    (ht : ∀ i, inner ℝ (x i) (u i) = 0) (he : negativeFourStressForm c u = 0) :
    ∃ a : Space 3, ∀ i, u i = spaceCross a (x i) := by
  obtain ⟨B,hB,hv⟩ := (negativeFourStressForm_eq_zero_iff_rotation hc x u hunit h01 h12 h23 h30 ht).mp he
  obtain ⟨axis,ha⟩ := exists_rotation_axis B hB
  exact ⟨axis,fun i => (hv i).symm.trans (ha (x i))⟩

end LinePackings
