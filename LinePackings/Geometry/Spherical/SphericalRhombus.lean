module

public import LinePackings.Geometry.EquilateralQuadrilaterals
import LinePackings.Geometry.SignedQuadrilateralIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Angular deviation of an equilateral spherical quadrilateral

The diagonal product puts the regular-square angle strictly between the two
unequal corner angles. This strict inequality drives the maximum principle
for the twelve-line terminal map.
-/

@[expose] public section

namespace LinePackings
namespace SphericalRhombus

open InnerProductGeometry

/-- Four distinct unit points in cyclic order, with the indicated common
inner product along the four sides. -/
structure IsRhombus (x : Configuration 3 4) (c : ℝ) : Prop where
  unit : ∀ i, ‖x i‖ = 1
  side : ∀ i : Fin 4, inner ℝ (x i) (x (i+1)) = c
  injective : Function.Injective x

noncomputable def corner (x : Configuration 3 4) (c : ℝ) (i : Fin 4) : ℝ :=
  angle (x (i-1) - c • x i) (x (i+1) - c • x i)

noncomputable def squareAngle (c : ℝ) : ℝ := Real.arccos ((c-1)/(c+1))

private theorem one_sub_sq_pos {c : ℝ} (hc : 0 < c) (hc' : c < 1) : 0 < 1-c^2 := by
  have h := mul_pos (sub_pos.mpr hc') (add_pos zero_lt_one hc)
  linarith only [h]

theorem cos_squareAngle {c : ℝ} (hc : 0 < c) :
    Real.cos (squareAngle c) = (c-1)/(c+1) := by
  have hd : 0 < c+1 := by linarith only [hc]
  exact Real.cos_arccos ((le_div_iff₀ hd).mpr (by linarith only [hc]))
    ((div_le_iff₀ hd).mpr (by linarith))

private theorem square_diagonal {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    Real.cos (squareAngle c) = (2*c-1-c^2)/(1-c^2) := by
  rw [cos_squareAngle hc]
  apply (div_eq_div_iff (by linarith only [hc] : c + 1 ≠ 0) (one_sub_sq_pos hc hc').ne').mpr
  ring

private theorem larger_corner {c a b p q : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hprod : (1+a)*(1+b) = 4*c^2) (hp : Real.cos p = (a-c^2)/(1-c^2))
    (hq : Real.cos q = (b-c^2)/(1-c^2)) (hp0 : 0 ≤ p) (hqπ : q ≤ Real.pi) (hpq : p < q) :
    squareAngle c < q := by
  by_contra! h
  have hba := Real.cos_lt_cos_of_nonneg_of_le_pi hp0 hqπ hpq
  have hlow := Real.cos_le_cos_of_nonneg_of_le_pi (hp0.trans hpq.le) (Real.arccos_le_pi _) h
  change Real.cos (squareAngle c) ≤ Real.cos q at hlow
  rw [hq,hp] at hba
  rw [square_diagonal hc hc',hq] at hlow
  have hd := one_sub_sq_pos hc hc'
  have hba' : b < a := by linarith only [(div_lt_div_iff_of_pos_right hd).mp hba]
  have hsmall : 2*c ≤ 1+b := by linarith only [(div_le_div_iff_of_pos_right hd).mp hlow]
  have hpos : 0 < 1+b := lt_of_lt_of_le (by linarith only [hc]) hsmall
  have hsq : (2*c)^2 ≤ (1+b)^2 := (sq_le_sq₀ (by linarith only [hc]) hpos.le).mpr hsmall
  have hlt := mul_lt_mul_of_pos_right (add_lt_add_right hba' 1) hpos
  nlinarith only [hsq,hlt,hprod]

theorem IsRhombus.cos_corner {x c} (hx : IsRhombus x c) (i : Fin 4) :
    Real.cos (corner x c i) = (inner ℝ (x (i-1)) (x (i+1))-c^2)/(1-c^2) := by
  have hprev := hx.side (i-1)
  rw [sub_add_cancel] at hprev
  exact cos_equal_contact_corner (hx.unit i) (hx.unit _) (hx.unit _)
    ((real_inner_comm _ _).trans hprev) (hx.side i)

theorem IsRhombus.opposite_corners {x c} (hx : IsRhombus x c) (i : Fin 4) :
    corner x c (i+2) = corner x c i := by
  apply Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _,angle_le_pi _ _⟩
    ⟨angle_nonneg _ _,angle_le_pi _ _⟩
  change Real.cos (corner x c (i+2)) = Real.cos (corner x c i)
  rw [hx.cos_corner,hx.cos_corner]
  have h : ∀ k : Fin 4, k+2-1 = k+1 ∧ k+2+1 = k-1 := by decide
  rw [(h i).1,(h i).2,real_inner_comm]

/-- With half-difference n and deficit h from the regular-square angle,
an unequal pair of adjacent corners has 0 ≤ h < |n|. Equal corners have
zero deficit. -/
theorem IsRhombus.corner_deviation {x c} (hx : IsRhombus x c) (hc : 0 < c) (hc' : c < 1) :
    let p := corner x c 0
    let q := corner x c 1
    let h := squareAngle c-(p+q)/2
    0 ≤ h ∧ (p = q → h = 0) ∧ (p ≠ q → h < |(p-q)/2|) := by
  let p := corner x c 0
  let q := corner x c 1
  let a := inner ℝ (x 1) (x 3)
  let b := inner ℝ (x 0) (x 2)
  have hp : Real.cos p = (a-c^2)/(1-c^2) := by
    simpa only [a, show (0-1 : Fin 4) = 3 from rfl, zero_add,
      real_inner_comm (x 3) (x 1)] using hx.cos_corner 0
  have hq : Real.cos q = (b-c^2)/(1-c^2) := hx.cos_corner 1
  have hprod : (1+a)*(1+b) = 4*c^2 := by
    rw [mul_comm]
    exact equilateral_quadrilateral_diagonal_identity x hx.unit (hx.side 0) (hx.side 1)
      (hx.side 2) (hx.side 3) (hx.injective.ne (by decide)) (hx.injective.ne (by decide))
  have hsum : p+q ≤ 2*squareAngle c := by
    change angle (x 3-c • x 0) (x 1-c • x 0) + _ ≤ _
    rw [angle_comm (x 3-c • x 0)]
    exact equilateral_quadrilateral_corner_sum_le x hx.unit hc.le hc' (hx.side 0) (hx.side 1)
      (hx.side 2) (hx.side 3) (hx.injective.ne (by decide)) (hx.injective.ne (by decide))
  refine ⟨by linarith only [hsum],?_,?_⟩
  · intro he
    change p = q at he
    have hab : a = b := by
      have h := hp.symm.trans ((congrArg Real.cos he).trans hq)
      exact sub_left_inj.mp ((div_left_inj₀ (one_sub_sq_pos hc hc').ne').mp h)
    rw [← hab] at hprod
    have ha0 : 0 ≤ 1+a := by linarith only [neg_one_le_real_inner_of_norm_eq_one (hx.unit 1) (hx.unit 3)]
    have ha : 1+a = 2*c := (sq_eq_sq₀ ha0 (by linarith only [hc])).mp (by nlinarith only [hprod])
    have hpβ : p = squareAngle c := by
      apply Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _,angle_le_pi _ _⟩
        ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
      change Real.cos p = Real.cos (squareAngle c)
      rw [hp,square_diagonal hc hc',show a = 2*c-1 by linarith only [ha]]
    change squareAngle c-(p+q)/2 = 0
    linarith only [hpβ,he]
  · intro hne
    change p ≠ q at hne
    change squareAngle c-(p+q)/2 < |(p-q)/2|
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · have h := larger_corner hc hc' hprod hp hq (angle_nonneg _ _) (angle_le_pi _ _) hpq
      rw [abs_of_neg (by linarith only [hpq] : (p-q)/2 < 0)]
      linarith only [h]
    · have h := larger_corner hc hc' ((mul_comm _ _).trans hprod) hq hp
        (angle_nonneg _ _) (angle_le_pi _ _) hqp
      rw [abs_of_pos (by linarith only [hqp] : 0 < (p-q)/2)]
      linarith only [h]

/-- A square with this side has both diagonal inner products equal to 2c−1,
and its diagonals have the same midpoint as Euclidean chords. -/
theorem IsRhombus.square_diagonals {x c} (hx : IsRhombus x c) (hc : 0 < c) (hc' : c < 1)
    (hp : corner x c 0 = squareAngle c) (hq : corner x c 1 = squareAngle c) :
    inner ℝ (x 0) (x 2) = 2*c-1 ∧ inner ℝ (x 1) (x 3) = 2*c-1 ∧
      x 0 + x 2 = x 1 + x 3 := by
  have hdiag (i : Fin 4) (h : corner x c i = squareAngle c) :
      inner ℝ (x (i-1)) (x (i+1)) = 2*c-1 := by
    have h' := (hx.cos_corner i).symm.trans ((congrArg Real.cos h).trans (square_diagonal hc hc'))
    exact sub_left_inj.mp ((div_left_inj₀ (one_sub_sq_pos hc hc').ne').mp h')
  have h02 : inner ℝ (x 0) (x 2) = 2*c-1 := hdiag 1 hq
  have h13 : inner ℝ (x 1) (x 3) = 2*c-1 := (real_inner_comm _ _).trans (hdiag 0 hp)
  have hr := equilateral_quadrilateral_reflection x hx.unit (hx.side 0) (hx.side 1)
    (hx.side 2) (hx.side 3) (hx.injective.ne (by decide)) (hx.injective.ne (by decide))
  rw [h02,show 1 + (2*c-1) = 2*c by ring] at hr
  exact ⟨h02,h13,(smul_right_injective _ (by linarith only [hc] : 2*c ≠ 0) hr).symm⟩

end SphericalRhombus
end LinePackings
