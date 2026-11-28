module

public import LinePackings.Geometry.Spherical.SphericalRhombus
public import LinePackings.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite maximum principle for the twelve-line terminal map

The signed face incidence B records the two opposite corners of each kind
in a rhombus. A checked left inverse modulo constants transforms the vertex
equations into signed averages of the angular deficits.
-/

@[expose] public section

namespace LinePackings.SphericalRhombus

open Finset

private theorem sum_mul_le_of_nonneg {ι : Type*} [Fintype ι]
    (w h : ι → ℝ) {H s : ℝ} (hH : 0 ≤ H)
    (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) (hw : ∑ j, max (w j) 0 ≤ s) :
    ∑ j, w j * h j ≤ s*H := by
  calc
    _ ≤ ∑ j, max (w j) 0 * H := Finset.sum_le_sum fun j _ =>
      mul_le_mul (le_max_left ..) (hh j).2 (hh j).1 (le_max_right ..)
    _ = (∑ j, max (w j) 0) * H := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hw hH

/-- A maximal deficit vanishes if its signed linear combination bounds the
deviation and every nonzero deviation strictly exceeds its own deficit. -/
theorem finite_maximum {ι : Type*} [Fintype ι] [Nonempty ι] (n h : ι → ℝ)
    (C : ι → ι → ℝ) {s : ℝ} (hs : 0 < s)
    (heq : ∀ i, s*n i = ∑ j, C i j*h j)
    (hrow : ∀ i, (∑ j, max (C i j) 0) ≤ s ∧ (∑ j, max (-(C i j)) 0) ≤ s)
    (hnonneg : ∀ i, 0 ≤ h i) (hzero : ∀ i, n i = 0 → h i = 0)
    (hstrict : ∀ i, n i ≠ 0 → h i < |n i|) : ∀ i, n i = 0 ∧ h i = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ h Finset.univ_nonempty
  have hbounds (i) : 0 ≤ h i ∧ h i ≤ h k := ⟨hnonneg i,hk i (mem_univ _)⟩
  have bound (i) : |n i| ≤ h k := by
    have ub := sum_mul_le_of_nonneg (C i) h (hnonneg k) hbounds (hrow i).1
    have lb := sum_mul_le_of_nonneg (fun j => -C i j) h (hnonneg k) hbounds (hrow i).2
    rw [← heq i] at ub
    simp only [neg_mul, Finset.sum_neg_distrib] at lb
    rw [← heq i, ← mul_neg] at lb
    exact abs_le.mpr ⟨neg_le.mp ((mul_le_mul_iff_right₀ hs).mp lb),
      (mul_le_mul_iff_right₀ hs).mp ub⟩
  have hnk : n k = 0 := by
    by_contra hne
    exact (bound k).not_gt (hstrict k hne)
  intro i
  have hi := bound i
  rw [hzero k hnk] at hi
  have hn := abs_nonpos_iff.mp hi
  exact ⟨hn,hzero i hn⟩

/-- The contribution of the quadrilaterals at a vertex. The sign of each
incidence selects one of its two opposite pairs of angles. -/
noncomputable def vertexAngle {ι : Type*} [Fintype ι]
    (row : ι → ℤ) (p q : ι → ℝ) : ℝ :=
  ∑ j, ((max (row j) 0 : ℤ) * p j + (max (-row j) 0 : ℤ) * q j)

private theorem split_angle (b : ℤ) (p q : ℝ) :
    (|b| : ℤ)*((p+q)/2) + (b : ℝ)*((p-q)/2) =
      (max b 0 : ℤ)*p + (max (-b) 0 : ℤ)*q := by
  rcases le_total 0 b with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    push_cast
    ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    push_cast
    ring

private theorem compose_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℤ) (A : ι → κ → ℤ) (z : κ → ℝ) :
    ∑ v, (u v : ℝ) * (∑ j, (A v j : ℝ)*z j) =
      ∑ j, ((∑ v, u v*A v j : ℤ) : ℝ)*z j := by
  simp only [Int.cast_sum,Int.cast_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

/-- Taking the cosine of the vertex equation of a triangle and three squares
reduces it to 17c²−14c+1 = 0. The preliminary lower bound selects the larger
root. -/
theorem coherence_eq_of_triangle_three_squares {c : ℝ} (hc : 1/2 < c)
    (h : Real.arccos (c/(1+c)) + 3*squareAngle c = 2*Real.pi) : c = coherence12 := by
  have hd : 0 < c+1 := by linarith only [hc]
  have hc0 : 0 < c := by linarith only [hc]
  have hθ : Real.arccos (c/(c+1)) = 2*Real.pi-3*squareAngle c := by
    rw [add_comm 1 c] at h
    linarith only [h]
  have he := congrArg Real.cos hθ
  rw [Real.cos_arccos ((le_div_iff₀ hd).mpr (by linarith only [hc]))
    ((div_le_iff₀ hd).mpr (by linarith)), Real.cos_two_pi_sub, Real.cos_three_mul, cos_squareAngle hc0] at he
  field_simp at he
  have hsq : (17*c-7)^2 = (4*Real.sqrt 2)^2 := by
    nlinarith only [he,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hroot := (sq_eq_sq₀ (by linarith only [hc] : 0 ≤ 17*c-7)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2))).mp hsq
  unfold coherence12
  linarith only [hroot]

/-- The integer identities checked on the terminal map convert its twelve
vertex equations to the hypotheses of the maximum principle. -/
theorem squares_of_vertex_equations
    (B : Fin 12 → Fin 9 → ℤ) (R : Fin 9 → Fin 12 → ℤ)
    (hB : ∀ v, ∑ j, |B v j| = 3)
    (hRB : ∀ i j, ∑ v, R i v * B v j = if i = j then 4 else 0)
    (hR : ∀ i, ∑ v, R i v = 0)
    (hC : ∀ i, (∑ j, max (∑ v, R i v * |B v j|) 0) = 4 ∧
      (∑ j, max (-(∑ v, R i v * |B v j|)) 0) = 4)
    {c : ℝ} (hc : 1/2 < c) (hc' : c < 1)
    (x : Fin 9 → Configuration 3 4) (hx : ∀ j, IsRhombus (x j) c)
    (hvertex : ∀ v, Real.arccos (c/(1+c)) +
      vertexAngle (B v) (fun j => corner (x j) c 0) (fun j => corner (x j) c 1) = 2*Real.pi) :
    c = coherence12 ∧ ∀ j, corner (x j) c 0 = squareAngle c ∧ corner (x j) c 1 = squareAngle c := by
  let p j := corner (x j) c 0
  let q j := corner (x j) c 1
  let m j := (p j + q j)/2
  let n j := (p j - q j)/2
  let β := squareAngle c
  let h j := β - m j
  let α := Real.arccos (c/(1+c))
  let C i j := ∑ v, R i v * |B v j|
  have three v : ∑ j, ((|B v j| : ℤ) : ℝ) = 3 := by exact_mod_cast hB v
  have vEq v : (∑ j, (B v j : ℝ) * n j) - (∑ j, (|B v j| : ℤ) * h j) = 2*Real.pi-α-3*β := by
    have hv := hvertex v
    change α + (∑ j, ((max (B v j) 0 : ℤ)*p j + (max (-B v j) 0 : ℤ)*q j)) = _ at hv
    simp_rw [← split_angle] at hv
    change α + (∑ j, ((|B v j| : ℤ)*m j + (B v j : ℝ)*n j)) = _ at hv
    rw [Finset.sum_add_distrib] at hv
    simp only [h,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,three]
    linarith only [hv]
  have fixedRow (i : Fin 9) : 4*n i = ∑ j, (C i j : ℝ)*h j := by
    have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ =>
      congrArg ((R i v : ℝ) * ·) (vEq v))
    have zeroRow : ∑ v, (R i v : ℝ) = 0 := by exact_mod_cast hR i
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,zeroRow,zero_mul] at e
    rw [compose_rows (R i) B n,compose_rows (R i) (fun v j => |B v j|) h] at e
    simp only [hRB] at e
    have diag : ∑ j : Fin 9, ((if i = j then 4 else 0 : ℤ) : ℝ) * n j = 4*n i := by
      simp [ite_mul]
    rw [diag] at e
    exact sub_eq_zero.mp (by simpa only [sub_zero] using e)
  have dev j := (hx j).corner_deviation (by linarith only [hc]) hc'
  change ∀ j, 0 ≤ h j ∧ (p j = q j → h j = 0) ∧ (p j ≠ q j → h j < |n j|) at dev
  have hnzero (j) : n j = 0 ↔ p j = q j := by
    simp only [n,div_eq_zero_iff,OfNat.ofNat_ne_zero,or_false,sub_eq_zero]
  have zero := finite_maximum n h (fun i j => (C i j : ℝ)) (by norm_num : (0:ℝ)<4) fixedRow
    (fun i => ⟨by exact_mod_cast (hC i).1.le, by exact_mod_cast (hC i).2.le⟩)
    (fun j => (dev j).1) (fun j hz => (dev j).2.1 ((hnzero j).mp hz))
    (fun j hn => (dev j).2.2 (fun he => hn ((hnzero j).mpr he)))
  have squares (j) : p j = β ∧ q j = β := by
    obtain ⟨hn,hh⟩ := zero j
    change β - (p j+q j)/2 = 0 at hh
    constructor <;> linarith only [hh,(hnzero j).mp hn]
  refine ⟨coherence_eq_of_triangle_three_squares hc ?_,squares⟩
  have hv := vEq 0
  simp only [funext (fun j => (zero j).1),funext (fun j => (zero j).2),mul_zero,
    Finset.sum_const_zero,sub_zero] at hv
  linarith only [hv]

end LinePackings.SphericalRhombus
