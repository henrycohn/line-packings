module

public import LinePackings.Geometry.SpatialDeterminant
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Unit vectors with two prescribed scalar products

The cross-product formula reconstructs every actual vector from its two
parents. The two signs include a zero determinant. A strict determinant
sign fixes the sign of the cross-product term.
-/

@[expose] public section

namespace LinePackings

open scoped Matrix

noncomputable def spaceCross (y z : Space 3) : Space 3 :=
  WithLp.toLp 2 (y.ofLp ⨯₃ z.ofLp)

private theorem inner_eq_dotProduct (x y : Space 3) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply,Real.inner_apply,dotProduct]

theorem inner_spaceCross_eq_tripleDet (x y z : Space 3) :
    inner ℝ x (spaceCross y z) = tripleDet x y z := by
  rw [inner_eq_dotProduct,spaceCross,WithLp.ofLp_toLp,triple_product_eq_det,tripleDet_eq_det]
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![x.ofLp,y.ofLp,z.ofLp]
  have h : M.transpose = (fun i j : Fin 3 => (![x,y,z] j) i) := by
    ext i j
    fin_cases j <;> rfl
  change M.det = _
  rw [← h,Matrix.det_transpose]

private theorem cross_decomposition (x y z : Fin 3 → ℝ)
    (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1) :
    (1-(y ⬝ᵥ z)^2) • x =
      (x ⬝ᵥ y-(y ⬝ᵥ z)*(x ⬝ᵥ z)) • y + (x ⬝ᵥ z-(y ⬝ᵥ z)*(x ⬝ᵥ y)) • z +
        (x ⬝ᵥ (y ⨯₃ z)) • (y ⨯₃ z) := by
  let n := y ⨯₃ z
  have hn : n ⬝ᵥ n = 1-(y ⬝ᵥ z)^2 := by
    dsimp only [n]
    rw [cross_dot_cross,hy,hz,dotProduct_comm z y]
    ring
  have hxy : x ⨯₃ n = (x ⬝ᵥ z) • y - (x ⬝ᵥ y) • z := by
    dsimp only [n]
    rw [cross_cross_eq_smul_sub_smul',dotProduct_comm y x]
  have hny : n ⨯₃ y = z-(y ⬝ᵥ z) • y := by
    dsimp only [n]
    rw [cross_cross_eq_smul_sub_smul,hy,one_smul,dotProduct_comm z y]
  have hnz : n ⨯₃ z = (y ⬝ᵥ z) • z-y := by
    dsimp only [n]
    rw [cross_cross_eq_smul_sub_smul,hz,one_smul]
  calc
    _ = (n ⬝ᵥ n) • x := by rw [hn]
    _ = n ⨯₃ (x ⨯₃ n) + (x ⬝ᵥ n) • n := by
      rw [cross_cross_eq_smul_sub_smul',dotProduct_comm x n,sub_add_cancel]
    _ = _ := by
      rw [hxy]
      rw [map_sub,map_smul,map_smul]
      change (x ⬝ᵥ z) • (n ⨯₃ y)-(x ⬝ᵥ y) • (n ⨯₃ z) + (x ⬝ᵥ n) • n = _
      rw [hny,hnz]
      ext i
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring

/-- Two scalar products and the determinant give the exact decomposition
in the plane of the parents and its perpendicular direction. -/
theorem eq_plane_add_cross {x y z : Space 3} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hden : 1-(inner ℝ y z)^2 ≠ 0) :
    let g := inner ℝ y z
    let p := inner ℝ x y
    let q := inner ℝ x z
    let d := 1-g^2
    x = ((p-g*q)/d) • y + ((q-g*p)/d) • z + (tripleDet x y z/d) • spaceCross y z := by
  dsimp only
  let g := inner ℝ y z
  let p := inner ℝ x y
  let q := inner ℝ x z
  let d := 1-g^2
  have hy1 : y.ofLp ⬝ᵥ y.ofLp = 1 := by
    rw [← inner_eq_dotProduct,real_inner_self_eq_norm_sq,hy,one_pow]
  have hz1 : z.ofLp ⬝ᵥ z.ofLp = 1 := by
    rw [← inner_eq_dotProduct,real_inner_self_eq_norm_sq,hz,one_pow]
  have hscaled : d • x = (p-g*q) • y + (q-g*p) • z + tripleDet x y z • spaceCross y z := by
    rw [← inner_spaceCross_eq_tripleDet,inner_eq_dotProduct x (spaceCross y z)]
    apply WithLp.ofLp_injective
    simp only [d,g,p,q,inner_eq_dotProduct,spaceCross,WithLp.ofLp_toLp]
    exact cross_decomposition x.ofLp y.ofLp z.ofLp hy1 hz1
  change x = ((p-g*q)/d) • y + ((q-g*p)/d) • z + (tripleDet x y z/d) • spaceCross y z
  calc
    x = d⁻¹ • (d • x) := by rw [smul_smul,inv_mul_cancel₀ hden,one_smul]
    _ = _ := by rw [hscaled,smul_add,smul_add,smul_smul,smul_smul,smul_smul]; simp only [div_eq_inv_mul]

/-- The sphere intersection with two contact planes has the two formula
branches. Zero height belongs to both signs, and the determinant verifies
any strict sign used to select a branch. -/
theorem exists_eq_two_circle_reconstruction {x y z : Space 3}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hg : |inner ℝ y z| < 1) :
    let g := inner ℝ y z
    let p := inner ℝ x y
    let q := inner ℝ x z
    let d := 1-g^2
    let a := (p-g*q)/d
    let b := (q-g*p)/d
    let r := 1-p^2-((q-g*p)/Real.sqrt d)^2
    0 ≤ r ∧ ∃ negative : Bool,
      x = a • y + b • z + (if negative then -Real.sqrt (r/d) else Real.sqrt (r/d)) • spaceCross y z ∧
      (if negative then tripleDet x y z ≤ 0 else 0 ≤ tripleDet x y z) := by
  dsimp only
  let g := inner ℝ y z
  let p := inner ℝ x y
  let q := inner ℝ x z
  let d := 1-g^2
  let a := (p-g*q)/d
  let b := (q-g*p)/d
  let r := 1-p^2-((q-g*p)/Real.sqrt d)^2
  let δ := tripleDet x y z/d
  have hd : 0 < d := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hg
    change -1 < g at hlo
    change g < 1 at hhi
    have hm := mul_pos (sub_pos.mpr hhi) (show 0 < 1+g by linarith only [hlo])
    change 0 < 1-g^2
    linarith only [hm]
  have hrep : x = a • y + b • z + δ • spaceCross y z := eq_plane_add_cross hy hz hd.ne'
  have hdot : 1 = a*p+b*q+δ*tripleDet x y z := by
    have h := congrArg (fun u => inner ℝ x u) hrep
    simpa only [real_inner_self_eq_norm_sq,hx,one_pow,inner_add_right,real_inner_smul_right,
      inner_spaceCross_eq_tripleDet,p,q] using h
  have hm : δ*d = tripleDet x y z := div_mul_cancel₀ _ hd.ne'
  have hf : a*p+b*q = p^2+((q-g*p)/Real.sqrt d)^2 := by
    dsimp only [a,b]
    rw [div_pow,Real.sq_sqrt hd.le]
    have heq : (p-g*q)*p+(q-g*p)*q = p^2*d+(q-g*p)^2 := by dsimp only [d]; ring
    calc
      _ = ((p-g*q)*p+(q-g*p)*q)/d := by ring
      _ = _ := by rw [heq,add_div,mul_div_cancel_right₀ _ hd.ne']
  have hr : δ^2*d = r := by
    rw [hf,← hm] at hdot
    change δ^2*d = 1-p^2-((q-g*p)/Real.sqrt d)^2
    linarith only [hdot]
  have h0 : 0 ≤ r := hr ▸ mul_nonneg (sq_nonneg _) hd.le
  have hsqrt : Real.sqrt (r/d) = |δ| := by
    rw [← hr,mul_div_cancel_right₀ _ hd.ne',Real.sqrt_sq_eq_abs]
  refine ⟨h0,?_⟩
  change ∃ negative : Bool,
    x = a • y + b • z + (if negative then -Real.sqrt (r/d) else Real.sqrt (r/d)) • spaceCross y z ∧
    (if negative then tripleDet x y z ≤ 0 else 0 ≤ tripleDet x y z)
  by_cases hδ : 0 ≤ δ
  · exact ⟨false,by simpa only [Bool.false_eq_true,ite_false,hsqrt,abs_of_nonneg hδ] using hrep,
      hm ▸ mul_nonneg hδ hd.le⟩
  · exact ⟨true,by simpa only [ite_true,hsqrt,abs_of_neg (lt_of_not_ge hδ),neg_neg] using hrep,
      hm ▸ mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hδ) hd.le⟩

end LinePackings
