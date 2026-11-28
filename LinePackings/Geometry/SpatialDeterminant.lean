module

public import LinePackings.Geometry.UnitHeightIndependence
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The standard real determinant of three ambient vectors

The coordinate orthonormal basis fixes one ambient orientation. This is a
literal determinant on the whole carrier, including zero and repeated
vectors. Its last-slot linear form will compare signs with actual supports.
-/

public section

namespace LinePackings

@[expose] noncomputable def tripleDet (p q r : Space 3) : ℝ :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![p,q,r]

theorem tripleDet_eq_det (p q r : Space 3) :
    tripleDet p q r = Matrix.det (fun i j : Fin 3 => (![p,q,r] j) i) := by
  rw [tripleDet,Module.Basis.det_apply]
  congr 1

theorem tripleDet_swap_left (p q r : Space 3) : tripleDet q p r = -tripleDet p q r := by
  have hvec : ![q,p,r] = ![p,q,r] ∘ Equiv.swap (0 : Fin 3) 1 := by
    ext i
    fin_cases i <;> rfl
  rw [tripleDet,tripleDet,hvec,AlternatingMap.map_swap _ _ (by decide : (0 : Fin 3) ≠ 1)]

theorem tripleDet_swap_right (p q r : Space 3) : tripleDet p r q = -tripleDet p q r := by
  have hvec : ![p,r,q] = ![p,q,r] ∘ Equiv.swap (1 : Fin 3) 2 := by
    ext i
    fin_cases i <;> rfl
  rw [tripleDet,tripleDet,hvec,AlternatingMap.map_swap _ _ (by decide : (1 : Fin 3) ≠ 2)]

theorem tripleDet_cyclic (p q r : Space 3) : tripleDet p q r = tripleDet q r p := by
  rw [tripleDet_swap_right q p r,tripleDet_swap_left p q r,neg_neg]

theorem tripleDet_self_left (p q : Space 3) : tripleDet p q p = 0 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.map_eq_zero_of_eq ![p,q,p]
    (i := 0) (j := 2) rfl (by decide)

theorem tripleDet_self_right (p q : Space 3) : tripleDet p q q = 0 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.map_eq_zero_of_eq ![p,q,q]
    (i := 1) (j := 2) rfl (by decide)

theorem tripleDet_add_left (p q r s : Space 3) :
    tripleDet (p+q) r s = tripleDet p r s + tripleDet q r s :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.map_vecCons_add ![r,s] p q

theorem tripleDet_smul_left (c : ℝ) (p q r : Space 3) :
    tripleDet (c • p) q r = c * tripleDet p q r :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.map_vecCons_smul ![q,r] c p

theorem tripleDet_add_right (p q r s : Space 3) :
    tripleDet p q (r+s) = tripleDet p q r + tripleDet p q s := by
  rw [← tripleDet_cyclic (r+s) p q,tripleDet_add_left,
    tripleDet_cyclic r p q,tripleDet_cyclic s p q]

theorem tripleDet_smul_right (c : ℝ) (p q r : Space 3) :
    tripleDet p q (c • r) = c * tripleDet p q r := by
  rw [← tripleDet_cyclic (c • r) p q,tripleDet_smul_left,tripleDet_cyclic r p q]

theorem tripleDet_neg (p q r : Space 3) : tripleDet (-p) (-q) (-r) = -tripleDet p q r := by
  have hvec : ![-p,-q,-r] = fun i => (-1 : ℝ) • (![p,q,r] i) := by
    funext i
    fin_cases i <;> simp only [neg_one_smul] <;> rfl
  rw [tripleDet,tripleDet,hvec,AlternatingMap.map_smul_univ]
  norm_num

@[expose] noncomputable def tripleDetForm (p q : Space 3) : Space 3 →ₗ[ℝ] ℝ where
  toFun r := tripleDet p q r
  map_add' r s := tripleDet_add_right p q r s
  map_smul' c r := tripleDet_smul_right c p q r

theorem tripleDetForm_apply (p q r : Space 3) : tripleDetForm p q r = tripleDet p q r := rfl

theorem tripleDet_same_first (p q : Space 3) : tripleDet p p q = 0 := by
  rw [tripleDet_cyclic,tripleDet_self_left]

theorem tripleDet_sub_right (p q r s : Space 3) :
    tripleDet p q (r-s) = tripleDet p q r-tripleDet p q s :=
  (tripleDetForm p q).map_sub r s

theorem tripleDet_sub_left (p q r s : Space 3) :
    tripleDet (p-q) r s = tripleDet p r s-tripleDet q r s := by
  rw [tripleDet_cyclic (p-q) r s,tripleDet_sub_right,
    ← tripleDet_cyclic p r s,← tripleDet_cyclic q r s]

theorem tripleDet_sub_middle (p q r s : Space 3) :
    tripleDet p (q-r) s = tripleDet p q s-tripleDet p r s := by
  rw [tripleDet_cyclic p (q-r) s,tripleDet_sub_left,
    ← tripleDet_cyclic p q s,← tripleDet_cyclic p r s]

theorem tripleDet_normal_differences {p q r : Space 3}
    (hspan : Submodule.span ℝ ({p,q,r} : Set (Space 3)) = ⊤)
    (f : Space 3 →ₗ[ℝ] ℝ) (hp : f p = 1) (hq : f q = 1) (hr : f r = 1) (n : Space 3) :
    tripleDet n (q-p) (r-p) = f n * tripleDet p q r := by
  let L := tripleDetForm (q-p) (r-p)
  have hL (x : Space 3) : L x = tripleDet x (q-p) (r-p) :=
    (tripleDet_cyclic x (q-p) (r-p)).symm
  have hLp : L p = tripleDet p q r := by
    rw [hL,tripleDet_sub_right,tripleDet_sub_middle,tripleDet_sub_middle]
    simp only [tripleDet_same_first,tripleDet_self_left,sub_zero,sub_self]
  have hLq : L q = tripleDet p q r := by
    rw [hL,tripleDet_sub_right,tripleDet_sub_middle,tripleDet_sub_middle]
    simp only [tripleDet_same_first,tripleDet_self_right,tripleDet_swap_left p q r,
      sub_zero,sub_self,zero_sub,neg_neg]
  have hLr : L r = tripleDet p q r := by
    rw [hL,tripleDet_sub_right,tripleDet_sub_middle,tripleDet_sub_middle]
    simp only [tripleDet_self_left,tripleDet_self_right,sub_zero,sub_self,zero_sub]
    rw [tripleDet_cyclic r q p,tripleDet_swap_left p q r,neg_neg]
  have heq : L = tripleDet p q r • f := by
    apply LinearMap.ext_on hspan
    intro x hx
    rcases hx with hx | hx | hx
    · rw [hx]
      change L p = tripleDet p q r * f p
      rw [hLp,hp,mul_one]
    · rw [hx]
      change L q = tripleDet p q r * f q
      rw [hLq,hq,mul_one]
    · have hxr : x = r := hx
      rw [hxr]
      change L r = tripleDet p q r * f r
      rw [hLr,hr,mul_one]
  rw [← hL,heq]
  exact mul_comm _ _

theorem tripleDet_eq_zero_of_mem_span_pair {p q r : Space 3}
    (hr : r ∈ Submodule.span ℝ ({p,q} : Set (Space 3))) : tripleDet p q r = 0 := by
  have hsub : Submodule.span ℝ ({p,q} : Set (Space 3)) ≤ LinearMap.ker (tripleDetForm p q) := by
    apply Submodule.span_le.mpr
    intro x hx
    rcases hx with hx | hx
    · rw [hx]
      exact tripleDet_self_left p q
    · have hxq : x = q := hx
      rw [hxq]
      exact tripleDet_self_right p q
  exact hsub hr

theorem tripleDet_mul_eq_mul_of_span {p q r : Space 3}
    (hspan : Submodule.span ℝ ({p,q,r} : Set (Space 3)) = ⊤)
    (h : Space 3 →ₗ[ℝ] ℝ) (hp : h p = 0) (hq : h q = 0) (x : Space 3) :
    h r * tripleDet p q x = tripleDet p q r * h x := by
  have heq : h r • tripleDetForm p q = tripleDet p q r • h := by
    apply LinearMap.ext_on hspan
    intro y hy
    rcases hy with hy | hy | hy
    · rw [hy]
      change h r * tripleDet p q p = tripleDet p q r * h p
      rw [tripleDet_self_left,hp,mul_zero,mul_zero]
    · rw [hy]
      change h r * tripleDet p q q = tripleDet p q r * h q
      rw [tripleDet_self_right,hq,mul_zero,mul_zero]
    · have hyr : y = r := hy
      rw [hyr]
      exact mul_comm _ _
  exact congrArg (fun k : Space 3 →ₗ[ℝ] ℝ => k x) heq

theorem tripleDet_ne_zero_of_linearIndependent {p q r : Space 3}
    (h : LinearIndependent ℝ ![p,q,r]) : tripleDet p q r ≠ 0 := by
  have hspan := h.span_eq_top_of_card_eq_finrank' (by
    norm_num only [Fintype.card_fin,Space,finrank_euclideanSpace])
  exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.mp ⟨h,hspan⟩).ne_zero

theorem tripleDet_ne_zero_of_common_height {p q r : Space 3}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : Space 3 →L[ℝ] ℝ) (hfp : f p = 1) (hfq : f q = 1) (hfr : f r = 1) :
    tripleDet p q r ≠ 0 := by
  have hcos : EuclideanGeometry.Cospherical {x : Space 3 | ‖x‖ = 1} := by
    refine ⟨0,1,?_⟩
    intro x hx
    rwa [dist_zero_right]
  have ha := hcos.affineIndependent_of_mem_of_ne hp hq hr hpq hpr hqr
  apply tripleDet_ne_zero_of_linearIndependent
  exact linearIndependent_of_affineIndependent_of_unit_height ha f.toLinearMap (by
    intro i
    fin_cases i
    · exact hfp
    · exact hfq
    · exact hfr)

end LinePackings
