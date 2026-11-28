module

public import LinePackings.Geometry.ExtremePolygonCorners
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

/-! # Whole-plane affine coordinates for an actual noncollinear corner

The given corner goes to zero and its two original neighbors to the two
coordinate unit points. The full affine equivalence preserves every segment.
-/

public section

namespace LinePackings

theorem exists_affine_corner_coordinates (a o b : ℂ)
    (hi : AffineIndependent ℝ ![a,o,b]) :
    ∃ A : ℂ ≃ᵃ[ℝ] ℝ × ℝ, A o = (0,0) ∧ A a = (1,0) ∧ A b = (0,1) := by
  let e : Fin 2 ↪ {i : Fin 3 // i ≠ 1} :=
    ⟨![⟨0,by decide⟩,⟨2,by decide⟩],by decide⟩
  have hli : LinearIndependent ℝ ![a-o,b-o] := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ ![a,o,b] 1).mp hi
    convert h.comp e e.injective using 1
    ext i
    fin_cases i <;> rfl
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ ℂ := by
    rw [Fintype.card_fin,Complex.finrank_real_complex]
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hba : B 0 = a-o := congrFun hb 0
  have hbb : B 1 = b-o := congrFun hb 1
  let U := B.equivFun.trans (LinearEquiv.finTwoArrow ℝ ℝ)
  let A := (AffineEquiv.vaddConst ℝ o).symm.trans U.toAffineEquiv
  refine ⟨A,?_,?_,?_⟩
  · change U (o-o) = (0,0)
    rw [sub_self,map_zero]
    rfl
  · change ((B.equivFun (a-o)) 0,(B.equivFun (a-o)) 1) = (1,0)
    rw [← hba]
    apply Prod.ext
    · change B.equivFun (B 0) 0 = 1
      rw [Module.Basis.equivFun_self,ite_eq_left rfl]
    · change B.equivFun (B 0) 1 = 0
      rw [Module.Basis.equivFun_self,ite_eq_right (by decide)]
  · change ((B.equivFun (b-o)) 0,(B.equivFun (b-o)) 1) = (0,1)
    rw [← hbb]
    apply Prod.ext
    · change B.equivFun (B 1) 0 = 0
      rw [Module.Basis.equivFun_self,ite_eq_right (by decide)]
    · change B.equivFun (B 1) 1 = 1
      rw [Module.Basis.equivFun_self,ite_eq_left rfl]

end LinePackings
