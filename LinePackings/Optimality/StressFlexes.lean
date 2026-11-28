module

public import LinePackings.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A nonzero contact flex after fixing the three rotation coordinates -/

public section

namespace LinePackings

/-- If the first map has rank smaller than the available dimension after
imposing the second map, the two kernels contain a common nonzero vector. -/
theorem exists_nonzero_of_finrank_range_add_lt {V E K : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    (R : V →ₗ[ℝ] E) (L : V →ₗ[ℝ] K)
    (h : Module.finrank ℝ (LinearMap.range R) + Module.finrank ℝ K < Module.finrank ℝ V) :
    ∃ v : V, v ≠ 0 ∧ R v = 0 ∧ L v = 0 := by
  let Lker := L.comp (LinearMap.ker R).subtype
  have hR := R.finrank_range_add_finrank_ker
  have hL := Lker.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_le (LinearMap.range Lker)
  have hk : LinearMap.ker Lker ≠ ⊥ := by
    intro hk
    rw [hk,finrank_bot,add_zero] at hL
    omega
  obtain ⟨v,hv,hne⟩ := (LinearMap.ker Lker).ne_bot_iff.mp hk
  exact ⟨v.val,fun hz => hne (Subtype.ext hz),LinearMap.mem_ker.mp v.property,LinearMap.mem_ker.mp hv⟩

/-- A positive equilateral contact triangle with side inner product strictly
below one spans the ambient three-dimensional space. -/
theorem span_equilateral_unit_triangle {v : Configuration 3 3} {c : ℝ}
    (hunit : ∀ i, ‖v i‖ = 1) (hc : 0 ≤ c) (hc1 : c < 1)
    (h01 : inner ℝ (v 0) (v 1) = c) (h12 : inner ℝ (v 1) (v 2) = c)
    (h20 : inner ℝ (v 2) (v 0) = c) : Submodule.span ℝ (Set.range v) = ⊤ := by
  have h10 := (real_inner_comm (v 0) (v 1)).trans h01
  have h21 := (real_inner_comm (v 1) (v 2)).trans h12
  have h02 := (real_inner_comm (v 2) (v 0)).trans h20
  have hG : gram v = (!![1,c,c;c,1,c;c,c,1] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram,Matrix.gram_apply,hunit,h01,h12,h20,h10,h21,h02]
  have hdet : (gram v).det = (1-c)^2*(1+2*c) := by
    rw [hG]
    norm_num [Matrix.det_fin_three]
    ring
  have hne : (gram v).det ≠ 0 := by
    rw [hdet]
    exact (mul_pos (sq_pos_of_pos (sub_pos.mpr hc1)) (by linarith only [hc])).ne'
  apply (Matrix.linearIndependent_of_det_gram_ne_zero hne).span_eq_top_of_card_eq_finrank
  simp

end LinePackings
