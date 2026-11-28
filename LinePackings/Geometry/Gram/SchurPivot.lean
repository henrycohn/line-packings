module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Positive definiteness from one real Schur pivot -/

public section
namespace LinePackings.SchurPivot

open scoped Matrix

@[expose] noncomputable def schur {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0

theorem schur_isSymm {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hM : M.IsSymm) : (schur M).IsSymm := by
  have he (i j : Fin (n+1)) : M i j = M j i := congrFun (congrFun hM.eq j) i
  ext i j
  change M j.succ i.succ - M j.succ 0 * M 0 i.succ / M 0 0 =
    M i.succ j.succ - M i.succ 0 * M 0 j.succ / M 0 0
  rw [he j.succ i.succ,he j.succ 0,he 0 i.succ,mul_comm (M 0 j.succ)]

private theorem quadratic_eq_pivot_add_schur {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hM : M.IsSymm) (h0 : M 0 0 ≠ 0) (x : Fin (n+1) → ℝ) :
    let tail : Fin n → ℝ := fun i => x i.succ
    let t := ∑ j : Fin n, M 0 j.succ * x j.succ
    x ⬝ᵥ (M *ᵥ x) = M 0 0*(x 0+t/M 0 0)^2 + tail ⬝ᵥ (schur M *ᵥ tail) := by
  let tail : Fin n → ℝ := fun i => x i.succ
  let t := ∑ j : Fin n, M 0 j.succ*x j.succ
  let q := ∑ i : Fin n, x i.succ * (∑ j : Fin n, M i.succ j.succ*x j.succ)
  have he (i : Fin n) : M i.succ 0 = M 0 i.succ := congrFun (congrFun hM.eq 0) i.succ
  have hfull : x ⬝ᵥ (M *ᵥ x) = x 0*(M 0 0*x 0+t) + (t*x 0+q) := by
    simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_succ]
    congr 1
    simp only [mul_add,Finset.sum_add_distrib,q]
    congr 1
    dsimp only [t]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [he]
    ring
  have htail : tail ⬝ᵥ (schur M *ᵥ tail) = q - t^2 / M 0 0 := by
    simp only [dotProduct,Matrix.mulVec,schur,tail,sub_mul,Finset.sum_sub_distrib,mul_sub,q]
    congr 1
    have hsum (i : Fin n) :
        (∑ j : Fin n, (M i.succ 0 * M 0 j.succ / M 0 0) * x j.succ) = M i.succ 0*t/M 0 0 := by
      calc
        _ = ∑ j : Fin n, (M i.succ 0/M 0 0)*(M 0 j.succ*x j.succ) :=
          Finset.sum_congr rfl (fun j _ => by ring)
        _ = (M i.succ 0/M 0 0)*t := (Finset.mul_sum ..).symm
        _ = _ := by ring
    simp_rw [hsum,he]
    calc
      _ = ∑ i : Fin n, (M 0 i.succ*x i.succ)*(t/M 0 0) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = t*(t/M 0 0) := (Finset.sum_mul ..).symm
      _ = _ := by ring
  change x ⬝ᵥ (M *ᵥ x) = M 0 0*(x 0+t/M 0 0)^2 + tail ⬝ᵥ (schur M *ᵥ tail)
  rw [hfull,htail]
  field_simp [h0]
  ring

theorem posDef_of_schur {n : ℕ} {M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hM : M.IsSymm) (hp : 0 < M 0 0) (hd : (schur M).PosDef) : M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hM,?_⟩
  intro x hx
  rw [star_trivial,quadratic_eq_pivot_add_schur hM hp.ne']
  let tail : Fin n → ℝ := fun i => x i.succ
  by_cases htail : tail = 0
  · have hx₀ : x 0 ≠ 0 := by
      intro hzero
      apply hx
      funext i
      refine Fin.cases hzero (fun j => ?_) i
      exact congrFun htail j
    have hsum : (∑ j : Fin n, M 0 j.succ*x j.succ) = 0 := Finset.sum_eq_zero (fun j _ => by
      rw [show x j.succ = 0 from congrFun htail j,mul_zero])
    change 0 < M 0 0*(x 0+(∑ j : Fin n, M 0 j.succ*x j.succ)/M 0 0)^2 + tail ⬝ᵥ (schur M *ᵥ tail)
    rw [hsum,htail,zero_div,add_zero,zero_dotProduct,add_zero]
    exact mul_pos hp (sq_pos_of_ne_zero hx₀)
  · have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hd).2 htail
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg _)) (by simpa only [star_trivial] using h)

end LinePackings.SchurPivot
