module

public import LinePackings.Geometry.Gram.SchurPivot
public import LinePackings.Optimality.StressKernel
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-! # Positive pivots in a spherical stress matrix

Eliminate a vertex while keeping every label. The Schur update preserves
every vector in the kernel, including all three position columns. Positive
pivots prove positivity on the principal block indexed by their elimination
order. When that block and the known kernel account for the whole space,
the original stress is positive semidefinite with exactly that kernel.
-/

@[expose] public section
namespace LinePackings.Certificates.Schur
open Matrix
variable {n : ℕ}

noncomputable def pivot (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => M i j - M i p * M p j / M p p

theorem pivot_isSymm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (p : Fin n) :
    (pivot M p).IsSymm := by
  ext i j
  change M j i - M j p * M p i / M p p = M i j - M i p * M p j / M p p
  rw [hM.apply i j, hM.apply p j, hM.apply i p, mul_comm (M p j)]

theorem pivot_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) (x : Fin n → ℝ) (i : Fin n) :
    (pivot M p *ᵥ x) i = (M *ᵥ x) i - (M i p / M p p) * (M *ᵥ x) p := by
  simp only [pivot, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ker_le_ker_pivot (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) :
    LinearMap.ker M.mulVecLin ≤ LinearMap.ker (pivot M p).mulVecLin := by
  intro x hx
  have h : M *ᵥ x = 0 := LinearMap.mem_ker.mp hx
  apply LinearMap.mem_ker.mpr
  funext i
  rw [Matrix.mulVecLin_apply, pivot_mulVec, h]
  simp

def PositivePivots (M : Matrix (Fin n) (Fin n) ℝ) : List (Fin n) → Prop
  | [] => True
  | p :: ps => 0 < M p p ∧ PositivePivots (pivot M p) ps

theorem posDef_submatrix_of_positivePivots {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {ps : List (Fin n)} (hp : PositivePivots M ps) : (M.submatrix ps.get ps.get).PosDef := by
  induction ps generalizing M with
  | nil =>
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨Matrix.isHermitian_iff_isSymm.mpr (hM.submatrix _), ?_⟩
    intro x hx
    exact (hx (funext fun i => Fin.elim0 i)).elim
  | cons p ps ih =>
    have ⟨hpos, htail⟩ := hp
    exact SchurPivot.posDef_of_schur (hM.submatrix _) hpos (ih (pivot_isSymm hM p) htail)

theorem posSemidef_and_ker_eq_of_positivePivots (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (U : Submodule ℝ (Fin n → ℝ)) (hU : U ≤ LinearMap.ker M.mulVecLin) (ps : List (Fin n))
    (hp : PositivePivots M ps) (hnd : ps.Nodup) (hdim : n ≤ Module.finrank ℝ U + ps.length) :
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = U :=
  stress_posSemidef_and_ker_eq_of_posDef_submatrix M hM U hU ⟨ps.get, hnd.injective_get⟩
    (posDef_submatrix_of_positivePivots hM hp) (by simpa only [Fintype.card_fin] using hdim)

end LinePackings.Certificates.Schur
