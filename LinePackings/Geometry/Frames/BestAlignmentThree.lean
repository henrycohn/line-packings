module

public import LinePackings.Geometry.Frames.BestAlignment
public import LinePackings.Optimality.RigidityMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The three coordinate gauge equations for a best alignment -/

public section

namespace LinePackings

open Matrix

theorem best_alignment_coordinate_stationarity {N : ℕ} (P Q : Configuration 3 N)
    (hmin : ∀ U : Space 3 ≃ₗᵢ[ℝ] Space 3,
      displacementEnergy (Q-P) ≤ displacementEnergy (fun i => U (Q i)-P i))
    (j k : Fin 3) : ∑ i, (P i k*Q i j-P i j*Q i k) = 0 := by
  by_cases hjk : j = k
  · subst k
    simp
  · have h := best_alignment_stationarity P Q hmin
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
      (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left, hjk])
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h

theorem best_alignment_gauge {N E : ℕ} (P Q : Configuration 3 N)
    (hmin : ∀ U : Space 3 ≃ₗᵢ[ℝ] Space 3,
      displacementEnergy (Q-P) ≤ displacementEnergy (fun i => U (Q i)-P i))
    (u v : Fin E → Fin N) (s : Fin E → ℝ) (k : Fin 3) :
    (rigidityMatrix (fun i j => P i j) u v s *ᵥ flattenConfiguration (Q-P))
      (.inr (.inr k)) = 0 := by
  rw [rigidityMatrix_gauge_row]
  have hcross (j k : Fin 3) :
      (∑ i, (P i j*(Q i k-P i k)-P i k*(Q i j-P i j))) = 0 := by
    convert best_alignment_coordinate_stationarity P Q hmin k j using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  fin_cases k
  · simpa using hcross 1 2
  · simpa using hcross 2 0
  · simpa using hcross 0 1

end LinePackings
