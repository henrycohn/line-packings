module

public import LinePackings.Optimality.RigidityMatrix

/-!
# The rigidity matrix with the source's fixed-frame gauges

Norm and contact rows are unchanged. The last three rows select coordinates
`(a,1)`, `(a,2)`, and `(b,2)`, rather than cross-product stationarity rows.
No injectivity or inverse property is asserted by this literal definition.
-/

@[expose] public section

namespace LinePackings

def frameGaugeIndex {N : ℕ} (a b : Fin N) : Fin 3 → RigidityColumn N :=
  ![(a,1),(a,2),(b,2)]

def frameRigidityMatrix {R : Type*} [Ring R] {N E : ℕ} (p : Fin N → Fin 3 → R)
    (u v : Fin E → Fin N) (s : Fin E → R) (a b : Fin N) :
    Matrix (RigidityRow N E) (RigidityColumn N) R
  | .inl i, j => rigidityMatrix p u v s (.inl i) j
  | .inr (.inl e), j => rigidityMatrix p u v s (.inr (.inl e)) j
  | .inr (.inr k), j => if j = frameGaugeIndex a b k then 1 else 0

open Matrix

theorem frameRigidityMatrix_norm_row {N E : ℕ} (p η : Configuration 3 N)
    (u v : Fin E → Fin N) (s : Fin E → ℝ) (a b i : Fin N) :
    (frameRigidityMatrix (fun j k => p j k) u v s a b *ᵥ flattenConfiguration η) (.inl i) =
      inner ℝ (p i) (η i) :=
  rigidityMatrix_norm_row p η u v s i

theorem frameRigidityMatrix_contact_row {N E : ℕ} (p η : Configuration 3 N)
    (u v : Fin E → Fin N) (s : Fin E → ℝ) (a b : Fin N) (e : Fin E) :
    (frameRigidityMatrix (fun j k => p j k) u v s a b *ᵥ flattenConfiguration η) (.inr (.inl e)) =
      s e*(inner ℝ (p (u e)) (η (v e))+inner ℝ (p (v e)) (η (u e))) :=
  rigidityMatrix_contact_row p η u v s e

theorem frameRigidityMatrix_gauge_row {N E : ℕ} (p η : Configuration 3 N)
    (u v : Fin E → Fin N) (s : Fin E → ℝ) (a b : Fin N) (k : Fin 3) :
    (frameRigidityMatrix (fun j l => p j l) u v s a b *ᵥ flattenConfiguration η) (.inr (.inr k)) =
      flattenConfiguration η (frameGaugeIndex a b k) := by
  simp only [mulVec, dotProduct, frameRigidityMatrix, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem frame_inverse_row_value {N E : ℕ} (p η : Configuration 3 N)
    (u v : Fin E → Fin N) (s : Fin E → ℝ) (a b : Fin N)
    (B : Matrix (RigidityColumn N) (RigidityRow N E) ℝ)
    (hgauge : ∀ k, flattenConfiguration η (frameGaugeIndex a b k) = 0) (j : RigidityColumn N) :
    (B *ᵥ (frameRigidityMatrix (fun i k => p i k) u v s a b *ᵥ flattenConfiguration η)) j =
      (∑ i, B j (.inl i)*inner ℝ (p i) (η i))+
      (∑ e, B j (.inr (.inl e))*(s e*(inner ℝ (p (u e)) (η (v e))+
        inner ℝ (p (v e)) (η (u e))))) := by
  change (∑ k : RigidityRow N E, B j k*
    (frameRigidityMatrix (fun i l => p i l) u v s a b *ᵥ flattenConfiguration η) k) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [frameRigidityMatrix_norm_row, frameRigidityMatrix_contact_row,
    frameRigidityMatrix_gauge_row, hgauge, mul_zero, Finset.sum_const_zero, add_zero]

end LinePackings
