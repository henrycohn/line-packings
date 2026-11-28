module

public import LinePackings.Geometry.Spherical.SphericalCoordinates
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Norm, signed-contact, and rotation-gauge rows of the rigidity matrix -/

@[expose] public section

namespace LinePackings

abbrev RigidityColumn (N : ℕ) := Fin N × Fin 3
abbrev RigidityRow (N E : ℕ) := Fin N ⊕ (Fin E ⊕ Fin 3)

def crossRows {R : Type*} [Ring R] (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  ![![0, -p 2, p 1], ![p 2, 0, -p 0], ![-p 1, p 0, 0]]

def rigidityMatrix {R : Type*} [Ring R] {N E : ℕ} (p : Fin N → Fin 3 → R)
    (u v : Fin E → Fin N) (s : Fin E → R) :
    Matrix (RigidityRow N E) (RigidityColumn N) R
  | .inl i, j => if j.1 = i then p i j.2 else 0
  | .inr (.inl e), j => s e *
      ((if j.1 = u e then p (v e) j.2 else 0)+
       (if j.1 = v e then p (u e) j.2 else 0))
  | .inr (.inr k), j => crossRows (p j.1) k j.2

theorem rigidityMatrix_cast_affine {N E : ℕ} (p₀ p₁ : Fin N → Fin 3 → ℤ)
    (u v : Fin E → Fin N) (s : Fin E → ℤ) (x : ℝ) :
    rigidityMatrix (fun i k => (p₀ i k : ℝ)+(p₁ i k : ℝ)*x) u v (fun e => (s e : ℝ)) =
      fun i j => (rigidityMatrix (R := ℤ) p₀ u v s i j : ℝ)+
        (rigidityMatrix (R := ℤ) p₁ u v s i j : ℝ)*x := by
  funext i j
  rcases i with i | e | k
  · simp only [rigidityMatrix]
    split_ifs <;> simp
  · simp only [rigidityMatrix]
    split_ifs <;> push_cast <;> ring
  · rcases j with ⟨i, l⟩
    fin_cases k <;> fin_cases l <;> simp [rigidityMatrix, crossRows] <;> ring

noncomputable def flattenConfiguration {N : ℕ} (η : Configuration 3 N) :
    RigidityColumn N → ℝ := fun j => η j.1 j.2

open Matrix

theorem rigidityMatrix_norm_row {N E : ℕ} (p η : Configuration 3 N)
    (u v : Fin E → Fin N) (s : Fin E → ℝ) (i : Fin N) :
    (rigidityMatrix (fun j k => p j k) u v s *ᵥ flattenConfiguration η) (.inl i) =
      inner ℝ (p i) (η i) := by
  simp [mulVec, dotProduct, rigidityMatrix, flattenConfiguration, Fintype.sum_prod_type,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_ite_irrel, ite_mul, mul_comm]

theorem rigidityMatrix_contact_row {N E : ℕ} (p η : Configuration 3 N)
    (u v : Fin E → Fin N) (s : Fin E → ℝ) (e : Fin E) :
    (rigidityMatrix (fun j k => p j k) u v s *ᵥ flattenConfiguration η) (.inr (.inl e)) =
      s e*(inner ℝ (p (u e)) (η (v e))+inner ℝ (p (v e)) (η (u e))) := by
  simp only [mulVec, dotProduct, rigidityMatrix, flattenConfiguration,
    Fintype.sum_prod_type, mul_assoc, add_mul, ite_mul, zero_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm, add_comm]

theorem rigidityMatrix_gauge_row {N E : ℕ} (p η : Configuration 3 N)
    (u v : Fin E → Fin N) (s : Fin E → ℝ) (k : Fin 3) :
    (rigidityMatrix (fun j l => p j l) u v s *ᵥ flattenConfiguration η) (.inr (.inr k)) =
      ∑ i, (![p i 1*η i 2-p i 2*η i 1, p i 2*η i 0-p i 0*η i 2,
        p i 0*η i 1-p i 1*η i 0] : Fin 3 → ℝ) k := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases k <;> simp [rigidityMatrix, crossRows, flattenConfiguration, Fin.sum_univ_succ] <;> ring

end LinePackings
