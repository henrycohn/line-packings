module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Unoriented line packings

A configuration is a labelled list of vectors in real Euclidean space.
A line packing consists of unit vectors, with no two equal up to sign.
Coherence is the largest absolute inner product of distinct representatives;
the maximum of an empty set of pairs is zero.
-/

@[expose] public section

namespace LinePackings

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Configuration (d N : ℕ) := Fin N → Space d

def IsLinePacking {d N : ℕ} (X : Configuration d N) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧
  (∀ i j, i ≠ j → X i ≠ X j ∧ X i ≠ -X j)

noncomputable abbrev gram {d N : ℕ} (X : Configuration d N) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.gram ℝ X

noncomputable def coherence {d N : ℕ} (X : Configuration d N) : ℝ :=
  ((Finset.univ.filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).sup
    (fun p => ‖inner ℝ (X p.1) (X p.2)‖₊) : NNReal)

def Congruent {d N : ℕ} (X Y : Configuration d N) : Prop :=
  ∃ (U : Space d ≃ₗᵢ[ℝ] Space d) (e : Equiv.Perm (Fin N)) (ε : Fin N → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, Y i = ε i • U (X (e i))

def GramMatches {d N : ℕ} (X : Configuration d N)
    (G : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∃ (e : Equiv.Perm (Fin N)) (ε : Fin N → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i j, inner ℝ (X (e i)) (X (e j)) = ε i * ε j * G i j

def coherenceSpectrum (d N : ℕ) : Set ℝ :=
  {c | ∃ X : Configuration d N, IsLinePacking X ∧ coherence X = c}

theorem coherence_nonneg {d N : ℕ} (X : Configuration d N) :
    0 ≤ coherence X :=
  NNReal.coe_nonneg _

theorem congruent_refl {d N : ℕ} (X : Configuration d N) : Congruent X X := by
  refine ⟨LinearIsometryEquiv.refl ℝ (Space d), Equiv.refl _, fun _ => 1, ?_, ?_⟩
  · intro i
    exact Or.inl rfl
  · intro i
    simp

end LinePackings
