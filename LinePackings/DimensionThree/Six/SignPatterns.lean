module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# The normalized six-line sign matrices

Ten Boolean entries encode all possible edges on the five indices other than
the distinguished first index. A zero row sum means two positive and two
negative entries. The finite lemma below checks all 1024 encodings in the
kernel, finding one of the twelve unoriented cyclic orders starting at index 1.
-/

@[expose] public section

namespace LinePackings

/-- A symmetric sign matrix with its first row normalized to positive signs. -/
def sixSignMatrix (b : Fin 10 → Bool) : Matrix (Fin 6) (Fin 6) ℤ :=
  let s (i : Fin 10) : ℤ := if b i then 1 else -1
  !![0, 1, 1, 1, 1, 1;
     1, 0, s 0, s 1, s 2, s 3;
     1, s 0, 0, s 4, s 5, s 6;
     1, s 1, s 4, 0, s 7, s 8;
     1, s 2, s 5, s 7, 0, s 9;
     1, s 3, s 6, s 8, s 9, 0]

/-- The positive five-cycle 1–2–3–4–5–1, with distinguished index 0. -/
def sixCycleSigns : Matrix (Fin 6) (Fin 6) ℤ :=
  sixSignMatrix ![true, false, false, true, true, false, false, true, false, true]

private def cycleOrder : Fin 12 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 4],
    ![0, 1, 2, 4, 3, 5], ![0, 1, 2, 4, 5, 3],
    ![0, 1, 2, 5, 3, 4], ![0, 1, 2, 5, 4, 3],
    ![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 5, 4],
    ![0, 1, 3, 4, 2, 5], ![0, 1, 3, 5, 2, 4],
    ![0, 1, 4, 2, 3, 5], ![0, 1, 4, 3, 2, 5]]

private theorem cycleOrder_bijective : ∀ k, Function.Bijective (cycleOrder k) := by
  decide

private instance patternMatchDecidable (b : Fin 10 → Bool) (k : Fin 12) : Decidable
    (∀ i j, sixSignMatrix b (cycleOrder k i) (cycleOrder k j) = sixCycleSigns i j) :=
  @Nat.decidableForallFin 6 _ (fun i =>
    @Nat.decidableForallFin 6 _ (fun j =>
      Int.instDecidableEq (sixSignMatrix b (cycleOrder k i) (cycleOrder k j))
        (sixCycleSigns i j)))

private theorem checked_patterns : ∀ b : Fin 10 → Bool,
    (∀ i : Fin 5, ∑ j : Fin 5, sixSignMatrix b i.succ j.succ = 0) →
    ∃ k : Fin 12, ∀ i j, sixSignMatrix b (cycleOrder k i) (cycleOrder k j) =
      sixCycleSigns i j := by
  decide +kernel

/-- Every normalized sign pattern whose five interior row sums vanish is
equivalent, by a permutation, to the fixed five-cycle pattern. -/
theorem sixSignMatrix_equiv_cycle (b : Fin 10 → Bool)
    (h : ∀ i : Fin 5, ∑ j : Fin 5, sixSignMatrix b i.succ j.succ = 0) :
    ∃ e : Equiv.Perm (Fin 6), ∀ i j,
      sixSignMatrix b (e i) (e j) = sixCycleSigns i j := by
  obtain ⟨k, hk⟩ := checked_patterns b h
  exact ⟨Equiv.ofBijective (cycleOrder k) (cycleOrder_bijective k), hk⟩

end LinePackings
