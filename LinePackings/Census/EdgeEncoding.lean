module

public import LinePackings.Census.OrderedPairs
public import LinePackings.Census.NameEncoding
import Mathlib.Data.Nat.Basic

/-! # The literal signed edge code used by addEdge

The formula applies the existing quotient and sheet operations to an
unordered raw endpoint pair. Sorting raw names before encoding preserves
exactly the existing addEdge signed-edge formula.
-/

@[expose] public section

namespace LinePackings.Census

def edgeCode (cycle : ℕ) (edge : ℕ × ℕ) : SignedEdge :=
  signedEdge (quotient cycle edge.1) (quotient cycle edge.2)
    ((sheet cycle edge.1).xor (sheet cycle edge.2))

theorem edgeCode_def (cycle : ℕ) (edge : ℕ × ℕ) :
    edgeCode cycle edge = signedEdge (quotient cycle edge.1) (quotient cycle edge.2)
      ((sheet cycle edge.1).xor (sheet cycle edge.2)) := rfl

theorem edgeCode_orderedPair (cycle a b : ℕ) :
    edgeCode cycle (orderedPair a b) =
      signedEdge (quotient cycle a) (quotient cycle b) ((sheet cycle a).xor (sheet cycle b)) := by
  by_cases h : a ≤ b
  · simp only [edgeCode,orderedPair,Nat.min_eq_left h,Nat.max_eq_right h]
  · have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    simp only [edgeCode,orderedPair,Nat.min_eq_right hba,Nat.max_eq_left hba]
    rw [Bool.xor_comm,signedEdge_comm]

theorem signedEdge_endpoints (a b : ℕ) (s : Bool) :
    orderedPair (signedEdge a b s).first (signedEdge a b s).second = orderedPair a b := by
  apply Prod.ext
  · change min (min a b) (max a b) = min a b
    exact Nat.min_eq_left ((Nat.le_trans (Nat.min_le_left a b) (Nat.le_max_left a b)))
  · change max (min a b) (max a b) = max a b
    exact Nat.max_eq_right ((Nat.le_trans (Nat.min_le_left a b) (Nat.le_max_left a b)))

theorem edgeCode_endpoints (cycle a b : ℕ) :
    orderedPair (edgeCode cycle (orderedPair a b)).first
        (edgeCode cycle (orderedPair a b)).second =
      orderedPair (quotient cycle a) (quotient cycle b) := by
  rw [edgeCode_orderedPair,signedEdge_endpoints]

end LinePackings.Census
