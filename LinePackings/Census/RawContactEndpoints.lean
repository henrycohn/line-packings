module

public import LinePackings.Census.SignedEdgeRealizations

/-! # A realized raw code supplies its actual finite contact endpoints -/

public section

namespace LinePackings.Census

theorem exists_contact_endpoints_of_edgeCode {d N cycle : ℕ} {X : Configuration d N}
    (a b : ℕ) (hreal : RealizesContactEdges X [edgeCode cycle (orderedPair a b)]) :
    ∃ u v : Fin N, u.val = quotient cycle a ∧ v.val = quotient cycle b ∧ u ≠ v ∧
      inner ℝ (X u) (X v) = if (sheet cycle a).xor (sheet cycle b) then -coherence X else coherence X := by
  rw [edgeCode_orderedPair] at hreal
  obtain ⟨i,j,hi,hj,hij,hInner⟩ := hreal _ (List.mem_singleton_self _)
  change min (quotient cycle a) (quotient cycle b) = i.val at hi
  change max (quotient cycle a) (quotient cycle b) = j.val at hj
  by_cases h : quotient cycle a ≤ quotient cycle b
  · rw [Nat.min_eq_left h] at hi
    rw [Nat.max_eq_right h] at hj
    exact ⟨i,j,hi.symm,hj.symm,hij,hInner⟩
  · have h' : quotient cycle b ≤ quotient cycle a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [Nat.min_eq_right h'] at hi
    rw [Nat.max_eq_left h'] at hj
    exact ⟨j,i,hj.symm,hi.symm,hij.symm,(real_inner_comm _ _).trans hInner⟩

theorem exists_positive_contact_of_edgeCode {d N cycle : ℕ} {X : Configuration d N}
    (a b : ℕ) (hreal : RealizesContactEdges X [edgeCode cycle (orderedPair a b)]) :
    ∃ u v : Fin N, u.val = quotient cycle a ∧ v.val = quotient cycle b ∧
      (liftedContactGraph X).Adj (u,false) (v,(sheet cycle a).xor (sheet cycle b)) := by
  obtain ⟨u,v,hu,hv,hne,hInner⟩ := exists_contact_endpoints_of_edgeCode a b hreal
  refine ⟨u,v,hu,hv,?_⟩
  simpa only [Bool.false_xor] using lifted_adj_of_signed_inner hne
    ((sheet cycle a).xor (sheet cycle b)) false hInner

end LinePackings.Census
