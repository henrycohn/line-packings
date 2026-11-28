module

public import LinePackings.Census.CompleteSignedContacts
public import LinePackings.DimensionThree.Eleven.CommonNeighbors
import LinePackings.DimensionThree.Eleven.CoherenceBound
import Mathlib.Data.Finset.Card

/-! # Common neighbors of a partial signed contact graph

A neighbor is counted once for each projective label. The sign of its
two-edge path is the xor of its edge signs. All conclusions apply to every
subset of the realized contacts, including an intermediate census state.
-/

@[expose] public section

namespace LinePackings.Census

/-- Intermediate projective labels of two-edge paths of sign `s`. -/
def commonNeighbors {N : ℕ} (edge : Fin N → Fin N → Bool → Bool)
    (i j : Fin N) (s : Bool) : Finset (Fin N) :=
  Finset.univ.filter fun k => ∃ b : Bool, edge i k b = true ∧ edge j k (s.xor b) = true

theorem mem_commonNeighbors {N : ℕ} {edge : Fin N → Fin N → Bool → Bool}
    {i j k : Fin N} {s : Bool} :
    k ∈ commonNeighbors edge i j s ↔ ∃ b : Bool, edge i k b = true ∧ edge j k (s.xor b) = true := by
  simp only [commonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Either sign has at most one common neighbor if the opposite sign occurs.
Only the soundness of the recorded edges is required. -/
theorem card_commonNeighbors_le_one {N : ℕ} {X : Configuration 3 N}
    (hX : IsLinePacking X) (hc : 69/100 < coherence X)
    {edge : Fin N → Fin N → Bool → Bool}
    (hreal : ∀ i j b, edge i j b = true → contactMatrix X i j = some b)
    {i j : Fin N} {s : Bool} (hopp : (commonNeighbors edge i j (!s)).Nonempty) :
    (commonNeighbors edge i j s).card ≤ 1 := by
  have hc0 : 0 < coherence X := (by norm_num : (0:ℝ) < 69/100).trans hc
  have lifts {k : Fin N} {t : Bool} (h : k ∈ commonNeighbors edge i j t) :
      ∃ b, (liftedContactGraph X).Adj (i,false) (k,b) ∧
        (liftedContactGraph X).Adj (j,t) (k,b) := by
    obtain ⟨b, hi, hj⟩ := mem_commonNeighbors.mp h
    exact ⟨b, (contactMatrix_some_iff_positive_lift X hX.1 hc0 i k b).mp (hreal _ _ _ hi),
      (liftedContactGraph_adj_iff_contactMatrix X hX.1 hc0 (j,t) (k,b)).mpr (hreal _ _ _ hj)⟩
  obtain ⟨z,hz⟩ := hopp
  obtain ⟨bz, hiz, hjz⟩ := lifts hz
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ba, hia, hja⟩ := lifts ha
  obtain ⟨bb, hib, hjb⟩ := lifts hb
  exact congrArg Prod.fst (eq_of_mixed_contact_paths hX hc hia hja.symm hib hjb.symm hiz hjz.symm)

/-- With both signs present the partial graph has exactly two common
neighbors, one of each sign. -/
theorem card_commonNeighbors_union_eq_two {N : ℕ} {X : Configuration 3 N}
    (hX : IsLinePacking X) (hc : 69/100 < coherence X)
    {edge : Fin N → Fin N → Bool → Bool}
    (hreal : ∀ i j b, edge i j b = true → contactMatrix X i j = some b)
    {i j : Fin N} (hp : (commonNeighbors edge i j false).Nonempty)
    (hm : (commonNeighbors edge i j true).Nonempty) :
    ((commonNeighbors edge i j false) ∪ (commonNeighbors edge i j true)).card = 2 := by
  have disj : Disjoint (commonNeighbors edge i j false) (commonNeighbors edge i j true) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨a, hai, haj⟩ := mem_commonNeighbors.mp hk
    obtain ⟨b, hbi, hbj⟩ := mem_commonNeighbors.mp hk'
    have he := Option.some.inj ((hreal _ _ _ hai).symm.trans (hreal _ _ _ hbi))
    have hf := Option.some.inj ((hreal _ _ _ haj).symm.trans (hreal _ _ _ hbj))
    subst b
    cases a <;> contradiction
  have hp₁ := card_commonNeighbors_le_one hX hc hreal (s := false) hm
  have hm₁ := card_commonNeighbors_le_one hX hc hreal (s := true) hp
  rw [Finset.card_union_of_disjoint disj]
  have := Finset.card_pos.mpr hp
  have := Finset.card_pos.mpr hm
  omega

/-- The test on the unordered pairs of a literal disk state. -/
def storedContact {N : ℕ} (edges : List SignedEdge) (i j : Fin N) (b : Bool) : Bool :=
  edges.contains (signedEdge i.val j.val b)

theorem RealizesContactEdges.commonNeighbors_eq_two {X : Configuration 3 11}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    (hX : IsLinePacking X) {i j : Fin 11}
    (hp : (commonNeighbors (storedContact edges) i j false).Nonempty)
    (hm : (commonNeighbors (storedContact edges) i j true).Nonempty) :
    ((commonNeighbors (storedContact edges) i j false) ∪
      (commonNeighbors (storedContact edges) i j true)).card = 2 := by
  have hc := eleven_coherence_gt_69_div_100 X hX.1
  apply card_commonNeighbors_union_eq_two hX hc _ hp hm
  intro u v b he
  apply (contactMatrix_some_iff_positive_lift X hX.1 ((by norm_num : (0:ℝ) < 69/100).trans hc) u v b).mpr
  apply hreal.lifted_adj_of_mem_signedEdge
  simpa only [Prod.fst, Prod.snd, Bool.false_xor] using (List.contains_iff_mem.mp he)

end LinePackings.Census
