module

public import LinePackings.Census.Peeling
public import LinePackings.Geometry.Contact.LiftedContacts
public import LinePackings.Geometry.Contact.PackingContacts
import Mathlib.Tactic.Linarith

/-!
# Literal signed contact lists and their actual lifted edges

The realization predicate checks every stored edge, including its finite
labels, distinct endpoints and actual signed scalar product. The canonical
list is produced from the configuration's attained contact pairs. It chooses
the negative flag exactly when the scalar product is negative; at coherence
zero this is still a sound partial lifted graph, without claiming both signs
are encoded.
-/

@[expose] public section

namespace LinePackings.Census

def encodeLiftedVertex {N : ℕ} (u : LiftedVertex N) : ℕ × Bool := (u.1.val, u.2)

theorem encodeLiftedVertex_injective {N : ℕ} :
    Function.Injective (encodeLiftedVertex (N := N)) := by
  intro u v h
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst h)
  · exact congrArg (fun p : ℕ × Bool => p.2) h

/-- Soundness of the stored edges only. This does not assert completeness,
absence of repeated records, a rotation system, or reachability in the census. -/
def RealizesContactEdges {d N : ℕ} (X : Configuration d N) (edges : List SignedEdge) : Prop :=
  ∀ e ∈ edges, ∃ i j : Fin N, e.first = i.val ∧ e.second = j.val ∧ i ≠ j ∧
    inner ℝ (X i) (X j) = if e.negative then -coherence X else coherence X

noncomputable def actualContactEdges {d N : ℕ} (X : Configuration d N) : List SignedEdge :=
  (contactsAt X (coherence X)).toList.map fun p =>
    ⟨p.val.1.val, p.val.2.val, decide (inner ℝ (X p.val.1) (X p.val.2) < 0)⟩

theorem realizes_actualContactEdges {d N : ℕ} (X : Configuration d N) :
    RealizesContactEdges X (actualContactEdges X) := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  have hcontact := mem_contactsAt.mp (Finset.mem_toList.mp hp)
  refine ⟨p.val.1, p.val.2, rfl, rfl, ne_of_lt p.property, ?_⟩
  dsimp only
  by_cases hneg : inner ℝ (X p.val.1) (X p.val.2) < 0
  · rw [abs_of_neg hneg] at hcontact
    have h : inner ℝ (X p.val.1) (X p.val.2) = -coherence X := by linarith only [hcontact]
    simpa [hneg] using h
  · have hnonneg := le_of_not_gt hneg
    rw [abs_of_nonneg hnonneg] at hcontact
    simpa [hneg] using hcontact

theorem lifted_adj_of_signed_inner {d N : ℕ} {X : Configuration d N} {i j : Fin N}
    (hij : i ≠ j) (negative sheet : Bool)
    (hcontact : inner ℝ (X i) (X j) = if negative then -coherence X else coherence X) :
    (liftedContactGraph X).Adj (i, sheet) (j, sheet.xor negative) := by
  refine ⟨fun h => hij (congrArg Prod.fst h), ?_⟩
  cases negative <;> cases sheet <;> simp_all [liftedPoint]

theorem mem_liftNeighbors_iff (edges : List SignedEdge) (u w : ℕ × Bool) :
    w ∈ liftNeighbors edges u ↔ ∃ e ∈ edges,
      (e.first = u.1 ∧ w = (e.second, u.2.xor e.negative)) ∨
      (e.second = u.1 ∧ w = (e.first, u.2.xor e.negative)) := by
  simp only [liftNeighbors, List.mem_flatMap, List.mem_append]
  apply exists_congr
  intro e
  apply and_congr_right
  intro _
  by_cases hfirst : e.first = u.1 <;> by_cases hsecond : e.second = u.1 <;>
    simp [hfirst, hsecond]

theorem exists_lifted_neighbor_of_mem {d N : ℕ} {X : Configuration d N}
    {edges : List SignedEdge} (hreal : RealizesContactEdges X edges)
    (u : LiftedVertex N) {w : ℕ × Bool}
    (hw : w ∈ liftNeighbors edges (encodeLiftedVertex u)) :
    ∃ v : LiftedVertex N, encodeLiftedVertex v = w ∧ (liftedContactGraph X).Adj u v := by
  rcases u with ⟨a, sheet⟩
  obtain ⟨e, he, hstep⟩ := (mem_liftNeighbors_iff _ _ _).mp hw
  obtain ⟨i, j, hfirst, hsecond, hij, hcontact⟩ := hreal e he
  rcases hstep with ⟨hsource, htarget⟩ | ⟨hsource, htarget⟩
  · have hai : a = i := Fin.ext (hsource.symm.trans hfirst)
    subst a
    refine ⟨(j, sheet.xor e.negative), ?_, lifted_adj_of_signed_inner hij _ _ hcontact⟩
    simpa only [encodeLiftedVertex, hsecond] using htarget.symm
  · have haj : a = j := Fin.ext (hsource.symm.trans hsecond)
    subst a
    refine ⟨(i, sheet.xor e.negative), ?_,
      lifted_adj_of_signed_inner hij.symm _ _ ((real_inner_comm _ _).trans hcontact)⟩
    simpa only [encodeLiftedVertex, hfirst] using htarget.symm

end LinePackings.Census
