module

public import LinePackings.Census.PolygonBudgetCount

/-! # Checking every eligible catalogue match during the disk traversal -/

@[expose] public section
namespace LinePackings.Census

/-- Terminal matches read the fresh name, ordered faces and signed contacts. -/
def catalogueState (fresh : ℕ) (faces : List (List ℕ)) (edges : List SignedEdge) : RawState :=
  ⟨[], fresh, faces, [], edges⟩

namespace PeelingCount

def uncovered (c : Config) (accept : RawState → Bool) (s : State) : Bool :=
  eligible c s && !accept (catalogueState s.nextVertex s.processedFaces s.contactEdges)

def uncoveredFrom (b : Bounds) (cycle depth : ℕ) (accept : RawState → Bool) (root : RawState) : Option ℕ := do
  let (c, s) ← prepare b cycle root
  countWhere c (uncovered c accept) depth s 0

/-- A zero count covers every actual reachable terminal disk, including completions
discarded by the polygon bound. Each retained leaf is checked in the same traversal. -/
theorem weight_or_accept_of_uncoveredFrom {b : Bounds} {cycle depth : ℕ} {accept : RawState → Bool}
    {s t : RawState} (hz : uncoveredFrom b cycle depth accept s = some 0)
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t)
    (ht : terminal t = true) :
    (∃ v < t.nextVertex - cycle, cornerWeight cycle t v ≤ 10) ∨
      accept (catalogueState t.nextVertex t.faces t.edges) = true := by
  cases hw : failsCornerWeight cycle t with
  | true => exact Or.inl (exists_le_cornerWeight_of_fails hw)
  | false =>
    right
    cases ha : accept (catalogueState t.nextVertex t.faces t.edges) with
    | true => rfl
    | false =>
      unfold uncoveredFrom prepare at hz
      by_cases hv : validRoot b cycle s = true
      · have hc : cycle ≤ b.order := by
          simp only [validRoot, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] at hv
          exact hv.2.1
        simp only [hv, ite_true] at hz
        let bad (r : RawState) := !failsCornerWeight cycle r &&
          !accept (catalogueState r.nextVertex r.faces r.edges)
        have hselect (f r) (h : Refines b cycle f r) : uncovered (config b cycle) accept f = bad r := by
          simp only [uncovered, bad, h.eligible_eq, h.fresh, h.processedFaces, h.contactEdges]
        change countWhere (config b cycle) (uncovered (config b cycle) accept) depth
          (load (config b cycle) s) 0 = some 0 at hz
        rw [countWhere_eq hc _ bad hselect (refines_load hv)] at hz
        simp only [Nat.zero_add, Option.map_id'] at hz
        obtain ⟨states, hcard, hall⟩ := FiniteSearch.finite_cover_of_countTree hz
        have hempty : states = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        obtain ⟨hpath, hterm, _⟩ := eligibleFrom_polygonBudget ⟨hp, ht, by simp [hw]⟩
        have hmem := hall t ⟨hpath, hterm, by simp [bad, hw, ha]⟩
        simp only [hempty, Finset.notMem_empty] at hmem
      · simp [hv] at hz

end PeelingCount

def catalogueCheck (b : Bounds) (cycle depth : ℕ) (accept : RawState → Bool) (s : RawState) : Bool :=
  if budgetBlocked b cycle s then true
  else if terminal s then failsCornerWeight cycle s || accept (catalogueState s.nextVertex s.faces s.edges)
  else PeelingCount.uncoveredFrom b cycle depth accept s == some 0

theorem weight_or_accept_of_catalogueCheck {b : Bounds} {cycle depth : ℕ} {accept : RawState → Bool}
    {s t : RawState} (h : catalogueCheck b cycle depth accept s = true)
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t)
    (ht : terminal t = true) :
    (∃ v < t.nextVertex - cycle, cornerWeight cycle t v ≤ 10) ∨
      accept (catalogueState t.nextVertex t.faces t.edges) = true := by
  unfold catalogueCheck at h
  split at h
  next hb => exact Or.inl (bad_terminal_of_budgetBlocked hb hp)
  next =>
    split at h
    next hs =>
      obtain rfl := FiniteSearch.eq_of_terminal_reachable hs hp
      exact (Bool.or_eq_true_iff.mp h).imp_left exists_le_cornerWeight_of_fails
    next => exact PeelingCount.weight_or_accept_of_uncoveredFrom (beq_iff_eq.mp h) hp ht

end LinePackings.Census
