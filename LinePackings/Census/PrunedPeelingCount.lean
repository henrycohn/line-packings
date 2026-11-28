module

public import LinePackings.Census.SealedCornerPruning
public import LinePackings.Census.PeelingCountSound

/-! # Counting eligible disk completions with sealed-corner pruning -/

@[expose] public section
namespace LinePackings.Census

def prunedTerminal (cycle : ℕ) (s : RawState) : Bool := terminal s || failsClosedVertex cycle s

private theorem unblocked_to_eligible {b : Bounds} {cycle : ℕ} {s t : RawState}
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t)
    (hg : (!failsCornerWeight cycle t) = true) : failsClosedVertex cycle s = false := by
  cases h : failsClosedVertex cycle s with
  | false => rfl
  | true =>
    obtain ⟨v,hv,hw⟩ := bad_terminal_of_closed h hp
    have bad : failsCornerWeight cycle t = true :=
      List.any_eq_true.mpr ⟨v,List.mem_range.mpr hv,decide_eq_true hw⟩
    simp only [bad,Bool.not_true,Bool.false_eq_true] at hg

theorem eligibleFrom_pruned {b : Bounds} {cycle : ℕ} {s t : RawState}
    (h : FiniteSearch.EligibleFrom terminal (children b cycle) (fun s => !failsCornerWeight cycle s) s t) :
    FiniteSearch.EligibleFrom (prunedTerminal cycle) (children b cycle) (fun s => !failsCornerWeight cycle s) s t := by
  obtain ⟨hp,ht,hg⟩ := h
  refine ⟨?_,by simp only [prunedTerminal,ht,Bool.true_or],hg⟩
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hab hbt ih =>
    have hn := unblocked_to_eligible (Relation.ReflTransGen.head hab hbt) hg
    exact .head ⟨by simp only [prunedTerminal,hab.1,hn,Bool.or_self],hab.2⟩ ih

namespace PeelingCount

def blocked (c : Config) (fast : State) : Bool :=
  let frontier := frontierMask c fast.regions
  (List.range (fast.nextVertex-c.cycle)).any fun v =>
    !frontier.testBit v && decide (row fast.weights v ≤ 10)

theorem Refines.blocked_eq {b : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : Refines b cycle fast raw) : blocked (config b cycle) fast = failsClosedVertex cycle raw := by
  unfold blocked failsClosedVertex
  rw [h.fresh,h.regions]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_true_eq,
    show (config b cycle).cycle = cycle from rfl]
  constructor <;> rintro ⟨v,hv,hoff,hw⟩
  all_goals
    have hv' : v < b.order := by have := h.freshBounded; omega
    simp only [testBit_frontier b cycle _ h.regionsBounded] at *
    exact ⟨v,hv,hoff,by simpa only [h.weight hv'] using hw⟩

def prunedCount (c : Config) : ℕ → State → ℕ → Option ℕ
  | 0, s, a => if s.regions.isEmpty || blocked c s then some (a + (eligible c s).toNat) else none
  | d+1, s, a => if s.regions.isEmpty || blocked c s then some (a + (eligible c s).toNat)
    else foldChildren c (fun acc _ child => prunedCount c d child acc) a s

def prunedFrom (b : Bounds) (cycle depth : ℕ) (s : RawState) : Option ℕ := do
  let (c,a) ← prepare b cycle s
  prunedCount c depth a 0

theorem prunedCount_eq {b : Bounds} {cycle : ℕ} (hc : cycle ≤ b.order)
    {fast : State} {raw : RawState} (h : Refines b cycle fast raw) (depth acc : ℕ) :
    prunedCount (config b cycle) depth fast acc =
      (FiniteSearch.countTree (prunedTerminal cycle) (children b cycle) (fun s => !failsCornerWeight cycle s)
        depth raw).map (acc + ·) := by
  induction depth generalizing fast raw acc with
  | zero =>
    have hh : (fast.regions.isEmpty || blocked (config b cycle) fast) = prunedTerminal cycle raw := by
      rw [h.regions,h.blocked_eq]; rfl
    simp only [prunedCount,FiniteSearch.countTree,hh,h.eligible_eq]
    split <;> rfl
  | succ depth ih =>
    let count := FiniteSearch.countTree (prunedTerminal cycle) (children b cycle)
      (fun s => !failsCornerWeight cycle s) depth
    have hh : (fast.regions.isEmpty || blocked (config b cycle) fast) = prunedTerminal cycle raw := by
      rw [h.regions,h.blocked_eq]; rfl
    cases ht : prunedTerminal cycle raw
    · simp only [prunedCount,hh,FiniteSearch.countTree,ht,Bool.false_eq_true,ite_false]
      rw [foldChildren_eq_fold hc h (fun a s => prunedCount (config b cycle) depth s a)
        (fun a r => (count r).map (a + ·)) (fun a _ _ h' => ih h' a) acc]
      cases children b cycle raw with
      | none => rfl
      | some xs => exact foldlM_eq_sumCounts count xs acc
    · simp only [prunedCount,hh,FiniteSearch.countTree,ht,ite_true,h.eligible_eq,Option.map_some]

theorem finite_cover_of_prunedFrom {b : Bounds} {cycle depth count : ℕ} {s : RawState}
    (h : prunedFrom b cycle depth s = some count) :
    ∃ states : Finset RawState, states.card ≤ count ∧
      ∀ t, FiniteSearch.EligibleFrom terminal (children b cycle) (fun a => !failsCornerWeight cycle a) s t →
        t ∈ states := by
  unfold prunedFrom prepare at h
  by_cases hv : validRoot b cycle s = true
  · have hc : cycle ≤ b.order := by
      simp only [validRoot,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at hv
      exact hv.2.1
    simp only [hv,ite_true] at h
    change prunedCount (config b cycle) depth (load (config b cycle) s) 0 = some count at h
    rw [prunedCount_eq hc (refines_load hv)] at h
    simp only [Nat.zero_add,Option.map_id'] at h
    obtain ⟨states,hsize,hcov⟩ := FiniteSearch.finite_cover_of_countTree h
    exact ⟨states,hsize,fun t ht => hcov t (eligibleFrom_pruned ht)⟩
  · simp only [hv,Bool.false_eq_true,ite_false] at h
    contradiction

end PeelingCount
end LinePackings.Census
