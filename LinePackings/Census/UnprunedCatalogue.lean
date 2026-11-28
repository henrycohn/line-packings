module

public import LinePackings.Census.StreamingCatalogue

/-! # Checking every terminal disk for the longer starting cycles -/

@[expose] public section
namespace LinePackings.Census.PeelingCount

def missed (accept : RawState → Bool) (s : State) : Bool :=
  !accept (catalogueState s.nextVertex s.processedFaces s.contactEdges)

/-- Longer starting cycles can be exhausted without any geometric weight test. -/
def countMissed (c : Config) (accept : RawState → Bool) : ℕ → State → ℕ → Option ℕ
  | 0, s, acc => if s.regions.isEmpty then some (acc + (missed accept s).toNat) else none
  | n+1, s, acc =>
    if s.regions.isEmpty then some (acc + (missed accept s).toNat)
    else foldChildren c (fun a _ child => countMissed c accept n child a) acc s

def missedFrom (b : Bounds) (cycle depth : ℕ) (accept : RawState → Bool) (s : RawState) : Option ℕ := do
  let (c, fast) ← prepare b cycle s
  countMissed c accept depth fast 0

private theorem countMissed_eq {b : Bounds} {cycle : ℕ} (hc : cycle ≤ b.order)
    (accept : RawState → Bool) {f : State} {s : RawState} (h : Refines b cycle f s) (d acc : ℕ) :
    countMissed (config b cycle) accept d f acc =
      (FiniteSearch.countTree terminal (children b cycle)
        (fun t => !accept (catalogueState t.nextVertex t.faces t.edges)) d s).map (acc + ·) := by
  induction d generalizing f s acc with
  | zero =>
    have hh : f.regions.isEmpty = terminal s := congrArg List.isEmpty h.regions
    cases ht : terminal s <;> simp [countMissed, FiniteSearch.countTree, hh, ht, missed,
      h.fresh, h.processedFaces, h.contactEdges]
  | succ d ih =>
    have hh : f.regions.isEmpty = terminal s := congrArg List.isEmpty h.regions
    let count := FiniteSearch.countTree terminal (children b cycle)
      (fun t => !accept (catalogueState t.nextVertex t.faces t.edges)) d
    cases ht : terminal s with
    | false =>
      simp only [countMissed, hh, ht, Bool.false_eq_true, ite_false,
        FiniteSearch.countTree]
      rw [foldChildren_eq_fold hc h (fun a child => countMissed (config b cycle) accept d child a)
        (fun a r => (count r).map (a + ·)) (fun a _ _ hr => ih hr a) acc]
      cases children b cycle s with
      | none => rfl
      | some xs => exact foldlM_eq_sumCounts count xs acc
    | true =>
      simp only [countMissed, hh, ht, ite_true, FiniteSearch.countTree,
        missed, h.fresh, h.processedFaces, h.contactEdges, Option.map_some]

private theorem each_zero_of_sum {α : Type} {f : α → Option ℕ} {xs : List α}
    (h : FiniteSearch.sumCounts f xs = some 0) : ∀ x ∈ xs, f x = some 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [FiniteSearch.sumCounts, hx] at h
    | some a =>
      cases ht : FiniteSearch.sumCounts f xs with
      | none => simp [FiniteSearch.sumCounts, hx, ht] at h
      | some b =>
        obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by simpa [FiniteSearch.sumCounts, hx, ht] using h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ih ht _ hy

private theorem checkTree_of_no_misses {α : Type} (t : α → Bool) (c : α → Option (List α))
    (a : α → Bool) {d : ℕ} {s : α} (h : FiniteSearch.countTree t c (fun x => !a x) d s = some 0) :
    FiniteSearch.checkTree t c a d s = true := by
  induction d generalizing s with
  | zero => cases ht : t s <;> cases ha : a s <;> simp [FiniteSearch.countTree, FiniteSearch.checkTree, ht, ha] at *
  | succ d ih =>
    cases ht : t s with
    | true => cases ha : a s <;> simp [FiniteSearch.countTree, FiniteSearch.checkTree, ht, ha] at *
    | false =>
      cases hc : c s with
      | none => simp [FiniteSearch.countTree, ht, hc] at h
      | some xs =>
        simp only [FiniteSearch.countTree, ht, Bool.false_eq_true, ite_false, hc, Option.bind_some] at h
        simp only [FiniteSearch.checkTree, ht, Bool.false_eq_true, ite_false, hc, List.all_eq_true]
        exact fun x hx => ih (each_zero_of_sum h x hx)

theorem checkTree_of_missedFrom {b : Bounds} {cycle depth : ℕ} {accept : RawState → Bool}
    {s : RawState} (hz : missedFrom b cycle depth accept s = some 0) :
    FiniteSearch.checkTree terminal (children b cycle)
      (fun t => accept (catalogueState t.nextVertex t.faces t.edges)) depth s = true := by
  apply checkTree_of_no_misses
  unfold missedFrom prepare at hz
  by_cases hv : validRoot b cycle s = true
  · have hc : cycle ≤ b.order := by
      simp only [validRoot, Bool.and_eq_true_iff, decide_eq_true_eq, and_assoc] at hv
      exact hv.2.1
    simp only [hv, ite_true] at hz
    change countMissed (config b cycle) accept depth (load (config b cycle) s) 0 = some 0 at hz
    rw [countMissed_eq hc _ (refines_load hv)] at hz
    simpa only [Nat.zero_add, Option.map_id'] using hz
  · simp [hv] at hz

theorem accept_of_missedFrom {b : Bounds} {cycle depth : ℕ} {accept : RawState → Bool}
    {s t : RawState} (hz : missedFrom b cycle depth accept s = some 0)
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t)
    (ht : terminal t = true) : accept (catalogueState t.nextVertex t.faces t.edges) = true :=
  FiniteSearch.accept_of_checkTree (b := t)
    (accept := fun r => accept (catalogueState r.nextVertex r.faces r.edges))
    (checkTree_of_missedFrom hz) hp ht

end LinePackings.Census.PeelingCount
