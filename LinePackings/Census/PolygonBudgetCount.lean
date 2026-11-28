module

public import LinePackings.Census.PolygonBudget
public import LinePackings.Census.PrunedMarkedCoverage

/-! # Streaming counts with a certified residual polygon budget -/

@[expose] public section
namespace LinePackings.Census

def budgetBlocked (b : Bounds) (cycle : ℕ) (s : RawState) :=
  if b.order+cycle ≤ s.nextVertex then failsPolygonBudget b cycle s else failsClosedVertex cycle s

def budgetTerminal (b : Bounds) (cycle : ℕ) (s : RawState) := terminal s || budgetBlocked b cycle s

theorem bad_terminal_of_budgetBlocked {b : Bounds} {cycle : ℕ} {s t : RawState} (h : budgetBlocked b cycle s = true)
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t) :
    ∃ v < t.nextVertex-cycle, cornerWeight cycle t v ≤ 10 := by
  unfold budgetBlocked at h
  split at h
  · exact bad_terminal_of_polygon h hp
  · exact bad_terminal_of_closed h hp

theorem eligibleFrom_polygonBudget {b : Bounds} {cycle : ℕ} {s t : RawState}
    (h : FiniteSearch.EligibleFrom terminal (children b cycle) (fun s => !failsCornerWeight cycle s) s t) :
    FiniteSearch.EligibleFrom (budgetTerminal b cycle) (children b cycle) (fun s => !failsCornerWeight cycle s) s t := by
  obtain ⟨hp,ht,hg⟩ := h
  refine ⟨?_,by simp only [budgetTerminal,ht,Bool.true_or],hg⟩
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hab hbt ih =>
    rename_i a c
    cases hb : budgetBlocked b cycle a with
    | false => exact .head ⟨by simp only [budgetTerminal,hab.1,hb,Bool.or_self],hab.2⟩ ih
    | true =>
      obtain ⟨v,hv,hw⟩ := bad_terminal_of_budgetBlocked hb (Relation.ReflTransGen.head hab hbt)
      have bad : failsCornerWeight cycle t = true :=
        List.any_eq_true.mpr ⟨v,List.mem_range.mpr hv,decide_eq_true hw⟩
      simp only [bad,Bool.not_true,Bool.false_eq_true] at hg

namespace PeelingCount

def masses (c : Config) (regions : List (List ℕ)) : List (ℕ × ℕ) :=
  regions.map fun f => (frontierMask c [f],f.length-2)

def massAt (scores : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (scores.map (fun e => if e.1.testBit v then e.2 else 0)).sum

def blockedByBudget (c : Config) (s : State) : Bool :=
  if c.bounds.order+c.cycle ≤ s.nextVertex then
    let scores := masses c s.regions
    (List.range (s.nextVertex-c.cycle)).any (fun v => decide (row s.weights v + 2*massAt scores v ≤ 10))
  else blocked c s

private theorem massAt_eq (b : Bounds) (cycle : ℕ) (regions : List (List ℕ))
    (h : ∀ f ∈ regions, ∀ a ∈ f, a < b.order+cycle) (v : ℕ) :
    massAt (masses (config b cycle) regions) v = polygonMass cycle v regions := by
  unfold massAt masses polygonMass
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  have hnames : ∀ w ∈ [f], ∀ a ∈ w, a < b.order+cycle := by
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact h _ hf
  simp only [Function.comp_apply,testBit_frontier b cycle [f] hnames v,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem Refines.blockedByBudget_eq {b : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : Refines b cycle fast raw) : blockedByBudget (config b cycle) fast = budgetBlocked b cycle raw := by
  unfold blockedByBudget budgetBlocked
  simp only [h.fresh,show (config b cycle).cycle = cycle from rfl,show (config b cycle).bounds = b from rfl]
  by_cases full : b.order+cycle ≤ raw.nextVertex
  · simp only [full,ite_true,failsPolygonBudget,decide_true,Bool.true_and,h.regions]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq,polygonBudget,massAt_eq _ _ _ h.regionsBounded]
    constructor <;> rintro ⟨v,hv,hw⟩
    all_goals
      have ht : v < b.order := by have := h.freshBounded; omega
      refine ⟨v,hv,?_⟩
      simp only [h.weight ht] at *
      first | exact decide_eq_true hw | exact of_decide_eq_true hw
  · simpa only [full,ite_false] using h.blocked_eq

def countWhere (c : Config) (select : State → Bool) : ℕ → State → ℕ → Option ℕ
  | 0, s, a => if s.regions.isEmpty || blockedByBudget c s then some (a+(select s).toNat) else none
  | n+1,s,a => if s.regions.isEmpty || blockedByBudget c s then some (a+(select s).toNat)
    else foldChildren c (fun acc _ child => countWhere c select n child acc) a s

def budgetCount (c : Config) := countWhere c (eligible c)

def budgetFrom (b : Bounds) (cycle depth : ℕ) (s : RawState) : Option ℕ := do
  let (c,a) ← prepare b cycle s
  budgetCount c depth a 0

theorem countWhere_eq {b : Bounds} {cycle : ℕ} (hc : cycle ≤ b.order)
    (select : State → Bool) (selected : RawState → Bool)
    (hs : ∀ f r, Refines b cycle f r → select f = selected r)
    {fast : State} {raw : RawState} (h : Refines b cycle fast raw) (depth acc : ℕ) :
    countWhere (config b cycle) select depth fast acc =
      (FiniteSearch.countTree (budgetTerminal b cycle) (children b cycle) selected
        depth raw).map (acc + ·) := by
  induction depth generalizing fast raw acc with
  | zero =>
    have hh : (fast.regions.isEmpty || blockedByBudget (config b cycle) fast) = budgetTerminal b cycle raw := by
      rw [h.regions,h.blockedByBudget_eq]; rfl
    simp only [countWhere,FiniteSearch.countTree,hh,hs fast raw h]
    split <;> rfl
  | succ depth ih =>
    let count := FiniteSearch.countTree (budgetTerminal b cycle) (children b cycle)
      selected depth
    have hh : (fast.regions.isEmpty || blockedByBudget (config b cycle) fast) = budgetTerminal b cycle raw := by
      rw [h.regions,h.blockedByBudget_eq]; rfl
    cases ht : budgetTerminal b cycle raw
    · simp only [countWhere,hh,FiniteSearch.countTree,ht,Bool.false_eq_true,ite_false]
      rw [foldChildren_eq_fold hc h (fun a s => countWhere (config b cycle) select depth s a)
        (fun a r => (count r).map (a + ·)) (fun a _ _ h' => ih h' a) acc]
      cases children b cycle raw with
      | none => rfl
      | some xs => exact foldlM_eq_sumCounts count xs acc
    · simp only [countWhere,hh,FiniteSearch.countTree,ht,ite_true,hs fast raw h,Option.map_some]

theorem budgetCount_eq {b : Bounds} {cycle : ℕ} (hc : cycle ≤ b.order)
    {fast : State} {raw : RawState} (h : Refines b cycle fast raw) (depth acc : ℕ) :
    budgetCount (config b cycle) depth fast acc =
      (FiniteSearch.countTree (budgetTerminal b cycle) (children b cycle) (fun s => !failsCornerWeight cycle s)
        depth raw).map (acc + ·) :=
  countWhere_eq hc _ _ (fun _ _ hr => hr.eligible_eq) h depth acc

theorem finite_cover_of_budgetFrom {b : Bounds} {cycle depth count : ℕ} {s : RawState}
    (h : budgetFrom b cycle depth s = some count) :
    ∃ states : Finset RawState, states.card ≤ count ∧
      ∀ t, FiniteSearch.EligibleFrom terminal (children b cycle) (fun a => !failsCornerWeight cycle a) s t →
        t ∈ states := by
  unfold budgetFrom prepare at h
  by_cases hv : validRoot b cycle s = true
  · have hc : cycle ≤ b.order := by
      simp only [validRoot,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at hv
      exact hv.2.1
    simp only [hv,ite_true] at h
    change budgetCount (config b cycle) depth (load (config b cycle) s) 0 = some count at h
    rw [budgetCount_eq hc (refines_load hv)] at h
    simp only [Nat.zero_add,Option.map_id'] at h
    obtain ⟨states,hsize,hcov⟩ := FiniteSearch.finite_cover_of_countTree h
    exact ⟨states,hsize,fun t ht => hcov t (eligibleFrom_polygonBudget ht)⟩
  · simp only [hv,Bool.false_eq_true,ite_false] at h
    contradiction

end PeelingCount

theorem match_of_polygon_markings {b : Bounds} {cycle depth count : ℕ} {s t : RawState}
    {accept : RawState → Bool} {histories : List (List (List ℕ))} {marked : List RawState}
    (hc : PeelingCount.budgetFrom b cycle depth s = some count)
    (hr : replayMarkedHistories b cycle s accept histories = some marked) (hn : count ≤ histories.length)
    (ht : FiniteSearch.EligibleFrom terminal (children b cycle) (fun x => !failsCornerWeight cycle x) s t) :
    accept t = true := by
  obtain ⟨upper,hcard,hcover⟩ := PeelingCount.finite_cover_of_budgetFrom hc
  obtain ⟨hnodup,hlen,hmarked⟩ := replayMarkedHistories_sound hr
  have hsub : marked.toFinset ⊆ upper := fun x hx => hcover x (hmarked x (List.mem_toFinset.mp hx)).1
  have hle : upper.card ≤ marked.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup,hlen]; exact hcard.trans hn
  have he := Finset.eq_of_subset_of_card_le hsub hle
  have hm := hcover t ht
  rw [← he] at hm
  exact (hmarked t (List.mem_toFinset.mp hm)).2

end LinePackings.Census
