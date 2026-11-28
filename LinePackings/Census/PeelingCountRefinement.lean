module

public import LinePackings.Census.PeelingCountFaces
public import LinePackings.Geometry.FiniteSearchCount

/-! # The streaming fold refines the literal successor list

Each list occurrence contributes in order, including repeated children.
The closure, old boundary visits and fresh names use the same decisions.
-/

public section

namespace LinePackings.Census.PeelingCount

open LiftedNeighborhoods (testBit_singleton)

theorem Refines.add_edge {bounds : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : Refines bounds cycle fast raw) (hc : cycle ≤ bounds.order)
    {a b : ℕ} (ha : a < bounds.order + cycle) (hb : b < bounds.order + cycle)
    (pairs : List (ℕ × ℕ)) :
    Option.Rel (Refines bounds cycle) (addEdge (config bounds cycle) pairs fast a b)
      (Census.addEdge bounds cycle pairs raw a b) := by
  have hr := h.toEdgeRefines.add_edge hc ha hb pairs
  cases hfast : addEdge (config bounds cycle) pairs fast a b with
  | none =>
    cases hraw : Census.addEdge bounds cycle pairs raw a b <;> rw [hfast, hraw] at hr <;> cases hr
    exact .none
  | some f =>
    cases hraw : Census.addEdge bounds cycle pairs raw a b with
    | none => rw [hfast, hraw] at hr; cases hr
    | some r =>
      rw [hfast, hraw] at hr
      cases hr with
      | some he =>
        have hf : f.regions = fast.regions ∧ f.nextVertex = fast.nextVertex ∧
            f.corners = fast.corners ∧ f.weights = fast.weights ∧ f.processedFaces = fast.processedFaces := by
          unfold addEdge at hfast
          dsimp only at hfast
          split at hfast <;> split at hfast
          all_goals first | contradiction | obtain rfl := Option.some.inj hfast; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
        have hs : r.regions = raw.regions ∧ r.nextVertex = raw.nextVertex ∧ r.faces = raw.faces := by
          unfold Census.addEdge at hraw
          dsimp only at hraw
          split at hraw <;> split at hraw
          all_goals first | contradiction | obtain rfl := Option.some.inj hraw; exact ⟨rfl,rfl,rfl⟩
        obtain ⟨hf₁,hf₂,hf₃,hf₄,hf₅⟩ := hf
        obtain ⟨hr₁,hr₂,hr₃⟩ := hs
        refine .some ⟨he, hf₁.trans (h.regions.trans hr₁.symm),
          hf₂.trans (h.fresh.trans hr₂.symm), hr₁.symm ▸ h.regionsBounded,
          hr₂.symm ▸ h.freshBounded, hf₃.symm ▸ h.cornersSize, hf₄.symm ▸ h.weightsSize,
          ?_, ?_, hf₅.trans (h.processedFaces.trans hr₃.symm)⟩
        · intro v hv
          simpa only [hf₃, Census.corners, hr₃] using h.corners hv
        · intro v hv
          simpa only [hf₄, cornerWeight, hr₃] using h.weight hv

private theorem bind_rel {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop}
    {x : Option α} {y : Option β} {f : α → Option γ} {g : β → Option δ}
    (h : Option.Rel r x y) (hfg : ∀ a b, r a b → Option.Rel s (f a) (g b)) :
    Option.Rel s (x.bind f) (y.bind g) := by
  cases h with
  | none => exact .none
  | some hab => exact hfg _ _ hab

private theorem foldlM_flatMap {α β γ : Type} (xs : List α) (children : α → List β)
    (visit : γ → β → Option γ) (acc : γ) :
    (xs.flatMap children).foldlM visit acc =
      xs.foldlM (fun acc x => (children x).foldlM visit acc) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.foldlM_append, List.foldlM_cons, ih]

private theorem foldlM_toList {α β : Type} (xs : Option α) (visit : β → α → Option β) (acc : β) :
    xs.toList.foldlM visit acc = match xs with
      | none => some acc
      | some s => visit acc s := by
  cases xs <;> simp

private theorem fold_related {α : Type} {bounds : Bounds} {cycle : ℕ}
    {x : Option State} {y : Option RawState} (h : Option.Rel (Refines bounds cycle) x y)
    (acc : α) (useFast : α → State → Option α) (useRaw : α → RawState → Option α)
    (huse : ∀ acc f r, Refines bounds cycle f r → useFast acc f = useRaw acc r) :
    x.elim (some acc) (useFast acc) = y.toList.foldlM useRaw acc := by
  rw [foldlM_toList]
  cases h with
  | none => rfl
  | some hr => exact huse _ _ _ hr

private theorem fold_option {α : Type} {bounds : Bounds} {cycle : ℕ}
    {x : Option State} {y : Option RawState} (h : Option.Rel (Refines bounds cycle) x y)
    (acc : α) (visit : α → RawState → Option α)
    (f : State → Option α) (g : RawState → List RawState)
    (hfg : ∀ a b, Refines bounds cycle a b → f a = (g b).foldlM visit acc) :
    x.elim (some acc) f = (y.toList.flatMap g).foldlM visit acc := by
  cases h with
  | none => rfl
  | some hr => simpa only [Option.elim_some, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      using hfg _ _ hr

private theorem append_seen {mask v : ℕ} {seen : List ℕ}
    (h : ∀ u, mask.testBit u = seen.contains u) (u : ℕ) :
    (mask ||| LiftedNeighborhoods.singleton v).testBit u = (seen ++ [v]).contains u := by
  rw [Nat.testBit_or, h, testBit_singleton, List.contains_append]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_singleton, decide_eq_true_eq]
  exact or_congr_right eq_comm

theorem extendPath_eq_fold {α : Type} {bounds : Bounds} {cycle : ℕ} (hc : cycle ≤ bounds.order)
    {fast : State} {raw : RawState} (h : Refines bounds cycle fast raw)
    (boundary : List ℕ) (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ))
    (hboundary : ∀ a ∈ boundary, a < bounds.order + cycle)
    (hremaining : ∀ word ∈ remaining, ∀ a ∈ word, a < bounds.order + cycle)
    (hfirst : first < bounds.order + cycle)
    (useFast : α → State → Option α) (useRaw : α → RawState → Option α)
    (huse : ∀ acc f r, Refines bounds cycle f r → useFast acc f = useRaw acc r)
    (fuel : ℕ) (path : List ℕ) (positions : List (ℕ × ℕ)) (last lastOld fresh : ℕ)
    (seen : List ℕ) (mask : ℕ) (acc : α)
    (hpath : ∀ a ∈ path, a < bounds.order + cycle) (hlast : last < bounds.order + cycle)
    (hfresh : fresh ≤ bounds.order + cycle) (hseen : ∀ v, mask.testBit v = seen.contains v) :
    extendPath (config bounds cycle) boundary remaining first pairs (fun acc _ => useFast acc)
      fuel fast path positions last lastOld fresh mask acc =
    (Census.extendPath bounds cycle boundary remaining first pairs fuel raw path positions last lastOld
      fresh seen).foldlM useRaw acc := by
  let c := config bounds cycle
  have close {fast raw path positions last fresh}
      (h : Refines bounds cycle fast raw) (hpath : ∀ a ∈ path, a < bounds.order + cycle)
      (hlast : last < bounds.order + cycle) (hfresh : fresh ≤ bounds.order + cycle) (acc : α) :
      (if 3 ≤ path.length then
        ((addEdge c pairs fast last first).bind (fun f =>
          finishFace c f boundary remaining first path positions fresh)).elim (some acc) (useFast acc)
      else some acc) =
      ((if 3 ≤ path.length then
        ((Census.addEdge bounds cycle pairs raw last first).bind (fun r =>
          Census.finishFace bounds cycle r boundary remaining first path positions fresh)).toList
        else []).foldlM useRaw acc) := by
    by_cases hlen : 3 ≤ path.length
    · simp only [hlen, ite_true]
      have hclose := bind_rel (h.add_edge hc hlast hfirst pairs)
        (fun _ _ ht => ht.finish_face positions hc hfresh hfirst hboundary hpath hremaining)
      exact fold_related hclose acc useFast useRaw huse
    · simp only [hlen, ite_false, List.foldlM_nil]
      rfl
  induction fuel generalizing fast raw path positions last lastOld fresh seen mask acc with
  | zero =>
    exact close (positions := positions) h hpath hlast hfresh acc
  | succ fuel ih =>
    let indices := (List.range boundary.length).drop (lastOld + 1)
    let old (a : α) (i : ℕ) : Option α :=
      match boundary[i]? with
      | none => some a
      | some v =>
        let u := (c.name v).1
        if mask.testBit u then some a else
          (addEdge c pairs fast last v).elim (some a) (fun f =>
            extendPath c boundary remaining first pairs (fun acc _ => useFast acc) fuel f (path ++ [v])
              (positions ++ [(path.length, i)]) v i fresh (mask ||| LiftedNeighborhoods.singleton u) a)
    let oldRaw (i : ℕ) : List RawState :=
      match boundary[i]? with
      | none => []
      | some v =>
        if seen.contains (quotient cycle v) then []
        else (Census.addEdge bounds cycle pairs raw last v).toList.flatMap (fun r =>
          Census.extendPath bounds cycle boundary remaining first pairs fuel r (path ++ [v])
            (positions ++ [(path.length, i)]) v i fresh (seen ++ [quotient cycle v]))
    have hold (a : α) (i : ℕ) : old a i = (oldRaw i).foldlM useRaw a := by
      cases hget : boundary[i]? with
      | none => simp [old, oldRaw, hget]
      | some v =>
        have hv := hboundary v (List.mem_of_getElem? hget)
        have hname : c.name v = (quotient cycle v, sheet cycle v) := name_config hv
        have hp : ∀ x ∈ path ++ [v], x < bounds.order + cycle := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hpath x hx
          · simpa only [List.mem_singleton.mp hx] using hv
        simp only [old, oldRaw, hget, hname, hseen]
        by_cases ht : seen.contains (quotient cycle v) = true
        · simp only [ht, ite_true, List.foldlM_nil]
          rfl
        · simp only [ht, Bool.false_eq_true, ite_false]
          apply fold_option (h.add_edge hc hlast hv pairs)
          intro f r hfr
          exact ih hfr _ _ _ _ _ _ _ a hp hv hfresh (append_seen hseen)
    let freshFast (a : α) : Option α :=
      if fresh < bounds.order + cycle then
        (addEdge c pairs fast last fresh).elim (some a) (fun f =>
          extendPath c boundary remaining first pairs (fun acc _ => useFast acc) fuel f
            (path ++ [fresh]) positions fresh lastOld (fresh + 1)
            (mask ||| LiftedNeighborhoods.singleton (c.name fresh).1) a)
      else some a
    let freshRaw : List RawState :=
      if fresh < bounds.order + cycle then
        (Census.addEdge bounds cycle pairs raw last fresh).toList.flatMap (fun r =>
          Census.extendPath bounds cycle boundary remaining first pairs fuel r (path ++ [fresh])
            positions fresh lastOld (fresh + 1) (seen ++ [quotient cycle fresh]))
      else []
    have hnew (a : α) : freshFast a = freshRaw.foldlM useRaw a := by
      by_cases hf : fresh < bounds.order + cycle
      · have hname : c.name fresh = (quotient cycle fresh, sheet cycle fresh) := name_config hf
        have hp : ∀ x ∈ path ++ [fresh], x < bounds.order + cycle := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hpath x hx
          · simpa only [List.mem_singleton.mp hx] using hf
        simp only [freshFast, freshRaw, hf, ite_true, hname]
        apply fold_option (h.add_edge hc hlast hf pairs)
        intro f r hfr
        exact ih hfr _ _ _ _ _ _ _ a hp hf (by omega) (append_seen hseen)
      · simp [freshFast, freshRaw, hf]
    let fclosed : Option α :=
      if 3 ≤ path.length then
        ((addEdge c pairs fast last first).bind (fun f =>
          finishFace c f boundary remaining first path positions fresh)).elim (some acc) (useFast acc)
      else some acc
    let rclosed : List RawState :=
      if 3 ≤ path.length then
        ((Census.addEdge bounds cycle pairs raw last first).bind (fun r =>
          Census.finishFace bounds cycle r boundary remaining first path positions fresh)).toList
      else []
    change (fclosed.bind (fun a => (indices.foldlM old a).bind freshFast)) =
      ((rclosed ++ indices.flatMap oldRaw) ++ freshRaw).foldlM useRaw acc
    rw [List.foldlM_append, List.foldlM_append]
    change _ = (((rclosed.foldlM useRaw acc).bind (fun a =>
      (indices.flatMap oldRaw).foldlM useRaw a)).bind
      (fun a => freshRaw.foldlM useRaw a))
    simp only [foldlM_flatMap, ← hnew, ← hold, Option.bind_assoc]
    rw [show fclosed = rclosed.foldlM useRaw acc from close (positions := positions) h hpath hlast hfresh acc]

/-- The streaming successor fold equals a left fold over the literal list. -/
theorem foldChildren_eq_fold {α : Type} {bounds : Bounds} {cycle : ℕ} (hc : cycle ≤ bounds.order)
    {fast : State} {raw : RawState} (h : Refines bounds cycle fast raw)
    (useFast : α → State → Option α) (useRaw : α → RawState → Option α)
    (huse : ∀ acc f r, Refines bounds cycle f r → useFast acc f = useRaw acc r) (acc : α) :
    foldChildren (config bounds cycle) (fun acc _ => useFast acc) acc fast =
    (children bounds cycle raw).bind (fun next => next.foldlM useRaw acc) := by
  cases hr : raw.regions with
  | nil => simp [foldChildren, children, h.regions, hr]
  | cons boundary rem =>
    rcases boundary with _ | ⟨first, _ | ⟨second, tail⟩⟩
    · simp [foldChildren, children, h.regions, hr]
    · simp [foldChildren, children, h.regions, hr]
    let boundary := first :: second :: tail
    have hb := h.regionsBounded boundary (by simp [hr, boundary])
    have hrem : ∀ word ∈ rem, ∀ a ∈ word, a < bounds.order + cycle := by
      intro word hm
      exact h.regionsBounded word (by rw [hr]; exact List.mem_cons_of_mem _ hm)
    have h₁ := hb first (by simp [boundary])
    have h₂ := hb second (by simp [boundary])
    have hp : ∀ a ∈ [first, second], a < bounds.order + cycle := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact h₁
      · exact h₂
    let mask := LiftedNeighborhoods.singleton (quotient cycle first) |||
      LiftedNeighborhoods.singleton (quotient cycle second)
    have hs : ∀ v, mask.testBit v = [quotient cycle first, quotient cycle second].contains v := by
      intro v
      have hz : ∀ v, (0 : ℕ).testBit v = ([] : List ℕ).contains v := by simp
      have hstep := append_seen (v := quotient cycle second)
        (append_seen (v := quotient cycle first) hz) v
      simpa only [Nat.zero_or, List.nil_append, List.singleton_append] using hstep
    by_cases hf : bounds.face < 3
    · simp [foldChildren, children, h.regions, hr, config, hf]
    · have hstep := extendPath_eq_fold hc h boundary rem first (boundaryEdges boundary) hb hrem h₁
        useFast useRaw huse (bounds.face - 2) [first, second] [(1, 1)] second 1 raw.nextVertex
        [quotient cycle first, quotient cycle second] mask acc hp h₂ h.freshBounded hs
      unfold foldChildren children
      simp only [h.regions, hr, h.fresh, show (config bounds cycle).bounds = bounds from rfl,
        hf, ite_false, Option.bind_some, name_config h₁, name_config h₂]
      exact hstep

theorem Refines.eligible_eq {bounds : Bounds} {cycle : ℕ} {fast : State} {raw : RawState}
    (h : Refines bounds cycle fast raw) :
    eligible (config bounds cycle) fast = !failsCornerWeight cycle raw := by
  unfold eligible failsCornerWeight
  rw [h.fresh]
  apply Bool.eq_iff_iff.mpr
  simp only [show (config bounds cycle).cycle = cycle from rfl, List.all_eq_true,
    Bool.not_eq_true', List.any_eq_false, List.mem_range, decide_eq_true_eq]
  exact forall_congr' (fun v => imp_congr_right (fun hv => by
    have hh := h.freshBounded
    have hlt : v < bounds.order := by omega
    rw [h.weight hlt]
    exact Nat.not_le.symm))

theorem foldlM_eq_sumCounts {α : Type} (f : α → Option ℕ) (xs : List α) (acc : ℕ) :
    xs.foldlM (fun acc s => (f s).map (acc + ·)) acc =
      (FiniteSearch.sumCounts f xs).map (acc + ·) := by
  induction xs generalizing acc with
  | nil => simp [FiniteSearch.sumCounts]
  | cons s xs ih =>
    rw [List.foldlM_cons, FiniteSearch.sumCounts]
    cases hs : f s with
    | none => rfl
    | some n =>
      change xs.foldlM (fun acc s => (f s).map (acc + ·)) (acc + n) =
        ((FiniteSearch.sumCounts f xs).bind (fun count => some (n + count))).map (acc + ·)
      rw [ih]
      cases FiniteSearch.sumCounts f xs <;> simp [Nat.add_assoc]

/-- With related initial states, the two counters agree at every depth,
including empty expansions and malformed or unfinished subtrees. -/
theorem count_eq_of_refines {bounds : Bounds} {cycle : ℕ} (hc : cycle ≤ bounds.order)
    {fast : State} {raw : RawState} (h : Refines bounds cycle fast raw) (depth acc : ℕ) :
    count (config bounds cycle) depth fast acc =
      (FiniteSearch.countTree terminal (children bounds cycle) (fun s => !failsCornerWeight cycle s)
        depth raw).map (acc + ·) := by
  induction depth generalizing fast raw acc with
  | zero =>
    simp only [count, FiniteSearch.countTree, h.regions, h.eligible_eq, terminal]
    by_cases ht : raw.regions.isEmpty = true
    · simp only [ht, ite_true, Option.map_some]
    · simp only [ht, Bool.false_eq_true, ite_false, Option.map_none]
  | succ depth ih =>
    let rawCount := FiniteSearch.countTree terminal (children bounds cycle)
      (fun s => !failsCornerWeight cycle s) depth
    cases ht : terminal raw
    · have hn : fast.regions.isEmpty = false := (congrArg List.isEmpty h.regions).trans ht
      simp only [count, hn, FiniteSearch.countTree, ht, Bool.false_eq_true, ite_false]
      rw [foldChildren_eq_fold hc h (fun a s => count (config bounds cycle) depth s a)
        (fun a r => (rawCount r).map (a + ·)) (fun a _ _ ht => ih ht a) acc]
      cases children bounds cycle raw with
      | none => rfl
      | some xs => exact foldlM_eq_sumCounts rawCount xs acc
    · have hs : fast.regions.isEmpty = true := (congrArg List.isEmpty h.regions).trans ht
      simp only [count, FiniteSearch.countTree, hs, ht, ite_true, h.eligible_eq, Option.map_some]

end LinePackings.Census.PeelingCount
