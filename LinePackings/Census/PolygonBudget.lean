module

public import LinePackings.Census.SealedCornerPruning
import LinePackings.Census.ReplayFaceHistory
import LinePackings.Census.PeelingCountFaces

/-! # Remaining face-weight capacity when all vertex names have been used

A dissection of an old polygon preserves its triangulation size, the
sum of `length - 2`. Only regions containing a vertex can supply its corners.
-/

@[expose] public section
namespace LinePackings.Census

private def segments (ps : List (ℕ × ℕ)) := ps.zip (ps.drop 1)

private theorem segments_snoc (pre : List (ℕ × ℕ)) (a b : ℕ × ℕ) :
    segments ((pre++[a])++[b]) = segments (pre++[a]) ++ [(a,b)] := by
  induction pre with
  | nil => rfl
  | cons h t ih =>
    cases t with
    | nil => rfl
    | cons x xs =>
      change (h,x)::segments (((x::xs)++[a])++[b]) = (h,x)::(segments ((x::xs)++[a])++[(a,b)])
      exact congrArg (List.cons (h,x)) ih

private def cost (p : (ℕ×ℕ) × (ℕ×ℕ)) : ℕ := p.2.2-p.1.2-1
private def amount (ps : List (ℕ×ℕ)) := ((segments ps).map cost).sum
private def consecutive (ps : List (ℕ×ℕ)) : Prop :=
  ∀ p ∈ segments ps, p.2.1 = p.1.1 + 1

private theorem amount_snoc (pre : List (ℕ×ℕ)) (a b : ℕ×ℕ) :
    amount ((pre++[a])++[b]) = amount (pre++[a]) + (b.2-a.2-1) := by
  simp only [amount,segments_snoc,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,Nat.add_zero,cost]

private theorem consecutive_snoc (pre : List (ℕ×ℕ)) (a b : ℕ×ℕ) (h : consecutive (pre++[a]))
    (hn : b.1=a.1+1) : consecutive ((pre++[a])++[b]) := by
  intro p hp
  rw [segments_snoc] at hp
  rcases List.mem_append.mp hp with hm | hm
  · exact h _ hm
  · obtain rfl := List.mem_singleton.mp hm
    exact hn

private theorem gap_amount {bs path : List ℕ} {ps : List (ℕ×ℕ)} (hc : consecutive ps) :
    ((gapDisks bs path ps).map (fun r => r.length-2)).sum ≤ amount ps := by
  let gap (p : (ℕ×ℕ) × (ℕ×ℕ)) :=
    ((bs++bs.take 1).drop p.1.2).take (p.2.2-p.1.2+1) ++
      ((path.drop (p.1.1+1)).take (p.2.1-p.1.1-1)).reverse
  have aux (xs : List ((ℕ×ℕ) × (ℕ×ℕ))) (hs : ∀ p ∈ xs, p.2.1=p.1.1+1) :
      (((xs.map gap).filter (fun g => decide (2<g.length))).map (fun g => g.length-2)).sum ≤ (xs.map cost).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hh := hs x (List.mem_cons_self ..)
      have htail := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
      have hlen : (gap x).length - 2 ≤ cost x := by
        simp only [gap,List.length_append,List.length_take,List.length_reverse,hh,List.length_drop,cost]
        omega
      simp only [List.map_cons,List.filter_cons,List.sum_cons]
      split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega
  exact aux (segments ps) hc

private def Subdivides (s t : RawState) (b : List ℕ) (rest : List (List ℕ)) (fresh : ℕ) : Prop :=
  ∃ face gaps, t.faces=s.faces++[face] ∧ t.regions=gaps++rest ∧ t.nextVertex=fresh ∧
    3≤face.length ∧ (∀ a ∈ face, a ∈ b) ∧ (∀ g ∈ gaps, ∀ a ∈ g, a ∈ b) ∧
    face.length-2 + (gaps.map (fun g => g.length-2)).sum ≤ b.length-2

private theorem subdivision_of_add {s s' t : RawState} {bs : List ℕ} {rest : List (List ℕ)} {fresh : ℕ}
    (h : Subdivides s' t bs rest fresh) (he : s'.faces=s.faces) : Subdivides s t bs rest fresh := by
  obtain ⟨f,g,hf,ht⟩ := h
  exact ⟨f,g,he ▸ hf,ht⟩

private theorem path_subdivides (bounds : Bounds) (cycle : ℕ) (bs : List ℕ) (rest : List (List ℕ))
    (first : ℕ) (hfirst : first ∈ bs) (pairs : List (ℕ×ℕ)) (fresh : ℕ) (hfull : bounds.order+cycle ≤ fresh)
    (fuel : ℕ) (s : RawState) (path : List ℕ) (ps : List (ℕ×ℕ)) (last old : ℕ) (seen : List ℕ)
    (hlen : 2≤path.length) (hp : ∀ v ∈ path, v ∈ bs) (hold : old < bs.length)
    (hpos : ∃ pre, ps=pre++[(path.length-1,old)]) (hcon : consecutive ps)
    (ham : amount ps + path.length = old+1) {t : RawState}
    (ht : t ∈ extendPath bounds cycle bs rest first pairs fuel s path ps last old fresh seen) :
    Subdivides s t bs rest fresh := by
  have close {s : RawState} {path : List ℕ} {ps : List (ℕ×ℕ)} {last old : ℕ}
      (hlen : 2≤path.length) (hp : ∀ v ∈ path, v ∈ bs) (hold : old < bs.length)
      (hpos : ∃ pre, ps=pre++[(path.length-1,old)]) (hcon : consecutive ps)
      (ham : amount ps+path.length=old+1)
      (h : t ∈ (if 3≤path.length then ((addEdge bounds cycle pairs s last first).bind fun u =>
        finishFace bounds cycle u bs rest first path ps fresh).toList else [])) : Subdivides s t bs rest fresh := by
    split at h
    next hthree =>
      obtain ⟨u,hu,ht⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp h)
      unfold finishFace at ht
      dsimp only at ht
      split at ht
      next =>
        obtain rfl := Option.some.inj ht
        refine ⟨path,_,by simp only [addEdge_faces hu],rfl,rfl,hthree,hp,?_,?_⟩
        · intro g hg a ha
          rcases PeelingCount.mem_gapDisks hg ha with hm | hm
          · exact hm
          · rcases List.mem_append.mp hm with ha | ha
            · exact hp _ ha
            · exact (List.mem_singleton.mp ha) ▸ hfirst
        · obtain ⟨pre,rfl⟩ := hpos
          have bound := gap_amount (bs := bs) (path := path++[first])
            (consecutive_snoc pre (path.length-1,old) (path.length,bs.length) hcon (by simp; omega))
          rw [amount_snoc] at bound
          dsimp only at bound
          omega
      next => contradiction
    next => contradiction
  induction fuel generalizing s path ps last old seen with
  | zero => exact close hlen hp hold hpos hcon ham (by simpa only [extendPath] using ht)
  | succ n ih =>
    rw [extendPath] at ht
    rcases List.mem_append.mp ht with h | h
    · rcases List.mem_append.mp h with h | h
      · exact close hlen hp hold hpos hcon ham h
      · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp h
        have hlt : j < bs.length := List.mem_range.mp (List.mem_of_mem_drop hj)
        have hj' : old < j := by
          obtain ⟨k,hk,hval⟩ := List.mem_iff_getElem.mp hj
          rw [List.getElem_drop,List.getElem_range] at hval
          omega
        cases hv : bs[j]? with
        | none => simp only [hv,List.not_mem_nil] at hm
        | some v =>
          simp only [hv] at hm
          split at hm
          · contradiction
          · obtain ⟨next,he,hm⟩ := List.mem_flatMap.mp hm
            apply subdivision_of_add (s' := next) _ (addEdge_faces (Option.mem_toList.mp he))
            obtain ⟨pre,hpre⟩ := hpos
            apply ih _ _ _ _ _ _ _ _ hlt _ _ _ hm
            · simp; omega
            · intro a ha
              rcases List.mem_append.mp ha with h | h
              · exact hp _ h
              · exact (List.mem_singleton.mp h) ▸ List.mem_of_getElem? hv
            · exact ⟨ps,by simp⟩
            · rw [hpre] at hcon ⊢
              exact consecutive_snoc _ _ _ hcon (by simp; omega)
            · rw [hpre] at ham ⊢
              rw [amount_snoc]
              simp only [List.length_append,List.length_singleton]
              omega
    · simp only [Nat.not_lt.mpr hfull,ite_false,List.not_mem_nil] at h

private theorem step_subdivides {b : Bounds} {cycle : ℕ} {s t : RawState} {bs : List ℕ} {rest : List (List ℕ)}
    (hb : s.regions=bs::rest) (hfull : b.order+cycle ≤ s.nextVertex)
    (h : FiniteSearch.Step terminal (children b cycle) s t) : Subdivides s t bs rest s.nextVertex := by
  obtain ⟨_,next,he,ht⟩ := h
  cases bs with
  | nil => simp [children,hb] at he
  | cons a tail =>
    cases tail with
    | nil => simp [children,hb] at he
    | cons d ds =>
      simp only [children,hb] at he
      split at he
      · contradiction
      · obtain rfl := Option.some.inj he
        apply path_subdivides _ _ _ _ _ (by simp) _ _ hfull _ _ _ _ _ _ _ (by simp) _ (by simp) _ _ _ ht
        · intro v hv; simpa using List.mem_append_left ds hv
        · exact ⟨[],rfl⟩
        · simp [consecutive,segments]
        · rfl

def polygonMass (cycle v : ℕ) (regions : List (List ℕ)) : ℕ :=
  (regions.map (fun f => if (f.map (quotient cycle)).contains v then f.length-2 else 0)).sum

def polygonBudget (cycle v : ℕ) (s : RawState) : ℕ :=
  cornerWeight cycle s v + 2*polygonMass cycle v s.regions

private theorem weight_le_polygon {face : List ℕ} (h : 3≤face.length) :
    faceCornerWeight face.length ≤ 2*(face.length-2) := by
  unfold faceCornerWeight
  split <;> (try split) <;> omega

private theorem mass_le_total (cycle v : ℕ) (fs : List (List ℕ)) :
    polygonMass cycle v fs ≤ (fs.map (fun f => f.length-2)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [polygonMass,List.map_cons,List.sum_cons] at ih ⊢
    split <;> omega

private def includes (c v : ℕ) (f : List ℕ) := (f.map (quotient c)).contains v
private def faceMass (c v : ℕ) (f : List ℕ) := if includes c v f then f.length-2 else 0
private def faceWeight (c v : ℕ) (f : List ℕ) := if includes c v f then faceCornerWeight f.length else 0

private theorem mass_append (c v : ℕ) (a b : List (List ℕ)) :
    polygonMass c v (a++b) = polygonMass c v a + polygonMass c v b := by
  simp only [polygonMass,List.map_append,List.sum_append]

private theorem mass_cons (c v : ℕ) (f : List ℕ) (fs : List (List ℕ)) :
    polygonMass c v (f::fs) = faceMass c v f + polygonMass c v fs := rfl

private theorem mass_zero (c v : ℕ) (fs : List (List ℕ)) (h : ∀ f ∈ fs, includes c v f = false) :
    polygonMass c v fs = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [mass_cons, faceMass, h f (List.mem_cons_self ..), Bool.false_eq_true, ite_false,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), Nat.zero_add]

private theorem corner_append {s t : RawState} {f : List ℕ} (c v : ℕ) (h : t.faces=s.faces++[f]) :
    cornerWeight c t v = cornerWeight c s v + faceWeight c v f := by
  unfold cornerWeight
  rw [h,List.filter_append,List.map_append,List.sum_append]
  apply congrArg (_ + ·)
  unfold faceWeight includes
  cases ha : (f.map (quotient c)).contains v <;>
    simp only [List.filter_cons,ha,Bool.false_eq_true,ite_false,ite_true,List.filter_nil,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

theorem polygonBudget_step {b : Bounds} {cycle v : ℕ} {s t : RawState}
    (hfull : b.order+cycle ≤ s.nextVertex) (h : FiniteSearch.Step terminal (children b cycle) s t) :
    t.nextVertex=s.nextVertex ∧ polygonBudget cycle v t ≤ polygonBudget cycle v s := by
  cases hr : s.regions with
  | nil => have bad := h.1; simp [terminal,hr] at bad
  | cons f fs =>
    obtain ⟨face,gaps,hfaces,hregions,hfresh,hlen,hin,hgap,htri⟩ := step_subdivides hr hfull h
    refine ⟨hfresh,?_⟩
    have bound : faceWeight cycle v face + 2*polygonMass cycle v gaps ≤ 2*faceMass cycle v f := by
      cases hf : includes cycle v f with
      | true =>
        have hw := weight_le_polygon hlen
        have hm := mass_le_total cycle v gaps
        simp only [faceMass,hf,ite_true]
        unfold faceWeight
        split <;> omega
      | false =>
        have absent (l : List ℕ) (hs : ∀ a ∈ l, a ∈ f) : includes cycle v l = false := by
          apply Bool.eq_false_iff.mpr
          intro hit
          obtain ⟨a,ha,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
          have hv : includes cycle v f = true :=
            List.contains_iff_mem.mpr (List.mem_map.mpr ⟨a,hs _ ha,he⟩)
          exact Bool.false_ne_true (hf.symm.trans hv)
        rw [mass_zero cycle v gaps (fun g hg => absent g (hgap _ hg))]
        simp only [faceWeight,faceMass,absent face hin,hf,Bool.false_eq_true,ite_false,
          Nat.mul_zero,Nat.add_zero,le_refl]
    rw [polygonBudget,polygonBudget,corner_append _ _ hfaces,hregions,hr,mass_append,mass_cons]
    omega

def failsPolygonBudget (b : Bounds) (cycle : ℕ) (s : RawState) : Bool :=
  decide (b.order+cycle ≤ s.nextVertex) &&
    (List.range (s.nextVertex-cycle)).any (fun v => decide (polygonBudget cycle v s ≤ 10))

theorem bad_terminal_of_polygon {b : Bounds} {cycle : ℕ} {s t : RawState}
    (h : failsPolygonBudget b cycle s = true)
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t) :
    ∃ v < t.nextVertex-cycle, cornerWeight cycle t v ≤ 10 := by
  obtain ⟨hf,hp'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨v,hv,hw⟩ := List.any_eq_true.mp hp'
  have full := of_decide_eq_true hf
  have weak := of_decide_eq_true hw
  have result : t.nextVertex=s.nextVertex ∧ polygonBudget cycle v t ≤ polygonBudget cycle v s := by
    induction hp with
    | refl => exact ⟨rfl,le_rfl⟩
    | tail _ he ih =>
      obtain ⟨hz,hb⟩ := polygonBudget_step (v := v) (ih.1 ▸ full) he
      exact ⟨hz.trans ih.1,hb.trans ih.2⟩
  refine ⟨v,result.1 ▸ List.mem_range.mp hv,?_⟩
  exact (Nat.le_add_right _ _).trans (result.2.trans weak)

end LinePackings.Census
