module

public import LinePackings.Census.CornerWeightBudget
import LinePackings.Census.ReplayFaceHistory
import LinePackings.Census.PeelingCountFaces

/-! # Early rejection at a vertex which the remaining disk can no longer visit -/

@[expose] public section
namespace LinePackings.Census

private def PreservesNames (keep : ℕ → Prop) (a b : RawState) (fresh : ℕ) : Prop :=
  ∃ word, b.faces = a.faces ++ [word] ∧ (∀ v ∈ word, keep v) ∧ fresh ≤ b.nextVertex ∧
    ∀ face ∈ b.regions, ∀ v ∈ face, keep v

private theorem preserves_of_add {keep : ℕ → Prop} {a b t : RawState} {n m : ℕ}
    (h : PreservesNames keep b t n) (he : b.faces = a.faces) (hn : m ≤ n) :
    PreservesNames keep a t m := by
  obtain ⟨word,hw,ha,hf,hr⟩ := h
  exact ⟨word,he ▸ hw,ha,hn.trans hf,hr⟩

private theorem extendPath_preserves (bounds : Bounds) (cycle : ℕ) (boundary : List ℕ)
    (remaining : List (List ℕ)) (first : ℕ) (pairs : List (ℕ × ℕ)) (keep : ℕ → Prop)
    (hfirst : keep first) (hb : ∀ v ∈ boundary, keep v)
    (hr : ∀ face ∈ remaining, ∀ v ∈ face, keep v)
    (fuel : ℕ) (state : RawState) (path : List ℕ) (pos : List (ℕ × ℕ))
    (last old fresh : ℕ) (seen : List ℕ) (hp : ∀ v ∈ path, keep v)
    (hf : ∀ v, fresh ≤ v → keep v) {t : RawState}
    (hm : t ∈ extendPath bounds cycle boundary remaining first pairs fuel state path pos last old fresh seen) :
    PreservesNames keep state t fresh := by
  have closed {state : RawState} {path : List ℕ} {pos : List (ℕ × ℕ)} {last fresh : ℕ}
      (hp : ∀ v ∈ path, keep v) (h : t ∈ (if 3 ≤ path.length then
        ((addEdge bounds cycle pairs state last first).bind fun s =>
          finishFace bounds cycle s boundary remaining first path pos fresh).toList else [])) :
      PreservesNames keep state t fresh := by
    split at h
    · obtain ⟨s,ha,ht⟩ := Option.bind_eq_some_iff.mp (Option.mem_toList.mp h)
      unfold finishFace at ht
      dsimp only at ht
      split at ht
      · obtain rfl := Option.some.inj ht
        refine ⟨path,by simp only [addEdge_faces ha],hp,le_rfl,?_⟩
        intro face hface v hv
        rcases List.mem_append.mp hface with hgap | hrem
        · rcases PeelingCount.mem_gapDisks hgap hv with hin | hin
          · exact hb _ hin
          · rcases List.mem_append.mp hin with hin | hin
            · exact hp _ hin
            · simpa only [List.mem_singleton.mp hin] using hfirst
        · exact hr _ hrem _ hv
      · contradiction
    · contradiction
  induction fuel generalizing state path pos last old fresh seen with
  | zero => exact closed hp (by simpa only [extendPath] using hm)
  | succ fuel ih =>
    rw [extendPath] at hm
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · exact closed hp h
      · obtain ⟨idx,_,h⟩ := List.mem_flatMap.mp h
        cases hv : boundary[idx]? with
        | none => simp only [hv,List.not_mem_nil] at h
        | some v =>
          simp only [hv] at h
          split at h
          · contradiction
          · obtain ⟨s,hs,hn⟩ := List.mem_flatMap.mp h
            have ha := addEdge_faces (bounds := bounds) (cycle := cycle) (pairs := pairs) (Option.mem_toList.mp hs)
            apply preserves_of_add (a := state) (b := s) _ ha (le_refl fresh)
            apply ih _ _ _ _ _ _ _ _ hf hn
            intro k hk
            rcases List.mem_append.mp hk with h | h
            · exact hp _ h
            · obtain rfl := List.mem_singleton.mp h
              exact hb _ (List.mem_of_getElem? hv)
    · split at h
      · obtain ⟨s,hs,hn⟩ := List.mem_flatMap.mp h
        apply preserves_of_add (a := state) (b := s) _ (addEdge_faces (Option.mem_toList.mp hs)) (Nat.le_succ fresh)
        apply ih _ _ _ _ _ _ _ _ (fun v hv => hf v ((Nat.le_succ _).trans hv)) hn
        intro k hk
        rcases List.mem_append.mp hk with h | h
        · exact hp _ h
        · obtain rfl := List.mem_singleton.mp h
          exact hf _ le_rfl
      · contradiction

private theorem step_preserves {b : Bounds} {cycle : ℕ} {s t : RawState}
    (step : FiniteSearch.Step terminal (children b cycle) s t)
    (keep : ℕ → Prop) (hregions : ∀ f ∈ s.regions, ∀ v ∈ f, keep v)
    (hf : ∀ v, s.nextVertex ≤ v → keep v) : PreservesNames keep s t s.nextVertex := by
  obtain ⟨hne,next,hc,ht⟩ := step
  cases hr : s.regions with
  | nil => simp [terminal,hr] at hne
  | cons boundary rest =>
    cases boundary with
    | nil => simp [children,hr] at hc
    | cons a tail =>
      cases tail with
      | nil => simp [children,hr] at hc
      | cons d ds =>
        simp only [children,hr] at hc
        split at hc
        · contradiction
        · obtain rfl := Option.some.inj hc
          have hword := hregions (a::d::ds) (by simp [hr])
          apply extendPath_preserves _ _ _ _ _ _ keep (hword _ (by simp)) hword
            (fun f h => hregions f (by simp [hr,h])) _ _ _ _ _ _ _ _ _ hf ht
          intro v hv
          exact hword _ (by simpa only [List.mem_cons,List.mem_singleton] using
            ((List.mem_cons.mp hv).elim Or.inl (fun h => Or.inr (Or.inl (List.mem_singleton.mp h)))))

/-- Peeling appends face words in chronological order and never recycles an allocated name. -/
theorem faces_suffix_and_nextVertex_le {b : Bounds} {cycle : ℕ} {s t : RawState}
    (path : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t) :
    (∃ suffix, t.faces = s.faces ++ suffix) ∧ s.nextVertex ≤ t.nextVertex := by
  induction path with
  | refl => exact ⟨⟨[],(List.append_nil _).symm⟩,le_rfl⟩
  | tail _ step ih =>
    obtain ⟨word,hword,_,hfresh,_⟩ := step_preserves step (fun _ => True)
      (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    obtain ⟨⟨suffix,hs⟩,hle⟩ := ih
    exact ⟨⟨suffix ++ [word],by rw [hword,hs,List.append_assoc]⟩,Nat.le_trans hle hfresh⟩

def ClosedVertex (cycle : ℕ) (s : RawState) (v : ℕ) : Prop :=
  v < s.nextVertex-cycle ∧ ∀ face ∈ s.regions, ∀ a ∈ face, quotient cycle a ≠ v

instance (cycle : ℕ) (s : RawState) (v : ℕ) : Decidable (ClosedVertex cycle s v) := by
  unfold ClosedVertex
  infer_instance

theorem closedVertex_step {b : Bounds} {cycle v : ℕ} {s t : RawState}
    (h : ClosedVertex cycle s v) (hstep : FiniteSearch.Step terminal (children b cycle) s t) :
    ClosedVertex cycle t v ∧ cornerWeight cycle t v = cornerWeight cycle s v := by
  obtain ⟨word,hfaces,hword,hfresh,hregions⟩ :=
    step_preserves hstep (fun a => quotient cycle a ≠ v) h.2 (fun a ha => by
      unfold quotient
      split <;> have := h.1 <;> omega)
  refine ⟨⟨by have := h.1; omega,hregions⟩,?_⟩
  apply cornerWeight_eq_of_unvisited_suffix hfaces
  intro f hf hv
  obtain rfl := List.mem_singleton.mp hf
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hv
  exact hword a ha he

theorem closedVertex_path {b : Bounds} {cycle v : ℕ} {s t : RawState}
    (h : ClosedVertex cycle s v)
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t) :
    ClosedVertex cycle t v ∧ cornerWeight cycle t v = cornerWeight cycle s v := by
  induction hp with
  | refl => exact ⟨h,rfl⟩
  | tail _ hst ih =>
    obtain ⟨h',he⟩ := closedVertex_step ih.1 hst
    exact ⟨h',he.trans ih.2⟩

def failsClosedVertex (cycle : ℕ) (s : RawState) : Bool :=
  let frontier := s.regions.flatMap (fun face => face.map (quotient cycle))
  (List.range (s.nextVertex-cycle)).any fun v =>
    !frontier.contains v && decide (cornerWeight cycle s v ≤ 10)

theorem bad_terminal_of_closed {b : Bounds} {cycle : ℕ} {s t : RawState}
    (h : failsClosedVertex cycle s = true)
    (hp : Relation.ReflTransGen (FiniteSearch.Step terminal (children b cycle)) s t) :
    ∃ v < t.nextVertex-cycle, cornerWeight cycle t v ≤ 10 := by
  obtain ⟨v,hv,htest⟩ := List.any_eq_true.mp h
  obtain ⟨hoff,hweight⟩ := Bool.and_eq_true_iff.mp htest
  have hw := of_decide_eq_true hweight
  have hclosed : ClosedVertex cycle s v := by
    refine ⟨List.mem_range.mp hv,?_⟩
    intro face hf a ha he
    have hm := List.mem_flatMap.mpr ⟨face,hf,List.mem_map.mpr ⟨a,ha,he⟩⟩
    simp only [Bool.not_eq_true'] at hoff
    exact Bool.false_ne_true (hoff.symm.trans (List.contains_iff_mem.mpr hm))
  obtain ⟨ht,he⟩ := closedVertex_path hclosed hp
  exact ⟨v,ht.1,he ▸ hw⟩

end LinePackings.Census
