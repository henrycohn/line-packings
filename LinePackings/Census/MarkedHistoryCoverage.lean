module

public import LinePackings.Census.ReplayFaceHistory
public import LinePackings.Census.EightCatalogue
public import LinePackings.Geometry.FiniteSearchCount
import Mathlib.Data.List.Nodup

/-! # Coverage from checked distinct marked histories

The fallback certificate supplies explicit face histories. A Boolean match
is evaluated on each reconstructed terminal. The proof uses injectivity of
the final face histories and the finite upper bound from the literal search.
-/

@[expose] public section

namespace LinePackings.Census

/-- Replay one history and check eligibility and the supplied match at its terminal. -/
def replayEligibleHistory (bounds : Bounds) (cycle : ℕ) (root : RawState)
    (accept : RawState → Bool) (faces : List (List ℕ)) : Option RawState := do
  let next ← replayFaces bounds cycle root faces
  if terminal next && !failsCornerWeight cycle next && accept next then some next else none

/-- Verify distinct marked histories and apply the supplied match to the
actual terminals obtained by peeling. -/
def replayMarkedHistories (bounds : Bounds) (cycle : ℕ) (root : RawState)
    (accept : RawState → Bool) (histories : List (List (List ℕ))) : Option (List RawState) :=
  if histories.Nodup then histories.mapM (replayEligibleHistory bounds cycle root accept)
  else none

private theorem replayEligibleHistory_sound {bounds : Bounds} {cycle : ℕ} {root next : RawState}
    {accept : RawState → Bool} {faces : List (List ℕ)}
    (h : replayEligibleHistory bounds cycle root accept faces = some next) :
    next.faces = root.faces ++ faces ∧
      FiniteSearch.EligibleFrom terminal (children bounds cycle) (fun s => !failsCornerWeight cycle s)
        root next ∧ accept next = true := by
  unfold replayEligibleHistory at h
  obtain ⟨state, hstate, htest⟩ := Option.bind_eq_some_iff.mp h
  split at htest
  next hok =>
    obtain rfl : state = next := Option.some.inj htest
    obtain ⟨hpath, hfaces⟩ := replayFaces_sound hstate
    obtain ⟨hok, hmatch⟩ := Bool.and_eq_true_iff.mp hok
    obtain ⟨hterm, hweight⟩ := Bool.and_eq_true_iff.mp hok
    exact ⟨hfaces, ⟨hpath, hterm, hweight⟩, hmatch⟩
  next => contradiction

private theorem mapM_replayEligibleHistory_sound {bounds : Bounds} {cycle : ℕ} {root : RawState}
    {accept : RawState → Bool} {histories : List (List (List ℕ))} {states : List RawState}
    (h : histories.mapM (replayEligibleHistory bounds cycle root accept) = some states) :
    states.map RawState.faces = histories.map (root.faces ++ ·) ∧
      ∀ x ∈ states, FiniteSearch.EligibleFrom terminal (children bounds cycle)
        (fun s => !failsCornerWeight cycle s) root x ∧ accept x = true := by
  induction histories generalizing states with
  | nil =>
    obtain rfl : ([] : List RawState) = states := Option.some.inj h
    simp
  | cons faces histories ih =>
    rw [List.mapM_cons] at h
    obtain ⟨head, hhead, htail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, hr, comb⟩ := Option.bind_eq_some_iff.mp htail
    obtain rfl : head :: tail = states := Option.some.inj comb
    obtain ⟨hfaces, hhead⟩ := replayEligibleHistory_sound hhead
    obtain ⟨hrest, htail⟩ := ih hr
    refine ⟨by rw [List.map_cons, List.map_cons, hfaces, hrest], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hhead
    · exact htail x hx

theorem replayMarkedHistories_sound {bounds : Bounds} {cycle : ℕ} {root : RawState}
    {accept : RawState → Bool} {histories : List (List (List ℕ))} {states : List RawState}
    (h : replayMarkedHistories bounds cycle root accept histories = some states) :
    states.Nodup ∧ states.length = histories.length ∧
      ∀ x ∈ states, FiniteSearch.EligibleFrom terminal (children bounds cycle)
        (fun s => !failsCornerWeight cycle s) root x ∧ accept x = true := by
  unfold replayMarkedHistories at h
  split at h
  next hnodup =>
    obtain ⟨hfaces, hstates⟩ := mapM_replayEligibleHistory_sound h
    have hnodup' : (histories.map (root.faces ++ ·)).Nodup :=
      hnodup.map (fun {_ _} h => (List.append_right_inj _).mp h)
    refine ⟨List.Nodup.of_map RawState.faces (hfaces.symm ▸ hnodup'), ?_, hstates⟩
    simpa only [List.length_map] using congrArg List.length hfaces
  next => contradiction

/-- Matching the upper bound exhausts the eligible states. The lower-bound
finset has the cardinality of the checked list of distinct histories. -/
theorem match_of_replayMarkedHistories_of_count {bounds : Bounds} {cycle depth count : ℕ}
    {root next : RawState} {accept : RawState → Bool} {histories : List (List (List ℕ))}
    {states : List RawState}
    (hc : FiniteSearch.countTree terminal (children bounds cycle) (fun s => !failsCornerWeight cycle s)
      depth root = some count)
    (hr : replayMarkedHistories bounds cycle root accept histories = some states)
    (hn : count ≤ histories.length)
    (hnext : FiniteSearch.EligibleFrom terminal (children bounds cycle)
      (fun s => !failsCornerWeight cycle s) root next) : next ∈ states ∧ accept next = true := by
  obtain ⟨hnodup, hlength, hstates⟩ := replayMarkedHistories_sound hr
  have hknown : ∀ x ∈ states.toFinset,
      FiniteSearch.EligibleFrom terminal (children bounds cycle)
        (fun s => !failsCornerWeight cycle s) root x :=
    fun x hx => (hstates x (List.mem_toFinset.mp hx)).1
  have hcard : count ≤ states.toFinset.card := by
    rwa [List.toFinset_card_of_nodup hnodup, hlength]
  have hm := List.mem_toFinset.mp (FiniteSearch.mem_of_countTree_of_card hc hknown hcard hnext)
  exact ⟨hm, (hstates next hm).2⟩

end LinePackings.Census
