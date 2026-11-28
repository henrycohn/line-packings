module

public import LinePackings.Census.Peeling
import LinePackings.Census.FaceCap
import LinePackings.Census.UnprunedCatalogue
import Mathlib.Tactic.IntervalCases

/-!
# Long starting cycles of the literal eight-line disk search

The bounds and transitions are exactly the existing unweighted 8/5/8
recursion. The three closed checks reject every reachable terminal state
for starting cycles six through eight. Their soundness holds for paths of
arbitrary length: the depth seven is checked, never a coverage hypothesis.
The complete five-cycle tree has no leaves when faces have at most seven sides.
It follows that every five-cycle leaf at the original bound contains an octagon.
-/

public section

namespace LinePackings.Census

theorem eight_cycle_six_empty_checked :
    FiniteSearch.checkTree terminal (children ⟨8,5,8⟩ 6)
      (fun _ => false) 7 (initial 6) = true := by
  decide +kernel

theorem eight_cycle_seven_empty_checked :
    FiniteSearch.checkTree terminal (children ⟨8,5,8⟩ 7)
      (fun _ => false) 7 (initial 7) = true := by
  decide +kernel

theorem eight_cycle_eight_empty_checked :
    FiniteSearch.checkTree terminal (children ⟨8,5,8⟩ 8)
      (fun _ => false) 7 (initial 8) = true := by
  decide +kernel

theorem eight_no_terminal_cycle_six {state : RawState}
    (hpath : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,8⟩ 6))
      (initial 6) state) (hterminal : terminal state = true) : False :=
  Bool.false_ne_true (FiniteSearch.accept_of_checkTree eight_cycle_six_empty_checked hpath hterminal)

theorem eight_no_terminal_cycle_seven {state : RawState}
    (hpath : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,8⟩ 7))
      (initial 7) state) (hterminal : terminal state = true) : False :=
  Bool.false_ne_true (FiniteSearch.accept_of_checkTree eight_cycle_seven_empty_checked hpath hterminal)

theorem eight_no_terminal_cycle_eight {state : RawState}
    (hpath : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,8⟩ 8))
      (initial 8) state) (hterminal : terminal state = true) : False :=
  Bool.false_ne_true (FiniteSearch.accept_of_checkTree eight_cycle_eight_empty_checked hpath hterminal)

theorem eight_terminal_cycle_le_five {cycle : ℕ} (hmax : cycle ≤ 8) {state : RawState}
    (hpath : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,8⟩ cycle))
      (initial cycle) state) (hterminal : terminal state = true) : cycle ≤ 5 := by
  by_contra h
  have hmin : 6 ≤ cycle := by omega
  interval_cases cycle
  · exact eight_no_terminal_cycle_six hpath hterminal
  · exact eight_no_terminal_cycle_seven hpath hterminal
  · exact eight_no_terminal_cycle_eight hpath hterminal

/-- With at most seven sides per face the five-cycle search has no terminal state. -/
theorem eight_cycle_five_cap_seven_empty_checked :
    FiniteSearch.checkTree terminal (children ⟨8,5,7⟩ 5)
      (fun _ => false) 7 (initial 5) = true :=
  PeelingCount.checkTree_of_missedFrom (accept := fun _ => false) (by decide +kernel)

theorem eight_no_terminal_cycle_five_cap_seven {state : RawState}
    (hpath : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,7⟩ 5)) (initial 5) state)
    (hterminal : terminal state = true) : False :=
  Bool.false_ne_true (FiniteSearch.accept_of_checkTree eight_cycle_five_cap_seven_empty_checked hpath hterminal)

theorem eight_cycle_five_terminal_has_octagon {state : RawState}
    (hpath : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,8⟩ 5))
      (initial 5) state) (hterminal : terminal state = true) :
    ∃ word ∈ state.faces, word.length = 8 := by
  by_contra h
  have initBound : ∀ f ∈ (initial 5).faces, f.length ≤ 8 := by simp [initial]
  have hsize : ∀ f ∈ state.faces, f.length ≤ 8 :=
    face_lengths_of_reachable (b := ⟨8,5,8⟩) (c := 5) hpath initBound
  have hseven (f : List ℕ) (hf : f ∈ state.faces) : f.length ≤ 7 := by
    have hle := hsize f hf
    have hne : f.length ≠ 8 := fun he => h ⟨f,hf,he⟩
    omega
  exact eight_no_terminal_cycle_five_cap_seven (state := state)
    (reachable_of_face_lengths (b := ⟨8,5,8⟩) (c := 5) (cap := 7) hpath hseven) hterminal

theorem eight_long_terminal_has_octagon {cycle : ℕ} (hmin : 5 ≤ cycle) (hmax : cycle ≤ 8)
    {state : RawState}
    (hpath : Relation.ReflTransGen (FiniteSearch.Step terminal (children ⟨8,5,8⟩ cycle))
      (initial cycle) state) (hterminal : terminal state = true) :
    cycle = 5 ∧ ∃ word ∈ state.faces, word.length = 8 := by
  have hcap := eight_terminal_cycle_le_five hmax hpath hterminal
  have hcycle : cycle = 5 := by omega
  subst cycle
  exact ⟨rfl,eight_cycle_five_terminal_has_octagon hpath hterminal⟩

end LinePackings.Census
