module

public import LinePackings.DimensionThree.Eight.PeelingLeaves
public import LinePackings.DimensionThree.Eight.AngleContactExclusions
public import LinePackings.Geometry.Peeling.SelectedPeeling
import Mathlib.Tactic.Linarith

/-! # Selected eight-line counterexamples with their actual terminal states

The contained selector chooses both the packing and its shortest walk. The
peeling producer uses that same cut. The cycle-four-or-five theorem is a
projection of this selection.
-/

public section

namespace LinePackings

open scoped OnePoint Classical

/-- The chosen competitive nonmember and the reachable leaf from its own
shortest antipodal walk. -/
abbrev EightCounterexample (r : ℝ) :=
  SelectedPeeling 8 8 r {X | GramMatches X (gram8 r)}

abbrev EightCounterexample.leaf {r : ℝ} (s : EightCounterexample r) :
    EightPeelingLeaf s.packing s.walk.length := SelectedPeeling.leaf s

theorem exists_eight_counterexample_peeling_leaf {c : ℝ} (hc : IsRoot8 c)
    (hne : ({X : Configuration 3 8 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} \
      {X | GramMatches X (gram8 c)}).Nonempty) :
    Nonempty (EightCounterexample c) :=
  exists_selected_peeling (N := 8) (cap := 8) (by decide) (by decide)
    (by linarith only [hc.2.1] : c < 1) {X | GramMatches X (gram8 c)}
    (isCompact_gram8_class hc) (isOpen_competitive_gram8 hc)
    (fun P _ hp hs => contactFace_ncard_le_order P hp hs) hne

theorem EightCounterexample.cycle_four_or_five {r : ℝ} (chosen : EightCounterexample r) :
    chosen.walk.length = 4 ∨ chosen.walk.length = 5 := by
  have hlo := chosen.length_ge_four
  have hhi := chosen.leaf.cycle_le_five chosen.length_le_order
  omega

theorem exists_cyclic_eight_counterexample_two_cycles {c : ℝ} (hc : IsRoot8 c)
    (hne : ({X : Configuration 3 8 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} \
      {X | GramMatches X (gram8 c)}).Nonempty) :
    ∃ X : Configuration 3 8, ∃ hX : IsLinePacking X,
      coherence X ≤ c ∧ ¬ GramMatches X (gram8 c) ∧
      IsLocalMinOn coherence {Y : Configuration 3 8 | ∀ i, ‖Y i‖ = 1} X ∧
      StrictContactStars X ∧
      ((liftedContactGraph X).induce (liftedContactGraph X).support).Connected ∧
      ((projectiveContactGraph X).induce (projectiveContactGraph X).support).Connected ∧
      (∀ Y : Configuration 3 8, (∀ i, ‖Y i‖ = 1) → ¬ GramMatches Y (gram8 c) →
        coherence Y ≤ coherence X → ¬ (contactsAt Y (coherence X) ⊂ contactsAt X (coherence X))) ∧
      ∃ u : LiftedVertex 8, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
        (∀ v : LiftedVertex 8, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
          p.length ≤ q.length) ∧
        4 ≤ p.length ∧ p.length ≤ 8 ∧
        (projectedAntipodalWalk hX.1 p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle ∧
        (∀ which : Fin 3, contactMatrix X ≠
          eightAngleContactPattern ((![0,1,5] : Fin 3 → Fin 9) which)) ∧
        (p.length = 4 ∨ p.length = 5) ∧
        (p.length = 5 → ∃ x : ContactFaceBase (⟨X,hX⟩ : LinePacking 3 8),
          (contactFaceVertices (⟨X,hX⟩ : LinePacking 3 8) x).ncard = 8) := by
  obtain ⟨chosen⟩ := exists_eight_counterexample_peeling_leaf hc hne
  have hcases (which : Fin 3) : contactMatrix chosen.packing.val ≠
      eightAngleContactPattern ((![0,1,5] : Fin 3 → Fin 9) which) := by
    intro hpattern
    exact eight_angle_three_contact_patterns_impossible which chosen.packing chosen.stars hpattern
  exact ⟨chosen.packing.val,chosen.packing.property,chosen.competitive,chosen.not_candidate,
    chosen.local_minimum,chosen.stars,chosen.lifted_connected,chosen.projective_connected,
    chosen.contact_minimal,chosen.start,chosen.walk,chosen.shortest,chosen.length_ge_four,
    chosen.length_le_order,chosen.projected_cycle,chosen.doubled_cycle,hcases,
    chosen.cycle_four_or_five,chosen.leaf.exists_octagon⟩

end LinePackings
