module

public import LinePackings.DimensionThree.Nine.LocalIsolation
public import LinePackings.Geometry.Topology.CyclicSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The actual counterexample selector outside both nine-line Gram classes -/

public section

namespace LinePackings

theorem exists_cyclic_nine_counterexample {c : ℝ} (hc : IsRoot9 c)
    (hne : ({X : Configuration 3 9 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} \
      {X | GramMatches X (gram9a c) ∨ GramMatches X (gram9b c)}).Nonempty) :
    ∃ X : Configuration 3 9, ∃ hX : IsLinePacking X,
      coherence X ≤ c ∧ ¬(GramMatches X (gram9a c) ∨ GramMatches X (gram9b c)) ∧
      IsLocalMinOn coherence {Y : Configuration 3 9 | ∀ i, ‖Y i‖ = 1} X ∧
      StrictContactStars X ∧
      ((liftedContactGraph X).induce (liftedContactGraph X).support).Connected ∧
      ((projectiveContactGraph X).induce (projectiveContactGraph X).support).Connected ∧
      (∀ Y : Configuration 3 9, (∀ i, ‖Y i‖ = 1) →
        ¬(GramMatches Y (gram9a c) ∨ GramMatches Y (gram9b c)) →
        coherence Y ≤ coherence X → ¬(contactsAt Y (coherence X) ⊂ contactsAt X (coherence X))) ∧
      ∃ u : LiftedVertex 9, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
        (∀ v : LiftedVertex 9, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
          p.length ≤ q.length) ∧
        4 ≤ p.length ∧ p.length ≤ 9 ∧
        (projectedAntipodalWalk hX.1 p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle := by
  obtain ⟨X,hX,hcap,hout,hmin,hstar,hlift,hproj,hcontact,u,p,hshort,_,hhi,hpc,hdc⟩ :=
    exists_cyclic_contact_configuration (by norm_num : 3 < 9)
      (by linarith only [hc.2.1] : c < 1) {X | GramMatches X (gram9a c) ∨ GramMatches X (gram9b c)}
      (isCompact_nine_classes hc) (isOpen_competitive_nine_classes hc) hne
  exact ⟨X,hX,hcap,hout,hmin,hstar,hlift,hproj,hcontact,u,p,hshort,
    four_le_lifted_antipodal_walk_length_of_seven_le (by norm_num) hX.1 p,hhi,hpc,hdc⟩

end LinePackings
