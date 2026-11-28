module

public import LinePackings.DimensionThree.Eight.LocalIsolation
public import LinePackings.Geometry.Topology.CyclicSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The geometric selector for an eight-line counterexample

Compactness and relative openness of the actual Gram class are supplied
internally. The only counterexample premise is the source's nonempty
competitive complement. No isolation, stress, inverse, or normalization
condition is added to that premise.
-/

public section

namespace LinePackings

theorem exists_cyclic_eight_counterexample {c : ℝ} (hc : IsRoot8 c)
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
        (projectedAntipodalWalk hX.1 p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle := by
  obtain ⟨X,hX,hcap,hout,hmin,hstar,hlift,hproj,hcontact,u,p,hshort,_,hhi,hpc,hdc⟩ :=
    exists_cyclic_contact_configuration (by norm_num : 3 < 8)
      (by linarith only [hc.2.1] : c < 1) {X | GramMatches X (gram8 c)}
      (isCompact_gram8_class hc) (isOpen_competitive_gram8 hc) hne
  exact ⟨X,hX,hcap,hout,hmin,hstar,hlift,hproj,hcontact,u,p,hshort,
    four_le_lifted_antipodal_walk_length_of_seven_le (by norm_num) hX.1 p,hhi,hpc,hdc⟩

end LinePackings
