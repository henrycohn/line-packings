module

public import LinePackings.DimensionThree.Nine.ALocalIsolation
public import LinePackings.DimensionThree.Nine.BLocalIsolation

/-!
# Compactness and relative openness of the full two-class nine-line family

Both distinct source Gram classes are retained. Each actual class is locally
isolated; their union is the family excluded in the counterexample selector.
This is not global optimality or exhaustive classification.
-/

public section

namespace LinePackings

theorem isOpen_competitive_nine_classes {c : ℝ} (hc : IsRoot9 c) :
    IsOpen ((Subtype.val : {X : Configuration 3 9 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} →
      Configuration 3 9) ⁻¹' {X | GramMatches X (gram9a c) ∨ GramMatches X (gram9b c)}) := by
  change IsOpen (((Subtype.val : {X : Configuration 3 9 | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ c} →
      Configuration 3 9) ⁻¹' {X | GramMatches X (nineGram false c)}) ∪
    (Subtype.val ⁻¹' {X | GramMatches X (nineGram true c)}))
  exact (NineAIsolation.isOpen_competitive hc).union (NineBIsolation.isOpen_competitive hc)

theorem isCompact_nine_classes {c : ℝ} (hc : IsRoot9 c) :
    IsCompact {X : Configuration 3 9 | GramMatches X (gram9a c) ∨ GramMatches X (gram9b c)} := by
  change IsCompact ({X : Configuration 3 9 | GramMatches X (nineGram false c)} ∪
    {X | GramMatches X (nineGram true c)})
  exact (NineAIsolation.isCompact_class hc).union (NineBIsolation.isCompact_class hc)

end LinePackings
