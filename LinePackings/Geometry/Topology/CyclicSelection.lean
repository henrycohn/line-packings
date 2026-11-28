module

public import LinePackings.Geometry.Peeling.ConnectedSelection
public import LinePackings.Geometry.Spherical.ProjectiveCycles

/-!
# Shortest cycles for the common selected configuration

The compact-family selector supplies the unit family, positive coherence,
upper bound below one, and strict stars needed by the cycle construction.
All selection properties and both cycles belong to the same configuration.
No cycle-existence or minimality hypothesis is added to the source premises.
-/

public section

namespace LinePackings

theorem exists_cyclic_contact_configuration {N : ℕ} (hN : 3 < N)
    {cap : ℝ} (hcap : cap < 1) (C : Set (Configuration 3 N)) (hC : IsCompact C)
    (hopen : IsOpen ((Subtype.val :
      {X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} → Configuration 3 N) ⁻¹' C))
    (hne : ({X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} \ C).Nonempty) :
    ∃ X : Configuration 3 N, ∃ hX : IsLinePacking X,
      coherence X ≤ cap ∧ X ∉ C ∧
      IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} X ∧
      StrictContactStars X ∧
      ((liftedContactGraph X).induce (liftedContactGraph X).support).Connected ∧
      ((projectiveContactGraph X).induce (projectiveContactGraph X).support).Connected ∧
      (∀ Y : Configuration 3 N, (∀ i, ‖Y i‖ = 1) → Y ∉ C →
        coherence Y ≤ coherence X →
          ¬ (contactsAt Y (coherence X) ⊂ contactsAt X (coherence X))) ∧
      ∃ u : LiftedVertex N, ∃ p : (liftedContactGraph X).Walk u (liftedAntipode u),
        (∀ v : LiftedVertex N, ∀ q : (liftedContactGraph X).Walk v (liftedAntipode v),
          p.length ≤ q.length) ∧
        3 ≤ p.length ∧ p.length ≤ N ∧
        (projectedAntipodalWalk hX.1 p).IsCycle ∧ (antipodalDoubleWalk p).IsCycle := by
  obtain ⟨X, hX, hbound, hout, hlocal, hstar, hlift, hproj, hminimal⟩ :=
    exists_connected_contact_configuration hN hcap C hC hopen hne
  have hpos := coherence_pos_of_dimension_lt_card hN X hX.1
  exact ⟨X, hX, hbound, hout, hlocal, hstar, hlift, hproj, hminimal,
    exists_shortest_projective_contact_cycle hX.1 hpos (hbound.trans_lt hcap) hstar⟩

end LinePackings
