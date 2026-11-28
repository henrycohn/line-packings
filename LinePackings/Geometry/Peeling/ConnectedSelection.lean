module

public import LinePackings.Geometry.Spherical.ProjectiveContacts
public import LinePackings.Geometry.GeometricSelection

/-!
# The common selector with connected contact cores

The compact-family selector and the contact connectedness theorem apply to
the same configuration. Compactness, relative openness, and a counterexample
outside the family are the original source premises. Connectedness is proved
from its output, alongside the unchanged local and contact-loss minimality.
-/

public section

namespace LinePackings

/-- The actual selected configuration has nonempty connected lifted and
projective contact cores, in addition to every original selection property. -/
theorem exists_connected_contact_configuration {N : ℕ} (hN : 3 < N)
    {cap : ℝ} (hcap : cap < 1) (C : Set (Configuration 3 N)) (hC : IsCompact C)
    (hopen : IsOpen ((Subtype.val :
      {X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} → Configuration 3 N) ⁻¹' C))
    (hne : ({X : Configuration 3 N | (∀ i, ‖X i‖ = 1) ∧ coherence X ≤ cap} \ C).Nonempty) :
    ∃ X : Configuration 3 N, IsLinePacking X ∧ coherence X ≤ cap ∧ X ∉ C ∧
      IsLocalMinOn coherence {Y : Configuration 3 N | ∀ i, ‖Y i‖ = 1} X ∧
      StrictContactStars X ∧
      ((liftedContactGraph X).induce (liftedContactGraph X).support).Connected ∧
      ((projectiveContactGraph X).induce (projectiveContactGraph X).support).Connected ∧
      (∀ Y : Configuration 3 N, (∀ i, ‖Y i‖ = 1) → Y ∉ C →
        coherence Y ≤ coherence X →
          ¬ (contactsAt Y (coherence X) ⊂ contactsAt X (coherence X))) := by
  obtain ⟨X, hX, hbound, hout, hlocal, hstar, hminimal⟩ :=
    exists_strict_contact_configuration hN hcap C hC hopen hne
  have hstars : StrictContactStars X := by
    intro i hne u hu hperp
    obtain ⟨j, hj⟩ := hne
    have hcontact := mem_contactNeighbors.mp hj
    obtain ⟨k, hki, hkc, hkpos⟩ := hstar i ⟨j, hcontact⟩ u hu hperp
    exact ⟨k, mem_contactNeighbors.mpr ⟨hki, hkc⟩, hkpos⟩
  have hpos := coherence_pos_of_dimension_lt_card hN X hX.1
  have hc1 := hbound.trans_lt hcap
  exact ⟨X, hX, hbound, hout, hlocal, hstars,
    lifted_contact_core_connected hX.1 hpos hc1 hstars,
    projective_contact_core_connected hX.1 hpos hc1 hstars, hminimal⟩

end LinePackings
