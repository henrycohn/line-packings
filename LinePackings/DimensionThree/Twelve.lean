module

public import LinePackings.Constructions
import LinePackings.Congruence
import LinePackings.DimensionThree.Twelve.Rhombicuboctahedron
import LinePackings.DimensionThree.Twelve.Completeness

public section
namespace LinePackings

/-- The twelve rhombicuboctahedral lines. -/
theorem main3_twelve :
    IsLeast (coherenceSpectrum 3 12) coherence12 ∧
    IsLinePacking rhombicuboctahedralLines ∧
    coherence rhombicuboctahedralLines = coherence12 ∧
    ∀ X : Configuration 3 12, IsLinePacking X →
      (coherence X = coherence12 ↔ Congruent X rhombicuboctahedralLines) := by
  have pack := rhombicuboctahedralLines_isLinePacking
  have value := coherence_rhombicuboctahedralLines
  refine ⟨⟨⟨rhombicuboctahedralLines, pack, value⟩, ?_⟩, pack, value, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    apply le_of_not_gt
    intro h
    exact h.ne ((congruent_rhombicuboctahedralLines_of_coherence_le X hX.1 h.le).coherence_eq.trans value)
  · intro X hX
    exact ⟨fun h => congruent_rhombicuboctahedralLines_of_coherence_le X hX.1 h.le,
      fun h => h.coherence_eq.trans value⟩

end LinePackings
