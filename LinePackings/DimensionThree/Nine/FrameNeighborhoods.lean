module

public import LinePackings.DimensionThree.Nine.Frames
public import LinePackings.Geometry.Frames.FrameNeighborhoods

/-! # Actual ambient neighborhoods of both nine-line reference frames -/

@[expose] public section

namespace LinePackings

open Filter
open scoped Topology

noncomputable def nineSeededFrame (second : Bool) (r : NineRoot) : SeededConfiguration nineSeedIndex :=
  ⟨nineFrame second r,(fun i => (nineFrame_realization second r).1.1 _),by
    rw [nine_seed_data _ (nineFrame_realization second r).2.1]
    exact (nineSeedGram second r).property⟩

theorem seedNormalize_nineSeededFrame (second : Bool) (r : NineRoot) :
    seedNormalize (nineSeededFrame second r) = nineFrame second r :=
  seedNormalize_of_nineGram second r _ (nineFrame_realization second r).2.1

theorem eventually_nine_frame_near (second : Bool) (r : NineRoot) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y in 𝓝 (nineFrame second r), (∀ i, ‖Y i‖ = 1) →
      ∃ Z : Configuration 3 9, Congruent Y Z ∧ (∀ i, ‖Z i‖ = 1) ∧
        coherence Z = coherence Y ∧ Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 1 2 = 0 ∧
        (∀ i k, |Z i k-nineFrame second r i k| < δ) := by
  have h := eventually_seed_frame_near (nineSeededFrame second r) hδ
  rw [seedNormalize_nineSeededFrame] at h
  change ∀ᶠ Y in 𝓝 (nineFrame second r), (∀ i, ‖Y i‖ = 1) →
      ∃ Z : Configuration 3 9, Congruent Y Z ∧ (∀ i, ‖Z i‖ = 1) ∧
        coherence Z = coherence Y ∧ Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 1 2 = 0 ∧
        (∀ i k, |Z i k-nineFrame second r i k| < δ) at h
  exact h

end LinePackings
