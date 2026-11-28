module

public import LinePackings.DimensionThree.Eight.Frames
public import LinePackings.Geometry.SeedNeighborhoods
public import LinePackings.Optimality.RigidityMatrix
import Mathlib.Tactic.FunProp

/-!
# Actual nearby eight-line packings have nearby fixed-frame representatives

Every sufficiently near unit configuration has a congruent representative
in the three zero-coordinate gauges, as close to the reference as prescribed.
Its unit norms and coherence are preserved. The neighboring Gram matrix and
contact set are allowed to change. No isolation or inverse estimate is used.
-/

@[expose] public section

namespace LinePackings

open Filter
open scoped Topology

noncomputable def eightSeededFrame (r : EightRoot) : SeededConfiguration eightSeedIndex :=
  ⟨eightFrame r, (fun i => (eightFrame_realization r).1.1 _), by
    rw [eight_seed_data _ (eightFrame_realization r).2.1]
    exact (eightSeedGram r).property⟩

theorem seedNormalize_eightSeededFrame (r : EightRoot) :
    seedNormalize (eightSeededFrame r) = eightFrame r :=
  seedNormalize_of_gram8 r _ (eightFrame_realization r).2.1

theorem eventually_eight_frame_near (r : EightRoot) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y in 𝓝 (eightFrame r), (∀ i, ‖Y i‖ = 1) →
      ∃ Z : Configuration 3 8, Congruent Y Z ∧ (∀ i, ‖Z i‖ = 1) ∧
        coherence Z = coherence Y ∧ Z 0 1 = 0 ∧ Z 0 2 = 0 ∧ Z 1 2 = 0 ∧
        (∀ i k, |Z i k-eightFrame r i k| < δ) := by
  let U : Set (Configuration 3 8) := {Z | ‖flattenConfiguration (Z-eightFrame r)‖ < δ}
  have hcont : Continuous (fun Z : Configuration 3 8 => ‖flattenConfiguration (Z-eightFrame r)‖) := by
    apply Continuous.norm
    apply continuous_pi
    intro j
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.2).comp
      (((continuous_apply j.1).sub continuous_const))
  have hU : IsOpen U := isOpen_lt hcont continuous_const
  have hmem : seedNormalize (eightSeededFrame r) ∈ U := by
    rw [seedNormalize_eightSeededFrame]
    change ‖flattenConfiguration (eightFrame r-eightFrame r)‖ < δ
    have hz : flattenConfiguration (eightFrame r-eightFrame r) = 0 := by
      ext j
      simp only [flattenConfiguration, Pi.sub_apply, sub_self, Pi.zero_apply, PiLp.zero_apply]
    rw [hz, norm_zero]
    exact hδ
  have hnear := eventually_seedNormalize_mem (eightSeededFrame r) hU hmem
  filter_upwards [hnear] with Y hY
  intro hunit
  obtain ⟨W, hW, hclose⟩ := hY (fun i => hunit _)
  have hcong : Congruent Y (seedNormalize W) := by
    rw [← hW]
    exact congruent_seedNormalize W
  have hnorm : ∀ i, ‖seedNormalize W i‖ = 1 := by
    obtain ⟨A, hA⟩ := exists_seedNormalize_isometry W
    intro i
    rw [← hA i, A.norm_map, hW]
    exact hunit i
  obtain ⟨hz0, hz1, hz2⟩ := seedNormalize_gauge W
  refine ⟨seedNormalize W, hcong, hnorm, hcong.coherence_eq.symm, hz0, hz1, hz2, ?_⟩
  intro i k
  have hb := norm_le_pi_norm (flattenConfiguration (seedNormalize W-eightFrame r)) (i,k)
  have h := lt_of_le_of_lt hb hclose
  simpa only [flattenConfiguration, Pi.sub_apply, PiLp.sub_apply, Real.norm_eq_abs] using h

end LinePackings
