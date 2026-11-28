module

public import LinePackings.Geometry.SeedNeighborhoods
public import LinePackings.Optimality.RigidityMatrix

/-! # Nearby unit configurations have nearby congruent fixed-frame representatives -/

public section

namespace LinePackings

open Filter
open scoped Topology

theorem eventually_seed_frame_near {N : ℕ} {e : Fin 3 → Fin N}
    (P : SeededConfiguration e) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y in 𝓝 P.val, (∀ i, ‖Y i‖ = 1) →
      ∃ Z : Configuration 3 N, Congruent Y Z ∧ (∀ i, ‖Z i‖ = 1) ∧
        coherence Z = coherence Y ∧ Z (e 0) 1 = 0 ∧ Z (e 0) 2 = 0 ∧ Z (e 1) 2 = 0 ∧
        (∀ i k, |Z i k-seedNormalize P i k| < δ) := by
  let U : Set (Configuration 3 N) := {Z | ‖flattenConfiguration (Z-seedNormalize P)‖ < δ}
  have hcont : Continuous (fun Z : Configuration 3 N => ‖flattenConfiguration (Z-seedNormalize P)‖) := by
    apply Continuous.norm
    apply continuous_pi
    intro j
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.2).comp
      ((continuous_apply j.1).sub continuous_const)
  have hU : IsOpen U := isOpen_lt hcont continuous_const
  have hmem : seedNormalize P ∈ U := by
    change ‖flattenConfiguration (seedNormalize P-seedNormalize P)‖ < δ
    have hz : flattenConfiguration (seedNormalize P-seedNormalize P) = 0 := by
      ext j
      simp only [flattenConfiguration, Pi.sub_apply, sub_self, Pi.zero_apply, PiLp.zero_apply]
    rw [hz,norm_zero]
    exact hδ
  have hnear := eventually_seedNormalize_mem P hU hmem
  filter_upwards [hnear] with Y hY
  intro hunit
  obtain ⟨W,hW,hclose⟩ := hY (fun i => hunit _)
  have hcong : Congruent Y (seedNormalize W) := by rw [← hW]; exact congruent_seedNormalize W
  have hnorm : ∀ i, ‖seedNormalize W i‖ = 1 := by
    obtain ⟨A,hA⟩ := exists_seedNormalize_isometry W
    intro i
    rw [← hA i,A.norm_map,hW]
    exact hunit i
  obtain ⟨hz0,hz1,hz2⟩ := seedNormalize_gauge W
  refine ⟨seedNormalize W,hcong,hnorm,hcong.coherence_eq.symm,hz0,hz1,hz2,?_⟩
  intro i k
  have hb := norm_le_pi_norm (flattenConfiguration (seedNormalize W-seedNormalize P)) (i,k)
  simpa only [flattenConfiguration, Pi.sub_apply, PiLp.sub_apply, Real.norm_eq_abs] using
    lt_of_le_of_lt hb hclose

end LinePackings
