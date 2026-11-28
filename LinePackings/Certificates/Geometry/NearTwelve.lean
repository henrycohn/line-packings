module

public import LinePackings.Certificates.Geometry.Near
public import LinePackings.Certificates.Geometry.NearTwelveFrame
public import LinePackings.DimensionThree.Twelve.LocalIsolation
import Mathlib.Tactic.NormNum

/-! # Closing the twelve-line near-candidate leaves by geometric isolation -/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map

private theorem small_displacement {Q R : Configuration 3 12}
    (h : ∀ i k, |Q i k - R i k| ≤ (1/3001 : ℝ)) :
    displacementEnergy (Q - R) < (1/100000 : ℝ) := by
  have hk : ‖flattenConfiguration (Q-R)‖ ≤ (1/3001 : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/3001)).mpr
    intro j
    simpa only [Real.norm_eq_abs, flattenConfiguration, Pi.sub_apply, PiLp.sub_apply] using
      h j.1 j.2
  have he := displacementEnergy_le_flatten_norm_sq (Q-R)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1/3001 : ℝ))).mpr hk
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he, hs]

/-- Apply the same permutation, signs and ambient isometry to both frames.
The total squared displacement is invariant under the change of labels. -/
theorem transport_displacement {d n : ℕ} {R P : Configuration d n} (h : Congruent R P)
    (Q : Configuration d n) : ∃ Z, Congruent Q Z ∧ displacementEnergy (Z-P) = displacementEnergy (Q-R) := by
  obtain ⟨U,e,s,hs,hP⟩ := h
  let Z : Configuration d n := fun i => s i • U (Q (e i))
  refine ⟨Z, ⟨U,e,s,hs,fun _ => rfl⟩, ?_⟩
  unfold displacementEnergy
  calc
    _ = ∑ i, ‖(Q-R) (e i)‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply, Z, hP, ← smul_sub, ← map_sub, norm_smul, U.norm_map]
      rcases hs i with h | h <;> simp [h]
    _ = _ := Equiv.sum_comp e (fun i => ‖(Q-R) i‖^2)

/-- The bounds checked in the first-three frame imply congruence to the
specific twelve-line configuration in the twelve-line theorem. -/
theorem congruent_twelve_of_nearCandN {m : ℕ} (hm : m ≤ 12) {X : Configuration 3 12}
    (hu : ∀ i, ‖X i‖ = 1) (hc : coherence X ≤ coherence12) {a : List (ℕ × Bool)}
    (h : NearCandN m 12 (frameCoords twelveFrame) (1/3001) (mapCoordinates X) a) :
    Congruent X rhombicuboctahedralLines := by
  obtain ⟨Z,hZ,Q,hQ,hunit,hco,_,_,_,hclose⟩ :=
    exists_framed_of_nearCandN (by decide) hm (le_refl 12) hu
      TwelveFrame.pivots.1 TwelveFrame.pivots.2 h
  have hXQ : Congruent X Q := hZ.trans hQ
  obtain ⟨V, hV, hdist⟩ := transport_displacement TwelveFrame.congruent_frame.symm Q
  exact hXQ.trans (hV.trans <| rhombicuboctahedral_local_isolation V (hV.unit_norm hunit)
    (hV.coherence_eq ▸ hco.trans hc) (hdist ▸ small_displacement hclose))

end LinePackings.Certificates
