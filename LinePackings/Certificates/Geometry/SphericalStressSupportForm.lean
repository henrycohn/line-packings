module

public import LinePackings.Certificates.Geometry.SphericalStressResolved
public import LinePackings.Constructions
import LinePackings.DimensionThree.Twelve.CoherenceBound
import LinePackings.DimensionThree.Twelve.Rhombicuboctahedron
import Mathlib.Tactic.NormNum

/-! # Using checked mixed-minor forms on the twelve-line stress supports -/

public section
namespace LinePackings.Certificates.Schur
open Census Census.PackedDisk LinePackings.Certificates.Map

/-- A support certificate can combine exact stress forms with the degree-two
exclusion. Each remaining form is checked on the mask of the actual stress. -/
theorem impossible_of_twelve_support_forms {cap t hint : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {ρ : RotationWitness 12} {e : CatalogueRotation 12}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (rotation : checkRotation 12 t e = true)
    (geometry : (packedSectorsCheck (by decide : 0 < 12) t e &&
      e.checkFaceConnectivity e.directedJoinTree) = true)
    (source : supportB t hint = true) {accept : ℕ → Bool}
    (routes : SupportMask.check t hint
      (fun m => SupportMask.twoRegularB m || (accept m && StressBranchCheck.check t m)) = true)
    (form : let X := s.inRotation ρ
      ∀ reverse, Realizes true t (mapCoordinates (fun i => signValue reverse • X i)) →
        ∀ a : (contactsAt X (coherence X)) → ℝ, (∀ p, 0 ≤ a p) → a ∈ equilibriumWeights X →
        ∀ m, (∀ d, stressDarts X a d ↔ m.testBit d = true) → accept m = true →
          let f := supportLabel 12 m
          let M := (contactStressMatrix X a).submatrix f f
          M.PosSemidef ∧ LinearMap.ker M.mulVecLin ≤ LinearMap.range (positionColumnMap (X ∘ f))) :
    False := by
  have hwidth : 12 ≤ 12 := le_rfl
  obtain ⟨ht, hf⟩ := checkRotation_sound rotation
  obtain ⟨hs, hj⟩ := Bool.and_eq_true_iff.mp geometry
  have lower := twelve_coherence_gt_181_div_250 _ s.packing.property.1
  have hl : 1/2 < coherence s.packing.val := (by norm_num : (1/2 : ℝ) < 181/250).trans lower
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 1/2).trans hl
  obtain ⟨reverse, orient⟩ := exists_oriented_realization_of_match s hm ht hc hwidth hs hf hj
  have same := (s.rotation_facts hm).2.1
  have hu := s.competitive.trans_lt coherence12_lt_three_quarters
  apply impossible_of_routed_support s hm ht hwidth (same ▸ hl) (same ▸ hu) orient
    (supportB_true source) (fun _ hS hne => SupportMask.twoRegular_or_resolved source routes hS hne)
  · intro S cyc
    exact Or.inr ⟨cyc, (twelve_coherence_sq_gt_half _ (s.rotation_facts hm).1.1).ne'⟩
  · intro X V a heq ha _ _ hvar m bits hit
    obtain ⟨accepted, branch⟩ := Bool.and_eq_true_iff.mp hit
    have signed : Realizes true t (mapCoordinates (fun i => signValue reverse • X i)) := by
      rw [← mapCoordinates_orientation] at orient
      cases reverse <;> simpa only [signValue, Bool.false_eq_true, ite_false, ite_true,
        one_smul, neg_one_smul, Pi.neg_def] using orient
    exact rotation_on_support_of_stress_form s hm ht hwidth (same ▸ hc) branch V a ha heq bits hvar
      (form reverse signed a ha heq m bits accepted)

end LinePackings.Certificates.Schur
