module

public import LinePackings.Certificates.Geometry.PetersenStressForm
public import LinePackings.Certificates.Geometry.SphericalStressResolved
import LinePackings.Certificates.Cases.Order10.Stress
import LinePackings.Geometry.Contact.ContactGirth

/-! # Geometric exclusion of the ten-line Petersen row -/

public section
namespace LinePackings.Certificates.StressMinor.Petersen
open Census Census.PackedDisk Schur LinePackings.Certificates.Map

/-- The signed Petersen map cannot be the complete contact map of the selected ten-line packing. -/
theorem impossible {cap : ℕ} {r : ℝ} {K : Set (Configuration 3 10)}
    (s : SelectedPeeling 10 cap r K) {ρ : RotationWitness 10} {e : CatalogueRotation 10}
    (hm : ρ.Matches e s.walk.length s.leaf.state) (rotation : checkRotation 10 row e = true)
    (geometry : (packedSectorsCheck (by decide : 0 < 10) row e && e.checkFaceConnectivity e.directedJoinTree) = true) :
    False := by
  have lower := half_lt_coherence_of_seven_le (by decide : 7 ≤ 10) s.packing.val s.packing.property.1
  have facts := s.rotation_facts hm
  apply impossible_of_positive_stress_form s hm (by decide) (lt_trans (by norm_num) lower) rotation geometry
    (stress10 12213 (by decide +kernel)) branch
  intro X rev orient w hw _ eqm bits
  have lower' : 1/2 < coherence X := by
    change 1/2 < coherence (s.inRotation ρ)
    rwa [facts.2.1]
  have signs : Realizes true row (mapCoordinates (fun i => signValue rev • X i)) := by
    rw [← mapCoordinates_orientation] at orient
    cases rev <;> simpa only [signValue,Bool.false_eq_true,ite_false,ite_true,one_smul,neg_one_smul,Pi.neg_def] using orient
  exact form ⟨X,facts.1⟩ lower' facts.2.2.2.1 w hw eqm bits signs

end LinePackings.Certificates.StressMinor.Petersen
