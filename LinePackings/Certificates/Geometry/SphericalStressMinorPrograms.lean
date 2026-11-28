module

public import LinePackings.Certificates.Geometry.SphericalStressMinorPaths
public import LinePackings.Certificates.Geometry.SphericalStressMinorPivots
public import LinePackings.Certificates.Geometry.SphericalStressScaledMinor
public import LinePackings.Certificates.Geometry.SphericalStressSupportForm
public import LinePackings.Certificates.Geometry.RotationMatch
import LinePackings.DimensionThree.Twelve.CoherenceBound
import LinePackings.Geometry.Contact.ExactSignedContactLift
import Mathlib.Tactic.NormNum

/-! # Combined Schur and mixed-minor certificates for a twelve-line row -/

@[expose] public section
namespace LinePackings.Certificates.StressMinor
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map Schur

inductive PositiveBlock where
  | shortPaths
  | pivots (E : Elimination)
  | scaled (A : Scaling)

structure MinorProgram where
  minor : Plan
  rows : ℕ
  positive : PositiveBlock

noncomputable def MinorProgram.check (p : MinorProgram) (o : Orientations) (t mask : ℕ) : Bool :=
  let n := (supportLabels 12 mask).length
  if h : n = 0 then false else
    letI : NeZero n := ⟨h⟩
    let f := supportLabel 12 mask
    let pattern := fun i j => maskPattern mask (f i) (f j)
    let signs := Orientations.marks (signBits o.entries o.length)
    match p.positive with
    | .shortPaths => p.minor.shortPathsCheck p.rows f pattern signs
    | .pivots E => p.minor.pivotPrefixCheck p.rows E f pattern signs
    | .scaled A => p.minor.scaledCheck p.rows A t f pattern signs

structure MinorPrograms where
  orientations : Orientations
  blocks : List (ℕ × MinorProgram)

noncomputable def MinorPrograms.check (p : MinorPrograms) (t : ℕ) : Bool :=
  p.orientations.check t && p.blocks.all (fun (m, b) => b.check p.orientations t m)

def MinorPrograms.covers (p : MinorPrograms) (m : ℕ) : Bool :=
  p.blocks.any fun (key, _) => key == m

theorem MinorPrograms.stress_form {t mask : ℕ} (p : MinorPrograms)
    (check : p.check t = true) (hit : p.covers mask = true)
    (X : LinePacking 3 12) (stars : StrictContactStars X.val)
    (contacts : contactMatrix X.val = maskPattern (dmask t))
    (a : (contactsAt X.val (coherence X.val)) → ℝ) (ha : ∀ d, 0 ≤ a d)
    (heq : a ∈ equilibriumWeights X.val)
    (bits : ∀ d, stressDarts X.val a d ↔ mask.testBit d = true) {reverse : Bool}
    (signs : Realizes true t (mapCoordinates (fun i => signValue reverse • X.val i))) :
    let f := supportLabel 12 mask
    let M := (contactStressMatrix X.val a).submatrix f f
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap (X.val ∘ f)) := by
  obtain ⟨ho, hblocks⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨⟨m, b⟩, hb, hm⟩ := List.any_eq_true.mp hit
  have hm' : m = mask := beq_iff_eq.mp hm
  subst m
  have hcheck : b.check p.orientations t mask = true := List.all_eq_true.mp hblocks _ hb
  by_cases hempty : (supportLabels 12 mask).length = 0
  · simp only [MinorProgram.check, hempty, dite_true, Bool.false_eq_true] at hcheck
  · let _ : NeZero (supportLabels 12 mask).length := ⟨hempty⟩
    have lower := twelve_coherence_gt_181_div_250 _ X.property.1
    have hc : 1/2 < coherence X.val := (by norm_num : (1/2 : ℝ) < 181/250).trans lower
    cases hform : b.positive with
    | shortPaths =>
        simp only [MinorProgram.check, hempty, dite_false, hform] at hcheck
        exact b.minor.shortPaths_form (by decide) b.rows p.orientations ho hcheck X hc
          (twelve_coherence_sq_gt_half _ X.property.1) stars a ha heq bits signs
    | pivots E =>
        simp only [MinorProgram.check, hempty, dite_false, hform] at hcheck
        exact b.minor.pivotPrefix_form (by decide) b.rows E p.orientations ho hcheck X hc
          stars a ha heq bits signs
    | scaled A =>
        simp only [MinorProgram.check, hempty, dite_false, hform] at hcheck
        exact b.minor.scaled_form b.rows A p.orientations ho hcheck X lower.le stars contacts a ha heq bits signs

private theorem contactMatrix_eq_maskPattern {cap t : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {w : RotationWitness 12} {e : CatalogueRotation 12}
    (hm : w.Matches e s.walk.length s.leaf.state) (hrot : checkRotation 12 t e = true)
    (hc : 0 < coherence (s.inRotation w)) :
    contactMatrix (s.inRotation w) = maskPattern (dmask t) := by
  funext i j
  let d := 24*i.val+2*j.val
  have bit (b : Bool) : (dmask t).testBit (d+b.toNat) = true ↔
      contactMatrix (s.inRotation w) i j = some b := by
    rw [dmask_testBit]
    exact (s.rotation_dart_iff hm (checkRotation_sound hrot).1 hc i j b).trans
      (contactMatrix_eq_some_iff _ hc i j b).symm
  have hfalse : (dmask t).testBit d = true ↔ contactMatrix (s.inRotation w) i j = some false :=
    bit false
  have htrue : (dmask t).testBit (d+1) = true ↔ contactMatrix (s.inRotation w) i j = some true :=
    bit true
  change _ = if (dmask t).testBit d then some false else
    if (dmask t).testBit (d+1) then some true else none
  by_cases h₀ : (dmask t).testBit d = true
  · rw [ite_eq_left h₀]
    exact hfalse.mp h₀
  · rw [ite_eq_right h₀]
    by_cases h₁ : (dmask t).testBit (d+1) = true
    · rw [ite_eq_left h₁]
      exact htrue.mp h₁
    · rw [ite_eq_right h₁]
      apply Option.eq_none_iff_forall_ne_some.mpr
      rintro (_ | _) h
      · exact h₀ (hfalse.mpr h)
      · exact h₁ (htrue.mpr h)

/-- The numerical banks may choose either a Gaussian elimination program
or a signed mixed minor for each actual positive support. -/
theorem impossible_of_minor_programs {cap t hint : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {w : RotationWitness 12} {e : CatalogueRotation 12}
    (hm : w.Matches e s.walk.length s.leaf.state) (hrot : checkRotation 12 t e = true)
    (hgeo : (packedSectorsCheck (by decide : 0 < 12) t e &&
      e.checkFaceConnectivity e.directedJoinTree) = true)
    (source : supportB t hint = true) (schur : Programs) (minors : MinorPrograms)
    (hschur : schur.check 12 t = true) (hminors : minors.check t = true)
    (coverage : SupportMask.check t hint (fun m => SupportMask.twoRegularB m ||
      ((schur.covers m || minors.covers m) && StressBranchCheck.check t m)) = true) : False := by
  have facts := s.rotation_facts hm
  have hc : 0 < coherence (s.inRotation w) := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ facts.1.1)
  have contacts := contactMatrix_eq_maskPattern s hm hrot hc
  apply impossible_of_twelve_support_forms s hm hrot hgeo source coverage
  intro X b signs a ha heq m bits cover
  rcases Bool.or_eq_true_iff.mp cover with hit | hit
  · obtain ⟨ps, ker⟩ := schur.stress_form (by decide) hschur hit X hc a ha heq bits signs
    exact ⟨ps, ker.le⟩
  · obtain ⟨ps, ker⟩ := minors.stress_form hminors hit ⟨X, facts.1⟩ facts.2.2.2.1 contacts a ha heq bits signs
    exact ⟨ps, ker.le⟩

/-- For a trivalently propagated stress the mixed minor is used on the full dart mask. -/
theorem impossible_of_positive_minor_program {cap t : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {w : RotationWitness 12} {e : CatalogueRotation 12}
    (hm : w.Matches e s.walk.length s.leaf.state) (hrot : checkRotation 12 t e = true)
    (hgeo : (packedSectorsCheck (by decide : 0 < 12) t e &&
      e.checkFaceConnectivity e.directedJoinTree) = true)
    (source : PosStress t) (minors : MinorPrograms) (hminors : minors.check t = true)
    (hit : minors.covers (dmask t) = true) (branch : StressBranchCheck.check t (dmask t) = true) :
    False := by
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  have facts := s.rotation_facts hm
  have contacts := contactMatrix_eq_maskPattern s hm hrot (facts.2.1 ▸ hc)
  apply impossible_of_positive_stress_form s hm le_rfl hc hrot hgeo source branch
  intro X b signs a ha _ heq bits
  have signed : Realizes true t (mapCoordinates (fun i => signValue b • X i)) := by
    rw [← mapCoordinates_orientation] at signs
    cases b <;> simpa only [signValue, Bool.false_eq_true, ite_false, ite_true,
      one_smul, neg_one_smul, Pi.neg_def] using signs
  exact minors.stress_form hminors hit ⟨X, facts.1⟩ facts.2.2.2.1 contacts a ha heq bits signed

end LinePackings.Certificates.StressMinor
