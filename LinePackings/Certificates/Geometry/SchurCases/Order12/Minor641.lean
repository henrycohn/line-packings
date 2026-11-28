module

public import LinePackings.Certificates.Geometry.SphericalStressSupportForm
public import LinePackings.Census.PackedDiskBridge.Replay
public import LinePackings.Census.PackedDisk.Tables.Order12
import LinePackings.Certificates.Geometry.SphericalStressMinorPaths
import LinePackings.Certificates.Geometry.RotationMatch
import LinePackings.Certificates.Cases.Order12.SupportBatch2
import LinePackings.DimensionThree.Twelve.CoherenceBound
import Mathlib.Tactic.NormNum

/-! # Mixed-minor exclusion of twelve-line row 641

Both possible noncyclic supports have eleven vertices. Seven vertices
induce disjoint short paths. The same ordered mixed minor determines the
last direction in both cases.
-/

public section
namespace LinePackings.Certificates.Schur.Cases.Order12
open Census Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map StressMinor

private noncomputable def row : ℕ := entry tab12 641
private def hint := Certificates.Cases.Order12.SupportBatch2.hints22[0]!
private def firstMask : ℕ := 0x8500012100040840201040084010120010140004014005001401000141000054
private def secondMask : ℕ := 0x8500012100040840201040084210120010142004014005001401000141000054
private def minor : Plan := ⟨0x983a4276510, 0xfff67ffff01, false, false⟩
private def orientations : Orientations := ⟨2, 0x1e188e034858500000008301f0fa1d0206, 2, 0x84014c19000000000108401521⟩
private def prefixRows : ℕ := 0xa987210
private def accepted (m : ℕ) : Bool := (m == firstMask || m == secondMask)

private theorem hint_checked : supportB row hint = true :=
  SupportMask.supportB_at (k := 0) Certificates.Cases.Order12.SupportBatch2.ok22 (by rfl) (by rfl)

private theorem routes_checked : SupportMask.check row hint
    (fun m => SupportMask.twoRegularB m || (accepted m && StressBranchCheck.check row m)) = true := by
  decide +kernel

private theorem orientation_checked : orientations.check row = true := by decide +kernel

private theorem support_form (X : LinePacking 3 12) (stars : StrictContactStars X.val)
    {b : Bool} (signs : Realizes true row (mapCoordinates (fun i => signValue b • X.val i)))
    (a : (contactsAt X.val (coherence X.val)) → ℝ) (ha : ∀ d, 0 ≤ a d)
    (heq : a ∈ equilibriumWeights X.val) (m : ℕ)
    (bits : ∀ d, stressDarts X.val a d ↔ m.testBit d = true) (ok : accepted m = true) :
    let f := supportLabel 12 m
    let M := (contactStressMatrix X.val a).submatrix f f
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin ≤ LinearMap.range (positionColumnMap (X.val ∘ f)) := by
  have hl : 1/2 < coherence X.val := (by norm_num : (1/2 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ X.property.1)
  have hsq := twelve_coherence_sq_gt_half _ X.property.1
  simp only [accepted, Bool.or_eq_true_iff, beq_iff_eq] at ok
  rcases ok with rfl | rfl
  · let _ : NeZero (supportLabels 12 firstMask).length := ⟨by decide +kernel⟩
    obtain ⟨hp, hker⟩ := minor.shortPaths_form (mask := firstMask) (by decide)
      prefixRows orientations orientation_checked (by decide +kernel) X hl hsq stars a ha heq bits signs
    exact ⟨hp, hker.le⟩
  · let _ : NeZero (supportLabels 12 secondMask).length := ⟨by decide +kernel⟩
    obtain ⟨hp, hker⟩ := minor.shortPaths_form (mask := secondMask) (by decide)
      prefixRows orientations orientation_checked (by decide +kernel) X hl hsq stars a ha heq bits signs
    exact ⟨hp, hker.le⟩

/-- The selected twelve-line packing's own terminal disk cannot match row 641. -/
theorem no_minor641 {cap : ℕ} {K : Set (Configuration 3 12)}
    (s : SelectedPeeling 12 cap coherence12 K) {l : PS} (he : SameLeaf s.leaf.state l)
    (hm : LeafIsoAt tab12 s.walk.length l 641) : False := by
  obtain ⟨e, _, hrot, hgeo⟩ := GeometryTables.decode_oriented
    (by decide +kernel : GeometryTables.checkCode (by decide : 0 < 12) row
      GeometryTables.Need.oriented.code = true)
  have hc : 0 < coherence s.packing.val := (by norm_num : (0 : ℝ) < 181/250).trans
    (twelve_coherence_gt_181_div_250 _ s.packing.property.1)
  have rotation : checkRotation 12 (entry tab12 641) e = true := hrot
  obtain ⟨ρ, _, hmatch⟩ := s.exists_packedRotationMatch le_rfl hc he hm rotation
  have facts := s.rotation_facts hmatch
  apply impossible_of_twelve_support_forms s hmatch hrot hgeo hint_checked routes_checked
  intro X b signs a ha heq m bits ok
  exact support_form ⟨X, facts.1⟩ facts.2.2.2.1 signs a ha heq m bits ok

end LinePackings.Certificates.Schur.Cases.Order12
