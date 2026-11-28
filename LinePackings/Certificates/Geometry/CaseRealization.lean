module

public import LinePackings.Certificates.Geometry.RotationMatch
public import LinePackings.Certificates.Geometry.GramOrientedRealization
public import LinePackings.Certificates.GeometryTables.Checks
import LinePackings.Certificates.Map.OrientReal
import LinePackings.Congruence

/-! # Applying a row's geometry checks to the selected packing -/

public section
namespace LinePackings
open Census

theorem SelectedPeeling.congruent_inRotation {N cap : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) (w : RotationWitness N) :
    Congruent s.packing.val (s.inRotation w) :=
  s.leaf.congruent.trans ((congruent_reindex _ _).trans
    (congruent_signs _ _ (fun i => signValue_unit (w.switches i))))

end LinePackings

namespace LinePackings.Certificates
open Census Census.PackedDisk Census.PackedDiskBridge GeometryTables LinePackings.Certificates.Map

/-- The rotation checked for this row is realized by the disk of the selected packing. -/
theorem exists_packedRotationMatch_of_geometry {N cap i : ℕ} {r : ℝ}
    {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    (hn : N ≤ 12) (hc : 0 < coherence s.packing.val)
    {l : PS} {tab : List ℕ} (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l i)
    {hN : 0 < N} {need : Need}
    (geometry : ∃ e, decodeRotation? N (entry tab i) = some e ∧
      checkRotation N (entry tab i) e = true ∧ extra hN (entry tab i) e need = true) :
    ∃ (e : CatalogueRotation N) (w : RotationWitness N), w.Matches e s.walk.length s.leaf.state ∧
      checkRotation N (entry tab i) e = true ∧ extra hN (entry tab i) e need = true := by
  obtain ⟨e, _, hcheck, hgeometry⟩ := geometry
  obtain ⟨w, _, hw⟩ := s.exists_packedRotationMatch hn hc he hm hcheck
  exact ⟨e, w, hw, hcheck, hgeometry⟩

/-- A determinant sign conflict on the checked row is impossible in the selected packing. -/
theorem not_conflict_of_match {nc : Bool} {N cap t : ℕ} {r : ℝ}
    {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N}
    (rotation : checkRotation N t e = true) (geometry : extra hN t e .oriented = true) :
    ¬ Conflict nc t := by
  obtain ⟨hd, hf⟩ := checkRotation_sound rotation
  obtain ⟨hs, hj⟩ := Bool.and_eq_true_iff.mp geometry
  obtain ⟨b, hb⟩ := exists_oriented_realization_of_match (nc := nc) s hm hd hc hn hs hf hj
  exact fun conflict => conflict_unrealizable conflict ⟨orientRows b (mapCoordinates (s.inRotation w)), hb⟩

/-- An oriented Gram rule uses the same rotation for the sign constraints and the Gram entries. -/
theorem not_gramOrientInfeasible_of_match {N cap t : ℕ} {r : ℝ}
    {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N}
    (rotation : checkRotation N t e = true) (geometry : extra hN t e .oriented = true)
    {P : GPar} (lo : (P.loN : ℝ) ≤ P.loD * coherence s.packing.val)
    (hi : (P.hiD : ℝ) * coherence s.packing.val ≤ P.hiN) :
    ¬ GramOrientInfeasible P t := by
  obtain ⟨hd, hf⟩ := checkRotation_sound rotation
  obtain ⟨hs, hj⟩ := Bool.and_eq_true_iff.mp geometry
  obtain ⟨b, hu, ho, hg⟩ := exists_oriented_gram_of_match s hm hd hc hn hs hf hj lo hi
  exact fun rule => rule ⟨_, orientRows b (mapCoordinates (s.inRotation w)), hu, ho, hg⟩

/-- The Gram vector constraints checked on this row hold in the selected packing. -/
theorem not_gramVecInfeasible_of_checked_match {N cap t : ℕ} {r : ℝ}
    {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (hc : 0 < coherence s.packing.val)
    {hN : 0 < N} (rotation : checkRotation N t e = true)
    (geometry : extra hN t e .sectors = true)
    {P : GPar} (lo : (P.loN : ℝ) ≤ P.loD * coherence s.packing.val)
    (hi : (P.hiD : ℝ) * coherence s.packing.val ≤ P.hiN) :
    ¬ GramVecInfeasible P t := by
  have same := (s.rotation_facts hm).2.1
  exact not_gramVecInfeasible_of_match s hm (checkRotation_sound rotation).1 geometry
    (same ▸ hc) (same ▸ lo) (same ▸ hi)

/-- Recover the determinant signs and Gram system for replay rules that
also use the packing's isolated vertices or local minimality. -/
theorem exists_oriented_gramSat_of_checked_match {N cap t : ℕ} {r : ℝ}
    {K : Set (Configuration 3 N)} (s : SelectedPeeling N cap r K)
    {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (hn : N ≤ 12)
    (hc : 0 < coherence s.packing.val) {hN : 0 < N}
    (rotation : checkRotation N t e = true) (geometry : extra hN t e .oriented = true)
    {P : GPar} (lo : (P.loN : ℝ) ≤ P.loD * coherence s.packing.val)
    (hi : (P.hiD : ℝ) * coherence s.packing.val ≤ P.hiN) :
    ∃ b, Realizes true t (orientRows b (mapCoordinates (s.inRotation w))) ∧
      GramSat P t (coherence (s.inRotation w)) (mapGram (s.inRotation w)) := by
  obtain ⟨hd, hf⟩ := checkRotation_sound rotation
  obtain ⟨hs, hj⟩ := Bool.and_eq_true_iff.mp geometry
  obtain ⟨b, hb⟩ := exists_oriented_realization_of_match s hm hd hc hn hs hf hj
  have same := (s.rotation_facts hm).2.1
  exact ⟨b, hb, gramSat_of_match s hm hd hs (same ▸ hc) (same ▸ lo) (same ▸ hi)⟩

end LinePackings.Certificates
