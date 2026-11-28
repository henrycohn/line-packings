module

public import LinePackings.Certificates.Map.GramVecStatement
public import LinePackings.Certificates.Geometry.GramSectors
import LinePackings.Certificates.Geometry.GramQuadrilaterals
import LinePackings.Certificates.Geometry.GramFanRule

/-! # The Gram system of the selected geometric packing -/

public section
namespace LinePackings.Certificates
open LinePackings.Certificates.Map Census

/-- The actual representatives in the catalogue labels satisfy the entire
Gram system. The finite row check compares each cyclic star with the ordered
faces of the matched packing. -/
theorem gramSat_of_match {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    {hN : 0 < N} (rows : packedSectorsCheck hN t e = true)
    {P : GPar} (hc : 0 < coherence (s.inRotation w))
    (lo : (P.loN : ℝ) ≤ P.loD * coherence (s.inRotation w))
    (hi : (P.hiD : ℝ) * coherence (s.inRotation w) ≤ P.hiN) :
    GramSat P t (coherence (s.inRotation w)) (mapGram (s.inRotation w)) := by
  have H := packedContacts_of_match s hm ht hc
  exact {
    lo := lo
    hi := hi
    abs := fun _ _ => H.abs_bound
    edge := fun _ => H.edge_gg
    fan := fun _ _ => H.fan
    sec := fun _ _ _ => packed_sector_bounds s hm ht hc rows
    quad := fun _ _ _ _ h => (H.positive_quadrilateral h).1
    refl := fun _ _ _ _ k h => (H.positive_quadrilateral h).2 k
    minor := fun _ _ _ => H.minor }

/-- An infeasible scalar or vector system rules out the geometric match. -/
theorem not_gramVecInfeasible_of_match {N cap t : ℕ} {r : ℝ} {K : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r K) {w : RotationWitness N} {e : CatalogueRotation N}
    (hm : w.Matches e s.walk.length s.leaf.state) (ht : PackedDartsAgree N t e)
    {hN : 0 < N} (rows : packedSectorsCheck hN t e = true)
    {P : GPar} (hc : 0 < coherence (s.inRotation w))
    (lo : (P.loN : ℝ) ≤ P.loD * coherence (s.inRotation w))
    (hi : (P.hiD : ℝ) * coherence (s.inRotation w) ≤ P.hiN) :
    ¬ GramVecInfeasible P t := by
  intro impossible
  apply impossible
  exact ⟨_, mapCoordinates (s.inRotation w), fun i h =>
    mapCoordinates_unit (s.rotation_facts hm).1.1 i (h.trans_le (ht.order ▸ ht.fits)),
    gramSat_of_match s hm ht rows hc lo hi⟩

end LinePackings.Certificates
