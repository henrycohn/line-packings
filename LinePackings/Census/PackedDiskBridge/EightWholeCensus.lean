module

public import LinePackings.Census.PackedDiskBridge.WholeFaces
public import LinePackings.Census.PackedDisk.Order8
public import LinePackings.Certificates.Geometry.RotationEightMatch
import LinePackings.Geometry.Contact.ContactGirth

/-! # The selected eight-line disk matches one of the 86 packed rotations -/

public section
namespace LinePackings.Census.PackedDiskBridge
open PackedDisk (tab8 ntab8)

theorem eight_census_match {cap : ℕ} {r : ℝ} {candidates : Set (Configuration 3 8)}
    (s : SelectedPeeling 8 cap r candidates) (hcap : cap ≤ 8 := by decide) :
    Matched tab8 ntab8 s.walk.length s.leaf.state :=
  bounded_leaf_matched_by_census s.leaf (by decide) (by decide)
    (Nat.le_trans (by decide : 3 ≤ 4) s.length_ge_four) hcap s.stars s.length_ge_four
    PackedDisk.census8 PackedDisk.tab8_ends

/-- The concrete signed relabelling and face orientation used by the
eight-line geometric case proofs, obtained from the single packed census. -/
theorem eight_catalogue_witness {cap : ℕ} {r : ℝ} {candidates : Set (Configuration 3 8)}
    (s : SelectedPeeling 8 cap r candidates) (hcap : cap ≤ 8 := by decide) :
    ∃ w : EightCatalogueWitness, ∃ e : EightCatalogueCase,
      eightCatalogue[w.which]? = some e ∧ w.Matches e s.walk.length s.leaf.state :=
  EightPackedRows.match_of_packed s ((half_pos zero_lt_one).trans
    (half_lt_coherence_of_seven_le (by decide) s.packing.val s.packing.property.1))
    (eight_census_match s hcap)

end LinePackings.Census.PackedDiskBridge
