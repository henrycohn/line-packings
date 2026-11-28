module

public import LinePackings.Certificates.Geometry.IsolatedFacePacked
public import LinePackings.Census.PackedDisk.SortedRows
import LinePackings.Certificates.CatalogueAudit.CanonSound

/-! # Small rotation checks on the rows used by the isolated-face rule

Only genuine darts need a predecessor. The kernel verifies that the
decoded bits exhaust the mask and checks both inverse identities.
-/

@[expose] public section
namespace LinePackings.Certificates.Map
open LinePackings.Certificates.CatalogueAudit

/-- Decode the occupied positions in a dart mask from highest to lowest bit. -/
def readMaskBits : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, mask => if mask = 0 then [] else
    let i := mask.log2
    i :: readMaskBits k (mask ^^^ (1 <<< i))

/-- Recover the inverse from the successor fields of this single packed map. -/
noncomputable def rotationValid (t : Nat) : Bool :=
  let ds := readMaskBits 288 (dmask t)
  rotB t (mirL t ds) ds

theorem exists_rotation_of_valid {t : Nat} (h : rotationValid t = true) : ∃ inv, Rot t inv :=
  ⟨_,(rotB_sound h).1⟩

end LinePackings.Certificates.Map

namespace LinePackings.SelectedPeeling
open Census.PackedDisk Census.PackedDiskBridge LinePackings.Certificates.Map

/-- Membership in a certified list of small-face rows contradicts a match
of the selected packing to that row. -/
theorem not_mem_isolated_rows {N cap : ℕ} {r : ℝ} {S : Set (Configuration 3 N)}
    (s : SelectedPeeling N cap r S) (hlo : 7 ≤ N) (hhi : N ≤ 12)
    {l : PS} {tab : List ℕ} {i : ℕ}
    (he : SameLeaf s.leaf.state l) (hm : LeafIsoAt tab s.walk.length l i)
    {indices : List ℕ} (hiso : ∀ j ∈ indices, IsoFace N (entry tab j))
    (hrot : checkSortedRows rotationValid indices tab 0 = true) : i ∉ indices := by
  intro hi
  obtain ⟨inv,hvalid⟩ := exists_rotation_of_valid (checkSortedRows_sound rotationValid tab indices 0 hrot i hi)
  exact s.not_isoFace_of_packedLeaf hlo hhi he hm hvalid (hiso i hi)

end LinePackings.SelectedPeeling
