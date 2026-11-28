module

public import LinePackings.Certificates.Geometry.SphericalStressMinorMatching
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Certificates.Geometry.StressBranchCheck

/-!
# The trivalent Petersen support at ten lines

The rows shared by the seven-by-seven minor are 1, 2, 3 and 4. Its remaining
rows are 0, 6, 7 and its remaining columns 5, 8, 9. Both triples have the
same orientation and the mixed determinant is negative. The diagonal slacks
at the ends of edge 1–4 make the sign visible coefficient by coefficient.
The positive six-vertex block consists of the three edges 0–3, 4–7 and 5–6.
-/

@[expose] public section
namespace LinePackings.Certificates.StressMinor.Petersen
open Census Census.PackedDisk Schur LinePackings.Certificates.Map

noncomputable def row := entry tab10 12213

def mask : ℕ := 0x2140004840010210080410021004048004050001005001000501000054

def minor : Plan := ⟨0x9857604321,0xfffff1ff4f,false,false⟩

def positiveRows : ℕ := 0x765430

def orientation : Orientations := ⟨1,0x58379c3690cb5,2,0x92303b020000000000c400cac1⟩

private instance : NeZero (supportLabels 10 mask).length := ⟨by decide +kernel⟩

private theorem mask_eq : dmask row = mask := by decide +kernel

private theorem signs_valid : orientation.check row = true := by decide +kernel

private theorem valid : minor.matchingCheck positiveRows (supportLabel 10 mask)
    (fun i j => maskPattern mask (supportLabel 10 mask i) (supportLabel 10 mask j))
    (Orientations.marks (signBits orientation.entries orientation.length)) = true := by
  decide +kernel

theorem branch : StressBranchCheck.check row (dmask row) = true := by decide +kernel

/-- Every equilibrium strictly supported on the Petersen mask has a positive
semidefinite stress matrix whose kernel consists of its three position columns. -/
theorem form (P : LinePacking 3 10) (hc : 1/2 < coherence P.val) (stars : StrictContactStars P.val)
    (w : (contactsAt P.val (coherence P.val)) → ℝ) (hw : ∀ p, 0 ≤ w p)
    (eqm : ∀ i, ∑ a, w a • contactPairGradient P.val a.val i = 0)
    (bits : ∀ d, stressDarts P.val w d ↔ (dmask row).testBit d = true) {rev : Bool}
    (orient : Realizes true row (mapCoordinates (fun i => signValue rev • P.val i))) :
    let f := supportLabel 10 (dmask row)
    let M := (contactStressMatrix P.val w).submatrix f f
    M.PosSemidef ∧ LinearMap.ker M.mulVecLin = LinearMap.range (positionColumnMap (P.val ∘ f)) := by
  rw [mask_eq] at bits ⊢
  exact minor.matching_form (by decide) positiveRows orientation signs_valid valid P hc stars
    w hw eqm bits orient

end LinePackings.Certificates.StressMinor.Petersen
