module

public import LinePackings.Certificates.Geometry.RotationDecode
public import LinePackings.Certificates.Geometry.RotationRelabel
public import LinePackings.Certificates.Terminal.ElevenData
public import LinePackings.Certificates.Terminal.TwelveData

/-! # Identifying both terminal rows with the geometric terminal rotations

The eleven-line data use the packed row labels. The twelve-line rotation
uses the vertex numbers of the construction and signed representatives. Both
comparisons check the signed contact matrix and every face on both sheets.
-/

@[expose] public section
namespace LinePackings.Certificates.Terminal
open Census Census.PackedDisk

namespace Eleven

theorem decode_isSome : (decodeRotation? 11 row).isSome = true := by decide +kernel

noncomputable def rowRotation : CatalogueRotation 11 := (decodeRotation? 11 row).get decode_isSome

theorem decode_row : decodeRotation? 11 row = some rowRotation := (Option.some_get _).symm

theorem check_rowRotation : checkRotation 11 row rowRotation = true := by decide +kernel

def rowRelabelling : RotationWitness 11 := ⟨index, Equiv.refl _, fun _ => false, false⟩

theorem row_relabels : rowRelabelling.Relabels rowRotation rotation := by decide +kernel

/-- A match to the packed entry realizes the labelled rotation used by the
five-rhombus argument, on the same disk and starting cycle. -/
theorem matches_rotation_of_decode {k : ℕ} {s : RawState} {e : CatalogueRotation 11}
    {w : RotationWitness 11} (hd : decodeRotation? 11 row = some e) (hm : w.Matches e k s) :
    (w.after rowRelabelling).Matches rotation k s := by
  have he : e = rowRotation := Option.some.inj (hd.symm.trans decode_row)
  exact RotationWitness.Matches.relabel (source := rowRotation) (target := rotation)
    (Eq.mp (congrArg (fun q => w.Matches q k s) he) hm) row_relabels

end Eleven
namespace Twelve

theorem decode_isSome : (decodeRotation? 12 row).isSome = true := by decide +kernel

noncomputable def rowRotation : CatalogueRotation 12 := (decodeRotation? 12 row).get decode_isSome

theorem decode_row : decodeRotation? 12 row = some rowRotation := (Option.some_get _).symm

theorem check_rowRotation : checkRotation 12 row rowRotation = true := by decide +kernel

/-- The construction-to-row signed permutation recorded by the terminal
incidence certificate. The orientation of the lifted cycles is preserved. -/
def rowRelabelling : RotationWitness 12 := ⟨index, vertex, flip, false⟩

theorem row_relabels : rowRelabelling.Relabels rowRotation rotation := by decide +kernel

/-- A match to the packed entry realizes the particular
rotation used by the rhombicuboctahedral Gram and square proofs. -/
theorem matches_rotation_of_decode {k : ℕ} {s : RawState} {e : CatalogueRotation 12}
    {w : RotationWitness 12} (hd : decodeRotation? 12 row = some e) (hm : w.Matches e k s) :
    (w.after rowRelabelling).Matches rotation k s := by
  have he : e = rowRotation := Option.some.inj (hd.symm.trans decode_row)
  exact RotationWitness.Matches.relabel (source := rowRotation) (target := rotation)
    (Eq.mp (congrArg (fun q => w.Matches q k s) he) hm) row_relabels

end Twelve
end LinePackings.Certificates.Terminal
