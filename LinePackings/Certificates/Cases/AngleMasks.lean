module

public import LinePackings.Certificates.Angles.RowFilter

/-! # Masked rows of a numerical angle certificate -/

@[expose] public section
namespace LinePackings.Certificates.Map

/-- Read the indices flagged by the low bit first. -/
def selectedRows : List Nat → Nat → List Nat
  | [], _ => []
  | i :: is, mask =>
    let rest := selectedRows is (mask >>> 1)
    if mask.testBit 0 then i :: rest else rest

/-- Check which of the hints from the full angle proof use only local rows. -/
noncomputable def localRowsB : List Nat → Nat → Bool
  | [], mask => mask == 0
  | h :: hs, mask =>
    (!mask.testBit 0 || usesOnlyRows localAngleRows h) && localRowsB hs (mask >>> 1)

end LinePackings.Certificates.Map
