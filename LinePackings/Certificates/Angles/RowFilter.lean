module

public import LinePackings.Certificates.Map.AngleKernel

/-! # The row kinds used by a packed angle certificate -/

@[expose] public section
namespace LinePackings.Certificates.Map

/-- The face index in a row counts a single face except in the global cap
row (15), which concerns the collection as a whole. -/
def rowAllowed (allows : Nat → Nat → Bool) (kind k : Nat) : Bool :=
  allows kind (if kind = 15 then 0 else k)

noncomputable def usesOnlyRows (allows : Nat → Nat → Bool) (h : Nat) : Bool :=
  let fs := facesOf8 (fld h 0 6) (Nat.shiftRight h 16)
  let entries := Nat.shiftRight h (16 + 84 * fld h 0 6)
  (List.range (fld h 6 10)).all fun i =>
    let E := fld entries (112*i) 112
    rowAllowed allows (fld E 0 4) (nthL fs (fld E 68 6)).length

def localAngleRows (kind sides : Nat) : Bool :=
  if kind = 8 ∨ kind = 13 then decide (sides ≤ 4)
  else decide (kind ≠ 14 ∧ kind ≠ 15)

end LinePackings.Certificates.Map
