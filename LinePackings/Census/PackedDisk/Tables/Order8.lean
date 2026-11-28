module

public import LinePackings.Census.PackedDisk.TableBounds
public import LinePackings.Census.PackedDisk.Tables.Order8.Part00

/-! # The signed contact maps for 8 lines

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- The 86 maps in source order, in blocks of 256. -/
def tab8 : List Nat := [
  tab8Block0]

def ntab8 : Nat := 86

theorem tab8_ends : TableEnds tab8 ntab8 :=
  ⟨by decide +kernel, by decide +kernel⟩

end LinePackings.Census.PackedDisk
