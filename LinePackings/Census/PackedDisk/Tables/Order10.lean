module

public import LinePackings.Census.PackedDisk.TableBounds
public import LinePackings.Census.PackedDisk.Tables.Order10.Part00
public import LinePackings.Census.PackedDisk.Tables.Order10.Part01
public import LinePackings.Census.PackedDisk.Tables.Order10.Part02
public import LinePackings.Census.PackedDisk.Tables.Order10.Part03
public import LinePackings.Census.PackedDisk.Tables.Order10.Part04

/-! # The signed contact maps for 10 lines

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- The 13473 maps in source order, in blocks of 256. -/
def tab10 : List Nat := [
  tab10Block0, tab10Block1, tab10Block2, tab10Block3, tab10Block4, tab10Block5,
  tab10Block6, tab10Block7, tab10Block8, tab10Block9, tab10Block10, tab10Block11,
  tab10Block12, tab10Block13, tab10Block14, tab10Block15, tab10Block16, tab10Block17,
  tab10Block18, tab10Block19, tab10Block20, tab10Block21, tab10Block22, tab10Block23,
  tab10Block24, tab10Block25, tab10Block26, tab10Block27, tab10Block28, tab10Block29,
  tab10Block30, tab10Block31, tab10Block32, tab10Block33, tab10Block34, tab10Block35,
  tab10Block36, tab10Block37, tab10Block38, tab10Block39, tab10Block40, tab10Block41,
  tab10Block42, tab10Block43, tab10Block44, tab10Block45, tab10Block46, tab10Block47,
  tab10Block48, tab10Block49, tab10Block50, tab10Block51, tab10Block52]

def ntab10 : Nat := 13473

theorem tab10_ends : TableEnds tab10 ntab10 :=
  ⟨by decide +kernel, by decide +kernel⟩

end LinePackings.Census.PackedDisk
