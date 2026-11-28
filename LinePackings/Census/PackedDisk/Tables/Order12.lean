module

public import LinePackings.Census.PackedDisk.TableBounds
public import LinePackings.Census.PackedDisk.Tables.Order12.Part00
public import LinePackings.Census.PackedDisk.Tables.Order12.Part01
public import LinePackings.Census.PackedDisk.Tables.Order12.Part02
public import LinePackings.Census.PackedDisk.Tables.Order12.Part03
public import LinePackings.Census.PackedDisk.Tables.Order12.Part04
public import LinePackings.Census.PackedDisk.Tables.Order12.Part05
public import LinePackings.Census.PackedDisk.Tables.Order12.Part06
public import LinePackings.Census.PackedDisk.Tables.Order12.Part07
public import LinePackings.Census.PackedDisk.Tables.Order12.Part08
public import LinePackings.Census.PackedDisk.Tables.Order12.Part09
public import LinePackings.Census.PackedDisk.Tables.Order12.Part10

/-! # The signed contact maps for 12 lines

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- The 30861 maps in source order, in blocks of 256. -/
def tab12 : List Nat := [
  tab12Block0, tab12Block1, tab12Block2, tab12Block3, tab12Block4, tab12Block5,
  tab12Block6, tab12Block7, tab12Block8, tab12Block9, tab12Block10, tab12Block11,
  tab12Block12, tab12Block13, tab12Block14, tab12Block15, tab12Block16, tab12Block17,
  tab12Block18, tab12Block19, tab12Block20, tab12Block21, tab12Block22, tab12Block23,
  tab12Block24, tab12Block25, tab12Block26, tab12Block27, tab12Block28, tab12Block29,
  tab12Block30, tab12Block31, tab12Block32, tab12Block33, tab12Block34, tab12Block35,
  tab12Block36, tab12Block37, tab12Block38, tab12Block39, tab12Block40, tab12Block41,
  tab12Block42, tab12Block43, tab12Block44, tab12Block45, tab12Block46, tab12Block47,
  tab12Block48, tab12Block49, tab12Block50, tab12Block51, tab12Block52, tab12Block53,
  tab12Block54, tab12Block55, tab12Block56, tab12Block57, tab12Block58, tab12Block59,
  tab12Block60, tab12Block61, tab12Block62, tab12Block63, tab12Block64, tab12Block65,
  tab12Block66, tab12Block67, tab12Block68, tab12Block69, tab12Block70, tab12Block71,
  tab12Block72, tab12Block73, tab12Block74, tab12Block75, tab12Block76, tab12Block77,
  tab12Block78, tab12Block79, tab12Block80, tab12Block81, tab12Block82, tab12Block83,
  tab12Block84, tab12Block85, tab12Block86, tab12Block87, tab12Block88, tab12Block89,
  tab12Block90, tab12Block91, tab12Block92, tab12Block93, tab12Block94, tab12Block95,
  tab12Block96, tab12Block97, tab12Block98, tab12Block99, tab12Block100, tab12Block101,
  tab12Block102, tab12Block103, tab12Block104, tab12Block105, tab12Block106, tab12Block107,
  tab12Block108, tab12Block109, tab12Block110, tab12Block111, tab12Block112, tab12Block113,
  tab12Block114, tab12Block115, tab12Block116, tab12Block117, tab12Block118, tab12Block119,
  tab12Block120]

def ntab12 : Nat := 30861

theorem tab12_ends : TableEnds tab12 ntab12 :=
  ⟨by decide +kernel, by decide +kernel⟩

end LinePackings.Census.PackedDisk
