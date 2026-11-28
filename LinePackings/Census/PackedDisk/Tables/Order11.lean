module

public import LinePackings.Census.PackedDisk.TableBounds
public import LinePackings.Census.PackedDisk.Tables.Order11.Part00
public import LinePackings.Census.PackedDisk.Tables.Order11.Part01
public import LinePackings.Census.PackedDisk.Tables.Order11.Part02
public import LinePackings.Census.PackedDisk.Tables.Order11.Part03
public import LinePackings.Census.PackedDisk.Tables.Order11.Part04
public import LinePackings.Census.PackedDisk.Tables.Order11.Part05
public import LinePackings.Census.PackedDisk.Tables.Order11.Part06
public import LinePackings.Census.PackedDisk.Tables.Order11.Part07
public import LinePackings.Census.PackedDisk.Tables.Order11.Part08
public import LinePackings.Census.PackedDisk.Tables.Order11.Part09
public import LinePackings.Census.PackedDisk.Tables.Order11.Part10
public import LinePackings.Census.PackedDisk.Tables.Order11.Part11
public import LinePackings.Census.PackedDisk.Tables.Order11.Part12

/-! # The signed contact maps for 11 lines

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk

/-- The 37289 maps in source order, in blocks of 256. -/
def tab11 : List Nat := [
  tab11Block0, tab11Block1, tab11Block2, tab11Block3, tab11Block4, tab11Block5,
  tab11Block6, tab11Block7, tab11Block8, tab11Block9, tab11Block10, tab11Block11,
  tab11Block12, tab11Block13, tab11Block14, tab11Block15, tab11Block16, tab11Block17,
  tab11Block18, tab11Block19, tab11Block20, tab11Block21, tab11Block22, tab11Block23,
  tab11Block24, tab11Block25, tab11Block26, tab11Block27, tab11Block28, tab11Block29,
  tab11Block30, tab11Block31, tab11Block32, tab11Block33, tab11Block34, tab11Block35,
  tab11Block36, tab11Block37, tab11Block38, tab11Block39, tab11Block40, tab11Block41,
  tab11Block42, tab11Block43, tab11Block44, tab11Block45, tab11Block46, tab11Block47,
  tab11Block48, tab11Block49, tab11Block50, tab11Block51, tab11Block52, tab11Block53,
  tab11Block54, tab11Block55, tab11Block56, tab11Block57, tab11Block58, tab11Block59,
  tab11Block60, tab11Block61, tab11Block62, tab11Block63, tab11Block64, tab11Block65,
  tab11Block66, tab11Block67, tab11Block68, tab11Block69, tab11Block70, tab11Block71,
  tab11Block72, tab11Block73, tab11Block74, tab11Block75, tab11Block76, tab11Block77,
  tab11Block78, tab11Block79, tab11Block80, tab11Block81, tab11Block82, tab11Block83,
  tab11Block84, tab11Block85, tab11Block86, tab11Block87, tab11Block88, tab11Block89,
  tab11Block90, tab11Block91, tab11Block92, tab11Block93, tab11Block94, tab11Block95,
  tab11Block96, tab11Block97, tab11Block98, tab11Block99, tab11Block100, tab11Block101,
  tab11Block102, tab11Block103, tab11Block104, tab11Block105, tab11Block106, tab11Block107,
  tab11Block108, tab11Block109, tab11Block110, tab11Block111, tab11Block112, tab11Block113,
  tab11Block114, tab11Block115, tab11Block116, tab11Block117, tab11Block118, tab11Block119,
  tab11Block120, tab11Block121, tab11Block122, tab11Block123, tab11Block124, tab11Block125,
  tab11Block126, tab11Block127, tab11Block128, tab11Block129, tab11Block130, tab11Block131,
  tab11Block132, tab11Block133, tab11Block134, tab11Block135, tab11Block136, tab11Block137,
  tab11Block138, tab11Block139, tab11Block140, tab11Block141, tab11Block142, tab11Block143,
  tab11Block144, tab11Block145]

def ntab11 : Nat := 37289

theorem tab11_ends : TableEnds tab11 ntab11 :=
  ⟨by decide +kernel, by decide +kernel⟩

end LinePackings.Census.PackedDisk
