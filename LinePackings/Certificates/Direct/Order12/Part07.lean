module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 14336 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch112 : Batch bank 12 tab12 :=
  ⟨112, 0x802004000000000200000000, 0xa594e849060000000a594e84906000000075d349416d000000084915bb8cc00, by decide +kernel⟩

def batch113 : Batch bank 12 tab12 :=
  ⟨113, 0x10000000001180000000000000000000, 0x16a4a0e62906030000084a89bb8cb000000084a89bb8cb000001281df64357401, by decide +kernel⟩

def batch114 : Batch bank 12 tab12 :=
  ⟨114, 0x800000000000a0, 0xe81e7565d6901000009510cbc16e0000017622928394601, by decide +kernel⟩

def batch115 : Batch bank 12 tab12 :=
  ⟨115, 0x4000000000000000000000000, 0xbd5528398600, by decide +kernel⟩

def batch116 : Batch bank 12 tab12 :=
  ⟨116, 0x20000000000000000000, 0x17ab650724eb01, by decide +kernel⟩

def batch117 : Batch bank 12 tab12 :=
  ⟨117, 0x28000, 0x951175c1ae00000119b69651d2f01, by decide +kernel⟩

def batch118 : Batch bank 12 tab12 :=
  ⟨118, 0x0, 0x0, by decide +kernel⟩

def batch119 : Batch bank 12 tab12 :=
  ⟨119, 0x0, 0x0, by decide +kernel⟩

def batch120 : Batch bank 12 tab12 :=
  ⟨120, 0x0, 0x0, by decide +kernel⟩

def batch121 : Batch bank 12 tab12 :=
  ⟨121, 0x0, 0x0, by decide +kernel⟩

def batch122 : Batch bank 12 tab12 :=
  ⟨122, 0x0, 0x0, by decide +kernel⟩

def batch123 : Batch bank 12 tab12 :=
  ⟨123, 0x0, 0x0, by decide +kernel⟩

def batch124 : Batch bank 12 tab12 :=
  ⟨124, 0x50000020000000000000000000000, 0xb524e62a240000015bc54c724b30100013aa2ca63a0401, by decide +kernel⟩

def batch125 : Batch bank 12 tab12 :=
  ⟨125, 0x0, 0x0, by decide +kernel⟩

def batch126 : Batch bank 12 tab12 :=
  ⟨126, 0x0, 0x0, by decide +kernel⟩

def batch127 : Batch bank 12 tab12 :=
  ⟨127, 0x0, 0x0, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
