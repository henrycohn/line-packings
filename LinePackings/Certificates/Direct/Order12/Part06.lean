module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 12288 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch96 : Batch bank 12 tab12 :=
  ⟨96, 0x0, 0x0, by decide +kernel⟩

def batch97 : Batch bank 12 tab12 :=
  ⟨97, 0x0, 0x0, by decide +kernel⟩

def batch98 : Batch bank 12 tab12 :=
  ⟨98, 0x80000000000000000000000000000, 0x85dcaa49a800, by decide +kernel⟩

def batch99 : Batch bank 12 tab12 :=
  ⟨99, 0x0, 0x0, by decide +kernel⟩

def batch100 : Batch bank 12 tab12 :=
  ⟨100, 0x0, 0x0, by decide +kernel⟩

def batch101 : Batch bank 12 tab12 :=
  ⟨101, 0x0, 0x0, by decide +kernel⟩

def batch102 : Batch bank 12 tab12 :=
  ⟨102, 0x4000000000000000000000000000, 0x75d349416d00, by decide +kernel⟩

def batch103 : Batch bank 12 tab12 :=
  ⟨103, 0x80, 0x8cd34b298f00, by decide +kernel⟩

def batch104 : Batch bank 12 tab12 :=
  ⟨104, 0x80000000000000000000, 0x1f13d6d34b14407, by decide +kernel⟩

def batch105 : Batch bank 12 tab12 :=
  ⟨105, 0x4001100000000000000000, 0x14941d749dab03000009c5f7ab1490000017aa1b28394601, by decide +kernel⟩

def batch106 : Batch bank 12 tab12 :=
  ⟨106, 0x0, 0x0, by decide +kernel⟩

def batch107 : Batch bank 12 tab12 :=
  ⟨107, 0x20000000000000000000000000000, 0x6d2ce8490600, by decide +kernel⟩

def batch108 : Batch bank 12 tab12 :=
  ⟨108, 0x4000880000000000000000000, 0x849a9ab8d70000000849a9ab8d700000154b65075ceb01, by decide +kernel⟩

def batch109 : Batch bank 12 tab12 :=
  ⟨109, 0x0, 0x0, by decide +kernel⟩

def batch110 : Batch bank 12 tab12 :=
  ⟨110, 0x0, 0x0, by decide +kernel⟩

def batch111 : Batch bank 12 tab12 :=
  ⟨111, 0x100000000200000000000000000000, 0xbd55283986000000084915bb8cc00, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
