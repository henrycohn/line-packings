module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 16384 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch128 : Batch bank 12 tab12 :=
  ⟨128, 0x20000000000000000000, 0x5aac719119904a0c, by decide +kernel⟩

def batch129 : Batch bank 12 tab12 :=
  ⟨129, 0x4000000000000000000800000000000, 0x84a8a638c40000017622928394601, by decide +kernel⟩

def batch130 : Batch bank 12 tab12 :=
  ⟨130, 0x80000000000000000000000000000000, 0x4a36510cd7a0140c, by decide +kernel⟩

def batch131 : Batch bank 12 tab12 :=
  ⟨131, 0x24000000000000000, 0x16ac54c74ca9010000063a77a289100, by decide +kernel⟩

def batch132 : Batch bank 12 tab12 :=
  ⟨132, 0x8000004000000000000000000000, 0x63ab1b28930000013b42ae6290401, by decide +kernel⟩

def batch133 : Batch bank 12 tab12 :=
  ⟨133, 0x1001, 0x1ed2d50bbc24607000009da357314900, by decide +kernel⟩

def batch134 : Batch bank 12 tab12 :=
  ⟨134, 0x900000000000000004024005000000, 0x63934b2891000000063934b28910000016a25cc544b3010000063934b2891000000063934b2891000000063934b2891000000063934b289100, by decide +kernel⟩

def batch135 : Batch bank 12 tab12 :=
  ⟨135, 0x108000000000000010000000, 0x63a7442896000000063a7442896000000a615f44467601, by decide +kernel⟩

def batch136 : Batch bank 12 tab12 :=
  ⟨136, 0x0, 0x0, by decide +kernel⟩

def batch137 : Batch bank 12 tab12 :=
  ⟨137, 0x84040000000000000080408000000000, 0x17721b49414601000166d250729060300217acd06731440a00000b524e629040000000b524e629040000000b524e6290400, by decide +kernel⟩

def batch138 : Batch bank 12 tab12 :=
  ⟨138, 0x1, 0xace377314900, by decide +kernel⟩

def batch139 : Batch bank 12 tab12 :=
  ⟨139, 0x0, 0x0, by decide +kernel⟩

def batch140 : Batch bank 12 tab12 :=
  ⟨140, 0x0, 0x0, by decide +kernel⟩

def batch141 : Batch bank 12 tab12 :=
  ⟨141, 0x0, 0x0, by decide +kernel⟩

def batch142 : Batch bank 12 tab12 :=
  ⟨142, 0x0, 0x0, by decide +kernel⟩

def batch143 : Batch bank 12 tab12 :=
  ⟨143, 0x0, 0x0, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
