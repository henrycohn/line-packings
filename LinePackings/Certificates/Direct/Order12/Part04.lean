module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 8192 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch64 : Batch bank 12 tab12 :=
  ⟨64, 0x1000000000000000000000, 0x6c9f5bc10b00, by decide +kernel⟩

def batch65 : Batch bank 12 tab12 :=
  ⟨65, 0x0, 0x0, by decide +kernel⟩

def batch66 : Batch bank 12 tab12 :=
  ⟨66, 0x0, 0x0, by decide +kernel⟩

def batch67 : Batch bank 12 tab12 :=
  ⟨67, 0x0, 0x0, by decide +kernel⟩

def batch68 : Batch bank 12 tab12 :=
  ⟨68, 0x0, 0x0, by decide +kernel⟩

def batch69 : Batch bank 12 tab12 :=
  ⟨69, 0x0, 0x0, by decide +kernel⟩

def batch70 : Batch bank 12 tab12 :=
  ⟨70, 0x0, 0x0, by decide +kernel⟩

def batch71 : Batch bank 12 tab12 :=
  ⟨71, 0x0, 0x0, by decide +kernel⟩

def batch72 : Batch bank 12 tab12 :=
  ⟨72, 0x400000000, 0x8d9f59b14900, by decide +kernel⟩

def batch73 : Batch bank 12 tab12 :=
  ⟨73, 0x0, 0x0, by decide +kernel⟩

def batch74 : Batch bank 12 tab12 :=
  ⟨74, 0x0, 0x0, by decide +kernel⟩

def batch75 : Batch bank 12 tab12 :=
  ⟨75, 0x0, 0x0, by decide +kernel⟩

def batch76 : Batch bank 12 tab12 :=
  ⟨76, 0x0, 0x0, by decide +kernel⟩

def batch77 : Batch bank 12 tab12 :=
  ⟨77, 0x0, 0x0, by decide +kernel⟩

def batch78 : Batch bank 12 tab12 :=
  ⟨78, 0x0, 0x0, by decide +kernel⟩

def batch79 : Batch bank 12 tab12 :=
  ⟨79, 0x0, 0x0, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
