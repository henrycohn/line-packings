module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 10240 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch80 : Batch bank 12 tab12 :=
  ⟨80, 0x0, 0x0, by decide +kernel⟩

def batch81 : Batch bank 12 tab12 :=
  ⟨81, 0x2000000000000000000000, 0x7d9909514800, by decide +kernel⟩

def batch82 : Batch bank 12 tab12 :=
  ⟨82, 0x0, 0x0, by decide +kernel⟩

def batch83 : Batch bank 12 tab12 :=
  ⟨83, 0x0, 0x0, by decide +kernel⟩

def batch84 : Batch bank 12 tab12 :=
  ⟨84, 0x0, 0x0, by decide +kernel⟩

def batch85 : Batch bank 12 tab12 :=
  ⟨85, 0x0, 0x0, by decide +kernel⟩

def batch86 : Batch bank 12 tab12 :=
  ⟨86, 0x0, 0x0, by decide +kernel⟩

def batch87 : Batch bank 12 tab12 :=
  ⟨87, 0x1010000000000000000000, 0x85dd46c96800000006d1f78490b00, by decide +kernel⟩

def batch88 : Batch bank 12 tab12 :=
  ⟨88, 0x0, 0x0, by decide +kernel⟩

def batch89 : Batch bank 12 tab12 :=
  ⟨89, 0x0, 0x0, by decide +kernel⟩

def batch90 : Batch bank 12 tab12 :=
  ⟨90, 0x0, 0x0, by decide +kernel⟩

def batch91 : Batch bank 12 tab12 :=
  ⟨91, 0x0, 0x0, by decide +kernel⟩

def batch92 : Batch bank 12 tab12 :=
  ⟨92, 0x0, 0x0, by decide +kernel⟩

def batch93 : Batch bank 12 tab12 :=
  ⟨93, 0x0, 0x0, by decide +kernel⟩

def batch94 : Batch bank 12 tab12 :=
  ⟨94, 0x0, 0x0, by decide +kernel⟩

def batch95 : Batch bank 12 tab12 :=
  ⟨95, 0x0, 0x0, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
