module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 0 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch0 : Batch bank 12 tab12 :=
  ⟨0, 0x0, 0x0, by decide +kernel⟩

def batch1 : Batch bank 12 tab12 :=
  ⟨1, 0x0, 0x0, by decide +kernel⟩

def batch2 : Batch bank 12 tab12 :=
  ⟨2, 0x0, 0x0, by decide +kernel⟩

def batch3 : Batch bank 12 tab12 :=
  ⟨3, 0x0, 0x0, by decide +kernel⟩

def batch4 : Batch bank 12 tab12 :=
  ⟨4, 0x0, 0x0, by decide +kernel⟩

def batch5 : Batch bank 12 tab12 :=
  ⟨5, 0x0, 0x0, by decide +kernel⟩

def batch6 : Batch bank 12 tab12 :=
  ⟨6, 0x0, 0x0, by decide +kernel⟩

def batch7 : Batch bank 12 tab12 :=
  ⟨7, 0x0, 0x0, by decide +kernel⟩

def batch8 : Batch bank 12 tab12 :=
  ⟨8, 0x0, 0x0, by decide +kernel⟩

def batch9 : Batch bank 12 tab12 :=
  ⟨9, 0x2000, 0x525073148310400b, by decide +kernel⟩

def batch10 : Batch bank 12 tab12 :=
  ⟨10, 0xd800000000200002040000002000000, 0x84a8a63924000001599a0e6290401000008564a639240001a7179680521a20c000147314831040020000d7920642a62010001075142311200100000429f58185200, by decide +kernel⟩

def batch11 : Batch bank 12 tab12 :=
  ⟨11, 0x2, 0xacd107314400, by decide +kernel⟩

def batch12 : Batch bank 12 tab12 :=
  ⟨12, 0x0, 0x0, by decide +kernel⟩

def batch13 : Batch bank 12 tab12 :=
  ⟨13, 0x0, 0x0, by decide +kernel⟩

def batch14 : Batch bank 12 tab12 :=
  ⟨14, 0x0, 0x0, by decide +kernel⟩

def batch15 : Batch bank 12 tab12 :=
  ⟨15, 0x0, 0x0, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
