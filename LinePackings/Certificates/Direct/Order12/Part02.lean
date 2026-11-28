module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 4096 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch32 : Batch bank 12 tab12 :=
  ⟨32, 0x40000000000000000000000, 0x532379209400, by decide +kernel⟩

def batch33 : Batch bank 12 tab12 :=
  ⟨33, 0x0, 0x0, by decide +kernel⟩

def batch34 : Batch bank 12 tab12 :=
  ⟨34, 0x0, 0x0, by decide +kernel⟩

def batch35 : Batch bank 12 tab12 :=
  ⟨35, 0x0, 0x0, by decide +kernel⟩

def batch36 : Batch bank 12 tab12 :=
  ⟨36, 0x0, 0x0, by decide +kernel⟩

def batch37 : Batch bank 12 tab12 :=
  ⟨37, 0x0, 0x0, by decide +kernel⟩

def batch38 : Batch bank 12 tab12 :=
  ⟨38, 0x0, 0x0, by decide +kernel⟩

def batch39 : Batch bank 12 tab12 :=
  ⟨39, 0x0, 0x0, by decide +kernel⟩

def batch40 : Batch bank 12 tab12 :=
  ⟨40, 0x0, 0x0, by decide +kernel⟩

def batch41 : Batch bank 12 tab12 :=
  ⟨41, 0x0, 0x0, by decide +kernel⟩

def batch42 : Batch bank 12 tab12 :=
  ⟨42, 0x0, 0x0, by decide +kernel⟩

def batch43 : Batch bank 12 tab12 :=
  ⟨43, 0x0, 0x0, by decide +kernel⟩

def batch44 : Batch bank 12 tab12 :=
  ⟨44, 0x0, 0x0, by decide +kernel⟩

def batch45 : Batch bank 12 tab12 :=
  ⟨45, 0x0, 0x0, by decide +kernel⟩

def batch46 : Batch bank 12 tab12 :=
  ⟨46, 0x0, 0x0, by decide +kernel⟩

def batch47 : Batch bank 12 tab12 :=
  ⟨47, 0x0, 0x0, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
