module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 6144 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch48 : Batch bank 12 tab12 :=
  ⟨48, 0x0, 0x0, by decide +kernel⟩

def batch49 : Batch bank 12 tab12 :=
  ⟨49, 0x0, 0x0, by decide +kernel⟩

def batch50 : Batch bank 12 tab12 :=
  ⟨50, 0x0, 0x0, by decide +kernel⟩

def batch51 : Batch bank 12 tab12 :=
  ⟨51, 0x0, 0x0, by decide +kernel⟩

def batch52 : Batch bank 12 tab12 :=
  ⟨52, 0x0, 0x0, by decide +kernel⟩

def batch53 : Batch bank 12 tab12 :=
  ⟨53, 0x0, 0x0, by decide +kernel⟩

def batch54 : Batch bank 12 tab12 :=
  ⟨54, 0x0, 0x0, by decide +kernel⟩

def batch55 : Batch bank 12 tab12 :=
  ⟨55, 0x80000000000000, 0x95e8c7416600, by decide +kernel⟩

def batch56 : Batch bank 12 tab12 :=
  ⟨56, 0x0, 0x0, by decide +kernel⟩

def batch57 : Batch bank 12 tab12 :=
  ⟨57, 0x0, 0x0, by decide +kernel⟩

def batch58 : Batch bank 12 tab12 :=
  ⟨58, 0x0, 0x0, by decide +kernel⟩

def batch59 : Batch bank 12 tab12 :=
  ⟨59, 0x800000000400200000, 0x17aa25073146010000b4d6f034dcc02000134d6cc32dd002, by decide +kernel⟩

def batch60 : Batch bank 12 tab12 :=
  ⟨60, 0x4000000000000000000001800, 0x95deb3641c60200000952cc7416600000159ae0e624f701, by decide +kernel⟩

def batch61 : Batch bank 12 tab12 :=
  ⟨61, 0x0, 0x0, by decide +kernel⟩

def batch62 : Batch bank 12 tab12 :=
  ⟨62, 0x0, 0x0, by decide +kernel⟩

def batch63 : Batch bank 12 tab12 :=
  ⟨63, 0x0, 0x0, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
