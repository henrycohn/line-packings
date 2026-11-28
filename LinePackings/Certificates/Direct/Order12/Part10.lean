module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 20480 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch160 : Batch bank 12 tab12 :=
  ⟨160, 0x4000000000000100, 0xa65e06111200100292831483104009, by decide +kernel⟩

def batch161 : Batch bank 12 tab12 :=
  ⟨161, 0x0, 0x0, by decide +kernel⟩

def batch162 : Batch bank 12 tab12 :=
  ⟨162, 0x2000000, 0x6d2ce8490600, by decide +kernel⟩

def batch163 : Batch bank 12 tab12 :=
  ⟨163, 0x1000, 0x12832ca41aa201, by decide +kernel⟩

def batch164 : Batch bank 12 tab12 :=
  ⟨164, 0x0, 0x0, by decide +kernel⟩

def batch165 : Batch bank 12 tab12 :=
  ⟨165, 0x0, 0x0, by decide +kernel⟩

def batch166 : Batch bank 12 tab12 :=
  ⟨166, 0x8000000000000000000000000000000, 0xa656061112001, by decide +kernel⟩

def batch167 : Batch bank 12 tab12 :=
  ⟨167, 0x20001004400000000000200, 0x2928314831040080000a65e061112001002928314831040090000a6560611120010000a65e061112001, by decide +kernel⟩

def batch168 : Batch bank 12 tab12 :=
  ⟨168, 0x0, 0x0, by decide +kernel⟩

def batch169 : Batch bank 12 tab12 :=
  ⟨169, 0x0, 0x0, by decide +kernel⟩

def batch170 : Batch bank 12 tab12 :=
  ⟨170, 0x0, 0x0, by decide +kernel⟩

def batch171 : Batch bank 12 tab12 :=
  ⟨171, 0x0, 0x0, by decide +kernel⟩

def batch172 : Batch bank 12 tab12 :=
  ⟨172, 0x0, 0x0, by decide +kernel⟩

def batch173 : Batch bank 12 tab12 :=
  ⟨173, 0x0, 0x0, by decide +kernel⟩

def batch174 : Batch bank 12 tab12 :=
  ⟨174, 0x0, 0x0, by decide +kernel⟩

def batch175 : Batch bank 12 tab12 :=
  ⟨175, 0x0, 0x0, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
