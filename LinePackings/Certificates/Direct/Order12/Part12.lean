module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 24576 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch192 : Batch bank 12 tab12 :=
  ⟨192, 0x0, 0x0, by decide +kernel⟩

def batch193 : Batch bank 12 tab12 :=
  ⟨193, 0x200000000, 0x149398a41ae201, by decide +kernel⟩

def batch194 : Batch bank 12 tab12 :=
  ⟨194, 0x100000, 0xa656461112001, by decide +kernel⟩

def batch195 : Batch bank 12 tab12 :=
  ⟨195, 0x0, 0x0, by decide +kernel⟩

def batch196 : Batch bank 12 tab12 :=
  ⟨196, 0x0, 0x0, by decide +kernel⟩

def batch197 : Batch bank 12 tab12 :=
  ⟨197, 0x8100000800000040000000000000000a, 0x1411a169a54e030001411a169a54e03002d2531c8110c0080000042a938184e000000a65e8611120010000a65e861112001, by decide +kernel⟩

def batch198 : Batch bank 12 tab12 :=
  ⟨198, 0x200020000000204400000040000, 0xeac948358700100017aaa4883986010000095e8e821a6000000eac9483587001000099da061516e03002d49418a4184007, by decide +kernel⟩

def batch199 : Batch bank 12 tab12 :=
  ⟨199, 0x8000000000000000, 0x42693bdb7a8cab0c, by decide +kernel⟩

def batch200 : Batch bank 12 tab12 :=
  ⟨200, 0x20, 0x1aa14ea835a0e08, by decide +kernel⟩

def batch201 : Batch bank 12 tab12 :=
  ⟨201, 0x10000000000000000000000100000000, 0x42a9771850000000042a977185000, by decide +kernel⟩

def batch202 : Batch bank 12 tab12 :=
  ⟨202, 0x2000002001, 0x85eaa419c2000000042ad58184e00002b2531c8110c009, by decide +kernel⟩

def batch203 : Batch bank 12 tab12 :=
  ⟨203, 0x80c0000080000, 0x6d2ce8490600000006d2ce8490600000154b65072cf701000006d2ce8490600, by decide +kernel⟩

def batch204 : Batch bank 12 tab12 :=
  ⟨204, 0x2000000000000000, 0x12832ca41aa201, by decide +kernel⟩

def batch205 : Batch bank 12 tab12 :=
  ⟨205, 0x400000024000000000000, 0x74d74b31310000276aa9d0408c00700276aa9d0408c007, by decide +kernel⟩

def batch206 : Batch bank 12 tab12 :=
  ⟨206, 0x400000000000000, 0x276aa9d0408c007, by decide +kernel⟩

def batch207 : Batch bank 12 tab12 :=
  ⟨207, 0xe0002400000000000000, 0x2b76aa70408c007002b76aa70408c007002b76aa70408c007001b5baa70408c007000098d24a158ec03, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
