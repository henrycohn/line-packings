module

public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Signed subgraph witnesses for 12 lines, rows 30720 onward

-/

@[expose] public section

namespace LinePackings.DirectSubgraphs.Order12

open Census.PackedDisk

def batch240 : Batch bank 12 tab12 :=
  ⟨240, 0x60007d000401121e040000820020000, 0x30c338a88e4d99510b5250731483104013000112b98a44c750100017a9a4472a2c0100000531c58a05300001ccbc4959a1420700017a9a4472a2c01001e5bb0519a9150600000a59e9848cb00002254c8cf6d2cb060024bbd506839840ab5250731483104011000007da879a9110000013a9ac8531c20103916a356411a400c000078ceb762142023d24d0c448b154f0db5250731483104010000153cecc145480200016552507310401, by decide +kernel⟩

def batch241 : Batch bank 12 tab12 :=
  ⟨241, 0x20, 0x474688030e201, by decide +kernel⟩

end LinePackings.DirectSubgraphs.Order12
