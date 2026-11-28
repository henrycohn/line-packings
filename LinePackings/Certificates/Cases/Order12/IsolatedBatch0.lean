module

public import LinePackings.Certificates.Map.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # 12-line map certificates for IsolatedBatch0

-/

@[expose] public section

namespace LinePackings.Certificates.Cases.Order12.IsolatedBatch0
open LinePackings.Certificates.Map LinePackings.Census.PackedDisk

def idx0 : List Nat := [1416]

def hints0 : List Nat :=
  [0x49950791788002489c364ae4001225a1865020007ebbaaf36900038dc35119a80017ac7ae10b4000b169d4260a00051c3abe3fd000226035e9e680010ef5ac0e640005c199d13fe0002d1ece29cb000160de6accb80007c6235259c0003c2b21f29600011125029170000807a74c6f80000c0c0c428400004120c6102000010604a04914]

theorem ok0 : isoChunk 12 tab12 idx0 hints0 = true := by decide +kernel

end LinePackings.Certificates.Cases.Order12.IsolatedBatch0
