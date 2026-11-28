module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1850

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 1, 2, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 4, 1, 0, 0, 1, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 4, 1, 0, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 0, 0, 1, 2, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 4, 1, 0, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 4, 1, 0, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 4, 1, 0, 0, 1, 2, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 0, 1, 2, 0, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 2, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 2, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 1, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 1, 2, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 2, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 1, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 1, 0, 1, 0, 1, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 1, 2, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1850
