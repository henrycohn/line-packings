module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0402

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16080 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16081 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16082 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 1, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16083 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16084 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 0, 1, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16085 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 3, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16086 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16087 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 3, 1, 0, 1, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16088 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 1, 0, 1, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16089 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16090 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16091 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16092 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16093 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16094 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 3, 1, 0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16095 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16096 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 0, 3, 1, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16097 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 3, 1, 0, 1, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16098 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 2, 0, 0, 3, 1, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16099 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 3, 1, 0, 1, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16100 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 0, 3, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16101 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 3, 1, 0, 1, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16102 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 1, 0, 1, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16103 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 1, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16104 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 1, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16105 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 3, 1, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16106 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 3, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16107 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 3, 1, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16108 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 1, 0, 1, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16109 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16110 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 3, 1, 0, 1, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16111 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16112 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16113 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 4, 1, 0, 1, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16114 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 4, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16115 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16116 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 1, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16117 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 1, 0, 1, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16118 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 1, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16119 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0402
