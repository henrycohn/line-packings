module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0401

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16040 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 1, 0, 0, 0, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16041 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 0, 0, 0, 1, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16042 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16043 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 0, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16044 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 1, 0, 0, 0, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16045 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 1, 0, 0, 0, 0, 1, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16046 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 0, 1, 3, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16047 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 1, 3, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16048 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16049 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16050 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 0, 0, 1, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16051 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16052 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 3, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16053 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16054 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16055 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 2, 1, 0, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16056 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 2, 1, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16057 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 1, 0, 0, 1, 3, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16058 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 1, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16059 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 2, 1, 0, 0, 1, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16060 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 1, 0, 0, 1, 3, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16061 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16062 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 3, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16063 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16064 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16065 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16066 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16067 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16068 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16069 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 0, 1, 0, 1, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16070 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 1, 0, 0, 1, 0, 1, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16071 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 1, 0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16072 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16073 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 1, 0, 0, 1, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16074 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 1, 0, 0, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16075 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 1, 0, 1, 3, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16076 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 1, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16077 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 1, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16078 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 0, 1, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16079 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0401
