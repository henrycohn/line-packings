module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2201

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 2, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 2, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 2, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 4, 1, 0, 0, 2, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 4, 1, 0, 0, 2, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 0, 0, 2, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 0, 2, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 4, 1, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 4, 1, 0, 0, 2, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 0, 2, 0, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 2, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 0, 2, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2201
