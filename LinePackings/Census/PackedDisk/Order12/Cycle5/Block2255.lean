module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2255

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 5, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 0, 5, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 5, 4, 0, 6, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 4, 0, 6, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 5, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 5, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 4, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 2, 0, 5, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 0, 5, 4, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 5, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 5, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 5, 4, 0, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 4, 0, 6, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 4, 0, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 5, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 4, 0, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 4, 0, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 4, 0, 6, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 5, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 3, 0, 5, 4, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 5, 4, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2255
