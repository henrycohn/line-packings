module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0255

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10200 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 3, 1, 0, 1, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10201 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 1, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10202 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10203 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 3, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10204 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 3, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10205 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 1, 0, 1, 1, 0, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10206 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10207 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10208 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 1, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10209 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 4, 1, 0, 1, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10210 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 1, 0, 1, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10211 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10212 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10213 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 1, 0, 1, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10214 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 1, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10215 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 4, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10216 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10217 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10218 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10219 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 4, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10220 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 4, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10221 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10222 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 4, 1, 0, 1, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10223 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 4, 1, 0, 1, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10224 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 4, 1, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10225 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 4, 1, 0, 1, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10226 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 5, 4, 1, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10227 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 5, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10228 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 5, 4, 1, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10229 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1, 0, 1, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10230 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10231 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 1, 1, 0, 1] 6 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10232 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 1, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10233 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10234 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10235 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10236 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10237 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10238 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10239 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0255
