module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1180

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 5, 6, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 5, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 5, 6, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 5, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 5, 6, 2, 0, 2, 0, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 6, 2, 0, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 5, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 5, 6, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 2, 5, 6, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1180
