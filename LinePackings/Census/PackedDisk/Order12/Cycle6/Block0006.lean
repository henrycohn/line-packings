module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0006

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g240 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g241 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g242 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g243 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 1, 0, 1, 0, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g244 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g245 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g246 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g247 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 1, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g248 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 2, 0, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g249 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 2, 0, 1, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g250 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g251 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 2, 0, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g252 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 5, 2, 0, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g253 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 5, 2, 0, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g254 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 2, 0, 1, 0, 1, 0, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g255 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 1, 0, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g256 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g257 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 3, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g258 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 3, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g259 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 3, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g260 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 3, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g261 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 3, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g262 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1, 0, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g263 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g264 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g265 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g266 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g267 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 4, 1, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g268 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g269 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 0, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g270 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 0, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g271 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 4, 1, 0, 1, 0, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g272 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g273 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 5, 4, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g274 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g275 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 4, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g276 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g277 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 4, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g278 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 6, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g279 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0006
