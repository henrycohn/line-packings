module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1105

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 1, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 0, 1, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 1, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0, 0, 1, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 0, 1, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 1, 0, 0, 1, 1, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 1, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 1, 0, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 0, 1, 1, 0, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 3, 1, 0, 0, 1, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1105
