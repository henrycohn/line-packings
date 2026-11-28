module

public import LinePackings.Census.PackedDisk.Kernel
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2404

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 0, 1, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 6, 6, 4, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 6, 6, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 6, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 6, 6, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 0, 6, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 1, 0, 1, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 1, 0, 1, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 0, 6, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 0, 6, 6, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 1, 0, 1, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 1, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 1, 0, 6, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 0, 6, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 1, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 6, 6, 4, 1] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 6, 6, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 6, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 6, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 6, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 6, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 6, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2404
