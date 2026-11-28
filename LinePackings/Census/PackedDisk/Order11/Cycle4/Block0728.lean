module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0728

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29120 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 6, 4, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (32, 0x33a752004d82152d0d01154408d19b1d0af701194408d35ba11af301152718556a20398101152718556a20291301152408d58b1d0a56121d5200d38b140b67121d5200d38b140bbf12215200cb9b983a3c12215200cb9b981b6033a752004d82152d0c342752004d7a152e9301194408d35ba11adc01152718556a20397d342752004d7a153db601152718556a20290f121d5200d38b140b6633a752004d82152a3812215200cb9b981a5101152718556a2023b801152718556a202226121d5200d38b140a4b01152718556a2020b633a932004d82152a9401154408d19b1d0b4901194408d35ba11afb40804ac24a3bda351001152718556a202957121d3200d1a3140a8701152408d58b1d0a7d01152408d58b1d0a60121d5200d38b140b68)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29121 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 6, 4, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29122 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 4, 2, 0, 0, 5, 2, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29123 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 4, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29124 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 2, 0, 0, 5, 2, 1] 6 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (21, 0x121f551013819813000115282054619d09b10115282054619d098d0115282054619d0976121f551013819812f50115282054619d0968122155101371980fa5122155101371980e790115282054619d0f280115282054619d0eab122155101371980e380119482053599d25f80115282054619d0d850115282054619d0d030119482053599d17050115282054619d0f590115282054619d0eda122155101371980f66122155101371980f54122155101371980e680115282054619d0da8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29125 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 0, 5, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29126 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 5, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29127 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29128 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29129 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29130 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29131 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29132 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29133 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29134 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29135 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29136 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29137 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29138 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29139 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29140 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29141 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 0, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29142 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29143 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29144 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29145 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29146 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 1, 0, 0, 1, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29147 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 0, 1, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29148 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 1, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29149 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 1, 1, 0, 0, 1, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29150 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 1, 1, 0, 0, 1, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29151 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 1, 0, 0, 1, 0, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29152 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 1, 0, 0, 1, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29153 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29154 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29155 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29156 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29157 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 1, 1, 0, 0, 1, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29158 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 1, 0, 0, 1, 0, 5, 2, 1] 5 19 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29159 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0728
