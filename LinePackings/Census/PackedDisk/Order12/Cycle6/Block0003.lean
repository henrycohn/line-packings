module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0003

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g120 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 2, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g121 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 2, 0, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g122 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g123 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 2, 0, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g124 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 5, 2, 0, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g125 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 5, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g126 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 5, 2, 0, 3, 1, 0] 10 1023 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g127 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 2, 0, 3, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g128 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g129 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g130 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 4, 3, 1, 0] 6 63 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xa3da54486bbc0c0768e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g131 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 4, 3, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g132 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0xaad2374cf1b3080768db16ab839336180275b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g133 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g134 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1, 0, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0xaacb6740ed92040f5b4b446964cabab8c0f68d48d759b9b781804f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g135 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 1, 0, 4, 3, 1, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xbacad848efa2040f68e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g136 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g137 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g138 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g139 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g140 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g141 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g142 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 5, 3, 1, 0] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (4, 0x75d66848ada2040f68eb246c9b97581804f68db557071a6c2004875b455a2464c69ab8c0f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g143 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 0, 5, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g144 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 5, 3, 1, 0] 3 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (1, 0xa3da2448abbc0c0768e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g145 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 5, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g146 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 5, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g147 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 5, 3, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g148 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g149 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 3, 0, 5, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g150 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 0, 5, 3, 1, 0] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0xaaec6740ad92040f5b4b452464c6bab8c0f68d48eac9b97781804f68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g151 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 0, 5, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g152 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 3, 0, 5, 3, 1, 0] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g153 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 5, 3, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g154 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g155 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 4, 5, 3, 1, 0] 5 31 w = true :=
  ⟨unpackHints 6 15 76 [
      (5, 0x79db4bc8ab8204020992aeadbc13371802768d795726dc69ac0c0768d595f76c8f1a2040f68d8dc8fa298600912f5b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g156 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 4, 5, 3, 1, 0] 2 1 w = true :=
  ⟨unpackHints 6 15 76 [
      (3, 0x6bcf2bd0698a880a0995d5d781a6c20048768d2da0d921c60095475b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g157 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 5, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g158 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 5, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g159 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 5, 5, 3, 1, 0] 2 3 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0xaae1671a481008ca0998a46c9d8abab8c0a099)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0003
