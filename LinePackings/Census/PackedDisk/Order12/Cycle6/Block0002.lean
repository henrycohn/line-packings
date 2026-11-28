module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 6-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle6.Block0002

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 4, 1, 0, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 3, 0, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 0, 4, 1, 0, 1, 0] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 5, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 5, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 5, 4, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91 : ∃ w, groupOk (mkPar 12 6) tab12 300 [5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 6, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 7, 6, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackHints 6 15 76 [
      (4, 0x4d593712f03004af68d4c593b90efa284075b4aa593890efb2840768eb2593712b03004af68d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94 : ∃ w, groupOk (mkPar 12 6) tab12 300 [7, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95 : ∃ w, groupOk (mkPar 12 6) tab12 300 [8, 6, 4, 1, 0, 1, 0] 10 1023 w = true :=
  ⟨unpackHints 6 15 76 [
      (2, 0x449b780aae3008a768dacece3310201151a099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96 : ∃ w, groupOk (mkPar 12 6) tab12 300 [6, 4, 1, 0, 1, 0] 9 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 0, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g105 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 0, 1, 0, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g106 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 0, 1, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g107 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 1, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g108 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 1, 0, 1, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g109 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 4, 1, 0, 1, 0, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g110 : ∃ w, groupOk (mkPar 12 6) tab12 300 [4, 1, 0, 1, 0, 3, 1, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g111 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 1, 0, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g112 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g113 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g114 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 1, 0, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g115 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g116 : ∃ w, groupOk (mkPar 12 6) tab12 300 [2, 0, 2, 0, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g117 : ∃ w, groupOk (mkPar 12 6) tab12 300 [0, 2, 0, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g118 : ∃ w, groupOk (mkPar 12 6) tab12 300 [3, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g119 : ∃ w, groupOk (mkPar 12 6) tab12 300 [1, 0, 4, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle6.Block0002
