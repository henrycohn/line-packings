module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2200

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 2, 1, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 0, 6, 4, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 1, 0, 6, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 6, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 2, 1, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 2, 1, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 2, 1, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 2, 1, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 2, 1, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 2, 1, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 2, 1, 0, 6, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 1, 0, 6, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 6, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 1, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 6, 4, 1] 4 8 w = true :=
  ⟨unpackHints 5 15 76 [
      (2, 0x9b90230095b414c8bc593c4851015b40cc0bc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 2, 0, 6, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2200
