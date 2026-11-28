module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0647

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25880 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 0, 5, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25881 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 5, 5, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25882 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25883 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 5, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25884 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25885 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25886 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1] 6 4 w = true :=
  ⟨unpackHints 4 14 65 [
      (3, 0x93708c85323034c049c4c26290e01a6404e024198a7830b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25887 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25888 : ∃ w, groupOk (mkPar 10 4) tab10 300 [] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0647
