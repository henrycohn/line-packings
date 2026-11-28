module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0020

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g800 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g801 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g802 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g803 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g804 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g805 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g806 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g807 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g808 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g809 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g810 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g811 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 1, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g812 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g813 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g814 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g815 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g816 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g817 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g818 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (9, 0x720503008a951913471ba898c98601150c0a1498033a9149570c0aa32234cdc401961ef70204e3008a84990019ac5e34b66b30091f200204e3008a84990064201526184875220b7420150408cc951d0b73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g819 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 1, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g820 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g821 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g822 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g823 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g824 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g825 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g826 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g827 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g828 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g829 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g830 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g831 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g832 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g833 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g834 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g835 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g836 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g837 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g838 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g839 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 0, 1, 0, 0, 0, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0020
