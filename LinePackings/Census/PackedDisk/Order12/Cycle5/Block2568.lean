module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2568

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 1, 6, 7, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 6, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 1, 6, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 1, 6, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 1, 6, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 6, 7, 6, 4, 1] 8 190 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 7, 6, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨unpackHints 5 15 76 [
      (15, 0x93c04552c34c5868b12bbc0454a834c5868727bbc0454a834c586874cbbc0454a834c5868742bbc0454a834c586873e1228a200d69c58f05d2930698dea0229e786c1930698dea0229e786c2930698dea0229e78739930698dea0229e7873a1228a200d69c58f05be012ae408d68cd8b863a0126e408d4bc58b85ac0126e408d4bc58b85ad0122e408d2bd18b858e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x1229251010b38cc0669)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 0, 0, 0, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 0, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 0, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 3, 0, 0, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 3, 0, 0, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 0, 0, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 0, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 0, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2568
