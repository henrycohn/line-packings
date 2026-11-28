module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0843

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33720 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33721 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33722 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 5, 2, 1] 3 4 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x78914510128198134d9900e3090ca2a00cf0909145101071980cf0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33723 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 0, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33724 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33725 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33726 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33727 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33728 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33729 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 2, 0, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33730 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33731 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33732 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33733 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33734 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 0, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33735 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 0, 0, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33736 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 3, 0, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33737 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 3, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33738 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 5, 5, 2, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33739 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 3, 0, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33740 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 3, 0, 0, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33741 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 0, 0, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33742 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 0, 0, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33743 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 3, 3, 0, 0, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33744 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 3, 0, 0, 5, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33745 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 3, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33746 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 3, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33747 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 3, 0, 0, 5, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33748 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33749 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 3, 0, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33750 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 3, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33751 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 0, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33752 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 3, 0, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33753 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 3, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33754 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 3, 0, 0, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33755 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33756 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 3, 0, 0, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (11, 0x2014e309126c280f777ca224514761013b317ca224514761013b320008e3090a6c2600960104fa2906849b15b90004f51106849b00ef0126233a8b6c110f9b012624428d5b8c2a3a0126233a8b6c112a8f001e022a076a049144202624428d5b8c0f31)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33757 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 4, 3, 0, 0, 5, 5, 2, 1] 3 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (24, 0x121c4019938d1415b6011c811a0b6d651549011c811a0b6d6515a1012223328b9b910a7e0126233a8b6c110f9d84c547180851193a8a9c45471808511934be84c547180851193a8b9c45471808511934bf00a20332497a88003a012624428d5b8c2a57a445271808511934bd0126233a8b6c112a9101a001224d7a89028a011c811a0b6d6532ef012461220d5d5c2d0a202461220d5d5c1269001e022a076a04914640a4022a8f8b0d0cf040a4022a8f8b0d0f73202624428d5b8c0ede202624428d5b8c0f5d20206121d55cd80b9e002461220d2adc015f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33758 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 4, 3, 0, 0, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g33759 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 3, 0, 0, 5, 5, 2, 1] 3 5 w = true :=
  ⟨unpackHints 4 16 72 [
      (5, 0x104fa2906849b15c714e20332897a880bab788159208662a212c00080f9208662a200c89881582086629e0c81)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0843
