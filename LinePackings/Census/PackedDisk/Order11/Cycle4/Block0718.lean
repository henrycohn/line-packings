module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0718

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28720 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28721 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28722 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 2, 0, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28723 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28724 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28725 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 5, 2, 1] 4 8 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x7100c3091492a0134a8900c30914929c0cea8009252054619d0cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28726 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28727 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28728 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28729 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28730 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28731 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 2, 0, 0, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28732 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28733 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28734 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28735 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28736 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28737 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 2, 0, 0, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28738 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 2, 0, 0, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28739 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28740 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 2, 0, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28741 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 2, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28742 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 2, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28743 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 2, 0, 0, 5, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28744 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 2, 0, 0, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28745 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28746 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28747 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28748 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28749 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28750 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 2, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28751 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28752 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 0, 0, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28753 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28754 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28755 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (21, 0x852627180851193a87852627180851193a88852627180851193a891009333a8b4c58286920051332895cdd286aa42627180851193a860008e11a0b6c9100f6008d02224d7d150be6028921220dab8c2d919c2a27180851193aa3008d222a8f4c59287d856627180851193a8c0114e11a156c91344b10093442ad3bd52ec901851232897c94286530053732a92ae11b2a0204f22a478d192ee3201521220dab8c12ab0114e11a156c91165f000921220d5b8c02e00008e11a0b6c91032a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28756 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] 2 1 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x74ea081844521a268d0185422a4f6c100b6a010121220d5b8c00c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28757 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28758 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] 3 4 w = true :=
  ⟨unpackHints 4 16 72 [
      (7, 0xa3e511214761013b2d000827a906849b00f5008c48b148951f0be593c40a208662a212dcabc409208662a212c193c40a208662a212dd8544092086629e0cdd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28759 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 3, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (9, 0x8546e4cd8601153a618546e4cd8601153a60001843090a941c009e001e251106849b00ee0105333a8b4c582a9001053442ad3bd52a3b0105333a8b4c580f9c0000f22a271a59914a01053442ad3bd50f32)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0718
