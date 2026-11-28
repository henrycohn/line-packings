module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0317

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 5, 2, 0, 1, 0, 1, 0] 10 766 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x61015b4e2e5a467276f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 1, 0, 1, 0] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 4, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 4, 5, 2, 0, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 5, 2, 0, 1, 0, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 1, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (2, 0x450188119d178890000a6090401a0ff88b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (44, 0x1201235090b29ecb76ba22ca60a4401a0fefaf018825219283ab645e21290031290732775f982018aa09d241a16507c010c2429d2a3236c6fab3284501c811a131aeca4ac850a04019cdb76b00886639568225492b10104a430d4b3a70bd3f010ce83053b2a884dc10104a450d2b322e96f20114241a907327716f10094021a4e821b5840063ac45020811a5539a30118232290929f79af0008c4629d49221612ad03284501c811a130142011424199283ab63d3e011c68099242a96ccc61290031290732775f9fa22ca60a4401a0feef90228a60a4401a0f852d63ac45020811a5539a263ac45020811a5539a4122403128e62a37375363ac45020811a5539a063ac45020811a5539a1a4ac850a04019cdba8403284501c811a1301432014241a90732770b0f201424199283ab630ec201424199283ab64e4f000824195073274008d1290031290732775f9ca22ca60a4401a0fecc1009402190e849b484590104a450d2b322e8b1100044428d2a322e808e00184501c811a13002a0104a430d4b3a708d52201424199283ab60d51201424199283ab61d6a000403110e62a320002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 5, 2, 0, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0317
