module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1163

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 9, 6, 2, 0, 2, 0, 2, 0, 1] 5 28 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 9, 6, 2, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 9, 9, 6, 2, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (27, 0x4919603a6a11a1563218915603268119d51e4073080b4d2255227e8f28919602a8e30912cbde8919302ace30914cf4f7008c11ad25221568468919302ace30914cf5d7008c11a14522576ec84b080a5e22549e7e30a8b080b4d26755634abb8a880a5de2449a79c358915603268119d51e3e1100662aceaa6712afb4919603a6a11a1562b973080b4d2255227e86e8919602a8e30912ce498919602a8e30912ce4163880b4d268556366e38919602a8e30912ce8b8919602a8e30912ce5e63880b4d2685563672672880b326245227c33862880a5a22449e7a39362880a5a22449e7a39472880b326245227c33a62880a5a22449e7a39862880a5a22449e7a399)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 9, 9, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 9, 6, 2, 0, 2, 0, 2, 0, 1] 5 23 w = true :=
  ⟨unpackHints 5 15 76 [
      (25, 0x89154032c8119d31ca389154032c8119d31c7e9808e3099682154e92089154032c8119d31ca289154032c8119d31c7d9808c119d452216692389154032c8119d31ca489154032c8119d31c7f9b08ab3809ac0c2b45489154032c8119d31cac89154032c8119d31c8a9808c119d45221664118919302ace30914cf5b7008c11a14522566ec345a4dac0455b8c01ab945a4dac0455b8c01ab88919302ace30914cf5c552cf920456c0c06424a1152032c8119d1145b0308ea2851bc90667d33080444a0ab51ae334689154032c8119d31c4b138c09d604626eba44189154032c8119d31c6c138c09d604626eba440)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 9, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 9, 6, 2, 0, 2, 0, 2, 0, 1] 10 1023 w = true :=
  ⟨unpackHints 5 15 76 [
      (21, 0x22a34032c8119d31bddb560674d6023123e73222a34032c8119d31c0201194119d252216632e22a3603268119d51dfeb3880acd2683563674722a3603268119d51de701194119d252216632922a34032c8119d31bdca288095e22435e7a29922a34032c8119d31c00a288095e22435e7a29a9228dbc0455b8c01b739228dbc0455b8c01b7222a34032c8119d31c0101194119d252216632d011d61299032254e7bab3880acd268356367bca288095e22435e7a33501216129923228ef388a2acf920456c0c063c0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 6, 2, 0, 2, 0, 2, 0, 1] 11 350 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 2, 0, 2, 0, 1] 10 174 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 3, 2, 0, 2, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 0, 0, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 2, 0, 2, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 2, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 2, 0, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 3, 2, 0, 2, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1163
