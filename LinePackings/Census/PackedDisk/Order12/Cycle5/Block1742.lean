module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1742

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 4, 2, 0, 0, 4, 1] 8 95 w = true :=
  ⟨unpackHints 5 15 76 [
      (50, 0x11961290e342548f74011961290e34254ad8d1225702890339944ca51008a91a14436ee358e011961290e34254cc961008c41a5453ef06ebd011961290e34254ad831225702890339944ca30091671a0a232b2bf0e011961290e34254cc9185e4672ea023123f39a1225602890339942cf0011961290e34254ad84a2880946e2435e7bb10a2880946e2435e7bb0ea2880946e2435e7bb0da2880946e2435e7bb0f1225602890339940eb81225602890339942cf6011541490c33a1787fd011961290e342548f75a2880946e2435e7a33ca2880946e2435e7a33f83ab7118124288c9990a2880946e2435e7a33da2880946e2435e7a33e12257028903399431111225702890339944e6c742f50184c22912403b9228d308178388a5b3b44aef1181453090f1c01225702890339944d0975ab30184c229103bf744aed308158388a5393732d53004b84904902f011541490c33a1788881225702890339940f471225702890339942d5f011961290e34254ccb6011961290e342548f73011961290e34254ad8c1225702890339944ca41008a91a14436ee35cc011961290e34254cc951008c41a5453ef06ec4011961290e34254ad821225702890339944ca20091671a0a232b2bf0d011961290e34254cc90a2840b4a24624ef62ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 4, 2, 0, 0, 4, 1] 9 30 w = true :=
  ⟨unpackHints 5 15 76 [
      (28, 0x3ef41110c3424a8c095c2f530813730880e295c2f530813730880e229bab73081162888064e5c2f530813730880e1b9b2d53004b741048dee9b2d53004b741048ded9b2d53004b741048dec9b2d53004b741048deb5c2f530813730880de3bb2933004b741048db7a32d33004b741048dc8bb2933004b741048dbba32d33004b741048dc1a32d33004b741048dc2a32d33004b741048dcc9b2d53004b741048e2b9b2d53004b741048e2aa32d33004b741048dcb942eb30815730880e2da32d33004b741048ddb942eb30815730880e2ca32d33004b741048ddaa32d33004b741048dcaa32d33004b741048dc9032933004b74104809ea32d33004b741048ddc9ba97308116288805ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 2, 0, 0, 4, 1] 8 14 w = true :=
  ⟨unpackHints 5 15 76 [
      (31, 0x122f2040ca231d5a4689c480b26a6735634b4101ad32095163e884b1f9c480b26a6735634d239c480b26a6735634d22b38049d52c89c6bcd2301255138cd42e162109122f2040ca231d5a46aab8049dd2c89c6bcf4eab8049dd2c89c6bcf4db38049d52c89c6bcd31b38049d52c89c6bcd3001256130d042dd411bd9c480b26a673563473000a97219915266e9877b488083ea242da791b2bc88083ea242da791b4bc88083ea242da791b3142b60208e3315209179bab60184c2291027ce12cc0a4ee463e298db7ac1b7118124288ebd00ac1b7118124288ebd018d08093ee242da798b4ac1b7118124288ebd8d83ab60184c229123727aba760184c22910272883ab60184c229123726aba760184c22910273e03a740184c22910023813006ada6e595310deb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 4, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 4, 2, 0, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 4, 2, 0, 0, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 2, 0, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 2, 0, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x40aa025a12530ce8bc5012e234954639108634202e614950439940635)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1742
