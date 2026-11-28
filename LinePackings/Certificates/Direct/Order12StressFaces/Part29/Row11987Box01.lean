module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11987 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11987_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11987Pattern row11987Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11987_1_start : Option (Grid 12) := box11987_1_startRows.map Grid.ofRows
private theorem box11987_1_start_eq : (some (angleStart row11987Pattern row11987Cuts (204157319045446, 204526754952379))) = box11987_1_start := by decide +kernel

private def box11987_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_start.bind (run row11987Orientation.signs 4 0x213053a8b8a54031))).map Grid.toRows)
private def box11987_1_gram0_run0 : Option (Grid 12) := box11987_1_gram0_run0Rows.map Grid.ofRows
private theorem box11987_1_gram0_run0_eq : (box11987_1_start.bind (run row11987Orientation.signs 4 0x213053a8b8a54031)) = box11987_1_gram0_run0 := by decide +kernel

private theorem box11987_1_gram0_run : box11987_1_start.bind (run row11987Orientation.signs 4 0x213053a8b8a54031) = box11987_1_gram0_run0 :=
  box11987_1_gram0_run0_eq

private def box11987_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram0_run0 0 0 0 5 (109603744591009) false).map Grid.toRows)
private def box11987_1_gram0_left : Option (Grid 12) := box11987_1_gram0_leftRows.map Grid.ofRows
private theorem box11987_1_gram0_left_eq : splitChild? row11987Orientation.signs box11987_1_gram0_run0 0 0 0 5 (109603744591009) false = box11987_1_gram0_left := by decide +kernel

private def box11987_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram0_run0 0 0 0 5 (109603744591009) true).map Grid.toRows)
private def box11987_1_gram0_right : Option (Grid 12) := box11987_1_gram0_rightRows.map Grid.ofRows
private theorem box11987_1_gram0_right_eq : splitChild? row11987Orientation.signs box11987_1_gram0_run0 0 0 0 5 (109603744591009) true = box11987_1_gram0_right := by decide +kernel

private theorem box11987_1_gram1_run : box11987_1_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_1_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_1_gram0_left

private def box11987_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram0_left 0 0 0 7 (112005162850217) false).map Grid.toRows)
private def box11987_1_gram1_left : Option (Grid 12) := box11987_1_gram1_leftRows.map Grid.ofRows
private theorem box11987_1_gram1_left_eq : splitChild? row11987Orientation.signs box11987_1_gram0_left 0 0 0 7 (112005162850217) false = box11987_1_gram1_left := by decide +kernel

private def box11987_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram0_left 0 0 0 7 (112005162850217) true).map Grid.toRows)
private def box11987_1_gram1_right : Option (Grid 12) := box11987_1_gram1_rightRows.map Grid.ofRows
private theorem box11987_1_gram1_right_eq : splitChild? row11987Orientation.signs box11987_1_gram0_left 0 0 0 7 (112005162850217) true = box11987_1_gram1_right := by decide +kernel

private def box11987_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_1_gram2_run0 : Option (Grid 12) := box11987_1_gram2_run0Rows.map Grid.ofRows
private theorem box11987_1_gram2_run0_eq : (box11987_1_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_1_gram2_run0 := by decide +kernel

private theorem box11987_1_gram2_run : box11987_1_gram1_left.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_1_gram2_run0 :=
  box11987_1_gram2_run0_eq

private def box11987_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram2_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11987_1_gram2_left : Option (Grid 12) := box11987_1_gram2_leftRows.map Grid.ofRows
private theorem box11987_1_gram2_left_eq : splitChild? row11987Orientation.signs box11987_1_gram2_run0 0 0 0 5 (62142239410324) false = box11987_1_gram2_left := by decide +kernel

private def box11987_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram2_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11987_1_gram2_right : Option (Grid 12) := box11987_1_gram2_rightRows.map Grid.ofRows
private theorem box11987_1_gram2_right_eq : splitChild? row11987Orientation.signs box11987_1_gram2_run0 0 0 0 5 (62142239410324) true = box11987_1_gram2_right := by decide +kernel

private def box11987_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram2_left.bind (run row11987Orientation.signs 4 0x8054847054708750))).map Grid.toRows)
private def box11987_1_gram3_run0 : Option (Grid 12) := box11987_1_gram3_run0Rows.map Grid.ofRows
private theorem box11987_1_gram3_run0_eq : (box11987_1_gram2_left.bind (run row11987Orientation.signs 4 0x8054847054708750)) = box11987_1_gram3_run0 := by decide +kernel

private theorem box11987_1_gram3_run : box11987_1_gram2_left.bind (run row11987Orientation.signs 4 0x8054847054708750) = box11987_1_gram3_run0 :=
  box11987_1_gram3_run0_eq

def box11987_1_gram3 : Tree 12 := .close 4 0x8054847054708750
private theorem box11987_1_gram3_checked : box11987_1_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram3_run (by decide +kernel)

private theorem box11987_1_gram4_run : box11987_1_gram2_right.bind (run row11987Orientation.signs 0 0x0) = box11987_1_gram2_right :=
  run_from_zero row11987Orientation.signs 0 box11987_1_gram2_right

private def box11987_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram2_right 0 0 0 7 (65744366799136) false).map Grid.toRows)
private def box11987_1_gram4_left : Option (Grid 12) := box11987_1_gram4_leftRows.map Grid.ofRows
private theorem box11987_1_gram4_left_eq : splitChild? row11987Orientation.signs box11987_1_gram2_right 0 0 0 7 (65744366799136) false = box11987_1_gram4_left := by decide +kernel

private def box11987_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram2_right 0 0 0 7 (65744366799136) true).map Grid.toRows)
private def box11987_1_gram4_right : Option (Grid 12) := box11987_1_gram4_rightRows.map Grid.ofRows
private theorem box11987_1_gram4_right_eq : splitChild? row11987Orientation.signs box11987_1_gram2_right 0 0 0 7 (65744366799136) true = box11987_1_gram4_right := by decide +kernel

private def box11987_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram4_left.bind (run row11987Orientation.signs 4 0x4052427154702170))).map Grid.toRows)
private def box11987_1_gram5_run0 : Option (Grid 12) := box11987_1_gram5_run0Rows.map Grid.ofRows
private theorem box11987_1_gram5_run0_eq : (box11987_1_gram4_left.bind (run row11987Orientation.signs 4 0x4052427154702170)) = box11987_1_gram5_run0 := by decide +kernel

private theorem box11987_1_gram5_run : box11987_1_gram4_left.bind (run row11987Orientation.signs 4 0x4052427154702170) = box11987_1_gram5_run0 :=
  box11987_1_gram5_run0_eq

def box11987_1_gram5 : Tree 12 := .close 4 0x4052427154702170
private theorem box11987_1_gram5_checked : box11987_1_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram5_run (by decide +kernel)

private def box11987_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram4_right.bind (run row11987Orientation.signs 5 0xb0724071548084707130))).map Grid.toRows)
private def box11987_1_gram6_run0 : Option (Grid 12) := box11987_1_gram6_run0Rows.map Grid.ofRows
private theorem box11987_1_gram6_run0_eq : (box11987_1_gram4_right.bind (run row11987Orientation.signs 5 0xb0724071548084707130)) = box11987_1_gram6_run0 := by decide +kernel

private theorem box11987_1_gram6_run : box11987_1_gram4_right.bind (run row11987Orientation.signs 5 0xb0724071548084707130) = box11987_1_gram6_run0 :=
  box11987_1_gram6_run0_eq

private def box11987_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram6_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box11987_1_gram6_left : Option (Grid 12) := box11987_1_gram6_leftRows.map Grid.ofRows
private theorem box11987_1_gram6_left_eq : splitChild? row11987Orientation.signs box11987_1_gram6_run0 0 0 0 5 (85872992000666) false = box11987_1_gram6_left := by decide +kernel

private def box11987_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram6_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box11987_1_gram6_right : Option (Grid 12) := box11987_1_gram6_rightRows.map Grid.ofRows
private theorem box11987_1_gram6_right_eq : splitChild? row11987Orientation.signs box11987_1_gram6_run0 0 0 0 5 (85872992000666) true = box11987_1_gram6_right := by decide +kernel

private def box11987_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram6_left.bind (run row11987Orientation.signs 17 0x743043104075705454a0a075a0b5b05454baa0b7b0547054b45054bab45054bab450))).map Grid.toRows)
private def box11987_1_gram7_run0 : Option (Grid 12) := box11987_1_gram7_run0Rows.map Grid.ofRows
private theorem box11987_1_gram7_run0_eq : (box11987_1_gram6_left.bind (run row11987Orientation.signs 17 0x743043104075705454a0a075a0b5b05454baa0b7b0547054b45054bab45054bab450)) = box11987_1_gram7_run0 := by decide +kernel

private theorem box11987_1_gram7_run : box11987_1_gram6_left.bind (run row11987Orientation.signs 17 0x743043104075705454a0a075a0b5b05454baa0b7b0547054b45054bab45054bab450) = box11987_1_gram7_run0 :=
  box11987_1_gram7_run0_eq

def box11987_1_gram7 : Tree 12 := .close 17 0x743043104075705454a0a075a0b5b05454baa0b7b0547054b45054bab45054bab450
private theorem box11987_1_gram7_checked : box11987_1_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram7_run (by decide +kernel)

private def box11987_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram6_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_1_gram8_run0 : Option (Grid 12) := box11987_1_gram8_run0Rows.map Grid.ofRows
private theorem box11987_1_gram8_run0_eq : (box11987_1_gram6_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_1_gram8_run0 := by decide +kernel

private theorem box11987_1_gram8_run : box11987_1_gram6_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_1_gram8_run0 :=
  box11987_1_gram8_run0_eq

private def box11987_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram8_run0 0 0 0 7 (88874764824676) false).map Grid.toRows)
private def box11987_1_gram8_left : Option (Grid 12) := box11987_1_gram8_leftRows.map Grid.ofRows
private theorem box11987_1_gram8_left_eq : splitChild? row11987Orientation.signs box11987_1_gram8_run0 0 0 0 7 (88874764824676) false = box11987_1_gram8_left := by decide +kernel

private def box11987_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram8_run0 0 0 0 7 (88874764824676) true).map Grid.toRows)
private def box11987_1_gram8_right : Option (Grid 12) := box11987_1_gram8_rightRows.map Grid.ofRows
private theorem box11987_1_gram8_right_eq : splitChild? row11987Orientation.signs box11987_1_gram8_run0 0 0 0 7 (88874764824676) true = box11987_1_gram8_right := by decide +kernel

private def box11987_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram8_left.bind (run row11987Orientation.signs 8 0x74104075705454a0a075a07440717130))).map Grid.toRows)
private def box11987_1_gram9_run0 : Option (Grid 12) := box11987_1_gram9_run0Rows.map Grid.ofRows
private theorem box11987_1_gram9_run0_eq : (box11987_1_gram8_left.bind (run row11987Orientation.signs 8 0x74104075705454a0a075a07440717130)) = box11987_1_gram9_run0 := by decide +kernel

private theorem box11987_1_gram9_run : box11987_1_gram8_left.bind (run row11987Orientation.signs 8 0x74104075705454a0a075a07440717130) = box11987_1_gram9_run0 :=
  box11987_1_gram9_run0_eq

def box11987_1_gram9 : Tree 12 := .close 8 0x74104075705454a0a075a07440717130
private theorem box11987_1_gram9_checked : box11987_1_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram9_run (by decide +kernel)

private def box11987_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram8_right.bind (run row11987Orientation.signs 32 0xb296b985b285b87582a38753a25395439243324054baa3b7b4a742b6b276b3759384537484a0437084504250534074306420431054bab4a7b2a7a0744031b4704370a250425074304310a0744271403143704310807360724071327087507130))).map Grid.toRows)
private def box11987_1_gram10_run0 : Option (Grid 12) := box11987_1_gram10_run0Rows.map Grid.ofRows
private theorem box11987_1_gram10_run0_eq : (box11987_1_gram8_right.bind (run row11987Orientation.signs 32 0xb296b985b285b87582a38753a25395439243324054baa3b7b4a742b6b276b3759384537484a0437084504250534074306420431054bab4a7b2a7a0744031b4704370a250425074304310a0744271403143704310807360724071327087507130)) = box11987_1_gram10_run0 := by decide +kernel

private def box11987_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram10_run0.bind (run row11987Orientation.signs 16 0xb296b985b285b87582a38753a25395439243324054baa3b7b4a742b6b276b375))).map Grid.toRows)
private def box11987_1_gram10_run32 : Option (Grid 12) := box11987_1_gram10_run32Rows.map Grid.ofRows
private theorem box11987_1_gram10_run32_eq : (box11987_1_gram10_run0.bind (run row11987Orientation.signs 16 0xb296b985b285b87582a38753a25395439243324054baa3b7b4a742b6b276b375)) = box11987_1_gram10_run32 := by decide +kernel

private theorem box11987_1_gram10_run : box11987_1_gram8_right.bind (run row11987Orientation.signs 48 0xb296b985b285b87582a38753a25395439243324054baa3b7b4a742b6b276b3759384537484a0437084504250534074306420431054bab4a7b2a7a0744031b4704370a250425074304310a0744271403143704310807360724071327087507130) = box11987_1_gram10_run32 :=
  run_from_eq row11987Orientation.signs 32 16 0xb296b985b285b87582a38753a25395439243324054baa3b7b4a742b6b276b3759384537484a0437084504250534074306420431054bab4a7b2a7a0744031b4704370a250425074304310a0744271403143704310807360724071327087507130 box11987_1_gram10_run0_eq (box11987_1_gram10_run32_eq)

def box11987_1_gram10 : Tree 12 := .close 48 0xb296b985b285b87582a38753a25395439243324054baa3b7b4a742b6b276b3759384537484a0437084504250534074306420431054bab4a7b2a7a0744031b4704370a250425074304310a0744271403143704310807360724071327087507130
private theorem box11987_1_gram10_checked : box11987_1_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box11987_1_gram10_run (by decide +kernel)

def box11987_1_gram8 : Tree 12 := .split 1 0xa085 0 7 (88874764824676) box11987_1_gram9 box11987_1_gram10
private theorem box11987_1_gram8_checked : box11987_1_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box11987_1_gram8_run box11987_1_gram8_left_eq box11987_1_gram8_right_eq box11987_1_gram9_checked box11987_1_gram10_checked

def box11987_1_gram6 : Tree 12 := .split 5 0xb0724071548084707130 0 5 (85872992000666) box11987_1_gram7 box11987_1_gram8
private theorem box11987_1_gram6_checked : box11987_1_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box11987_1_gram6_run box11987_1_gram6_left_eq box11987_1_gram6_right_eq box11987_1_gram7_checked box11987_1_gram8_checked

def box11987_1_gram4 : Tree 12 := .split 0 0x0 0 7 (65744366799136) box11987_1_gram5 box11987_1_gram6
private theorem box11987_1_gram4_checked : box11987_1_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_1_gram4_run box11987_1_gram4_left_eq box11987_1_gram4_right_eq box11987_1_gram5_checked box11987_1_gram6_checked

def box11987_1_gram2 : Tree 12 := .split 3 0x421040712170 0 5 (62142239410324) box11987_1_gram3 box11987_1_gram4
private theorem box11987_1_gram2_checked : box11987_1_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_1_gram2_run box11987_1_gram2_left_eq box11987_1_gram2_right_eq box11987_1_gram3_checked box11987_1_gram4_checked

private theorem box11987_1_gram11_run : box11987_1_gram1_right.bind (run row11987Orientation.signs 0 0x0) = box11987_1_gram1_right :=
  run_from_zero row11987Orientation.signs 0 box11987_1_gram1_right

private def box11987_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram1_right 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11987_1_gram11_left : Option (Grid 12) := box11987_1_gram11_leftRows.map Grid.ofRows
private theorem box11987_1_gram11_left_eq : splitChild? row11987Orientation.signs box11987_1_gram1_right 0 0 0 5 (62142239410324) false = box11987_1_gram11_left := by decide +kernel

private def box11987_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram1_right 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11987_1_gram11_right : Option (Grid 12) := box11987_1_gram11_rightRows.map Grid.ofRows
private theorem box11987_1_gram11_right_eq : splitChild? row11987Orientation.signs box11987_1_gram1_right 0 0 0 5 (62142239410324) true = box11987_1_gram11_right := by decide +kernel

private def box11987_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram11_left.bind (run row11987Orientation.signs 1 0xb075))).map Grid.toRows)
private def box11987_1_gram12_run0 : Option (Grid 12) := box11987_1_gram12_run0Rows.map Grid.ofRows
private theorem box11987_1_gram12_run0_eq : (box11987_1_gram11_left.bind (run row11987Orientation.signs 1 0xb075)) = box11987_1_gram12_run0 := by decide +kernel

private theorem box11987_1_gram12_run : box11987_1_gram11_left.bind (run row11987Orientation.signs 1 0xb075) = box11987_1_gram12_run0 :=
  box11987_1_gram12_run0_eq

private def box11987_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram12_run0 0 0 0 7 (143436753441737) false).map Grid.toRows)
private def box11987_1_gram12_left : Option (Grid 12) := box11987_1_gram12_leftRows.map Grid.ofRows
private theorem box11987_1_gram12_left_eq : splitChild? row11987Orientation.signs box11987_1_gram12_run0 0 0 0 7 (143436753441737) false = box11987_1_gram12_left := by decide +kernel

private def box11987_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram12_run0 0 0 0 7 (143436753441737) true).map Grid.toRows)
private def box11987_1_gram12_right : Option (Grid 12) := box11987_1_gram12_rightRows.map Grid.ofRows
private theorem box11987_1_gram12_right_eq : splitChild? row11987Orientation.signs box11987_1_gram12_run0 0 0 0 7 (143436753441737) true = box11987_1_gram12_right := by decide +kernel

private def box11987_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram12_left.bind (run row11987Orientation.signs 12 0x4075407370434310403154a043704310a0b7a07440717130))).map Grid.toRows)
private def box11987_1_gram13_run0 : Option (Grid 12) := box11987_1_gram13_run0Rows.map Grid.ofRows
private theorem box11987_1_gram13_run0_eq : (box11987_1_gram12_left.bind (run row11987Orientation.signs 12 0x4075407370434310403154a043704310a0b7a07440717130)) = box11987_1_gram13_run0 := by decide +kernel

private theorem box11987_1_gram13_run : box11987_1_gram12_left.bind (run row11987Orientation.signs 12 0x4075407370434310403154a043704310a0b7a07440717130) = box11987_1_gram13_run0 :=
  box11987_1_gram13_run0_eq

def box11987_1_gram13 : Tree 12 := .close 12 0x4075407370434310403154a043704310a0b7a07440717130
private theorem box11987_1_gram13_checked : box11987_1_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram13_run (by decide +kernel)

private def box11987_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram12_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_1_gram14_run0 : Option (Grid 12) := box11987_1_gram14_run0Rows.map Grid.ofRows
private theorem box11987_1_gram14_run0_eq : (box11987_1_gram12_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_1_gram14_run0 := by decide +kernel

private theorem box11987_1_gram14_run : box11987_1_gram12_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_1_gram14_run0 :=
  box11987_1_gram14_run0_eq

def box11987_1_gram14 : Tree 12 := .close 1 0x7230
private theorem box11987_1_gram14_checked : box11987_1_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box11987_1_gram14_run (by decide +kernel)

def box11987_1_gram12 : Tree 12 := .split 1 0xb075 0 7 (143436753441737) box11987_1_gram13 box11987_1_gram14
private theorem box11987_1_gram12_checked : box11987_1_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box11987_1_gram12_run box11987_1_gram12_left_eq box11987_1_gram12_right_eq box11987_1_gram13_checked box11987_1_gram14_checked

private theorem box11987_1_gram15_run : box11987_1_gram11_right.bind (run row11987Orientation.signs 0 0x0) = box11987_1_gram11_right :=
  run_from_zero row11987Orientation.signs 0 box11987_1_gram11_right

private def box11987_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram11_right 0 0 0 7 (143436753441737) false).map Grid.toRows)
private def box11987_1_gram15_left : Option (Grid 12) := box11987_1_gram15_leftRows.map Grid.ofRows
private theorem box11987_1_gram15_left_eq : splitChild? row11987Orientation.signs box11987_1_gram11_right 0 0 0 7 (143436753441737) false = box11987_1_gram15_left := by decide +kernel

private def box11987_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram11_right 0 0 0 7 (143436753441737) true).map Grid.toRows)
private def box11987_1_gram15_right : Option (Grid 12) := box11987_1_gram15_rightRows.map Grid.ofRows
private theorem box11987_1_gram15_right_eq : splitChild? row11987Orientation.signs box11987_1_gram11_right 0 0 0 7 (143436753441737) true = box11987_1_gram15_right := by decide +kernel

private def box11987_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram15_left.bind (run row11987Orientation.signs 9 0x704343104073431040314370431040717130))).map Grid.toRows)
private def box11987_1_gram16_run0 : Option (Grid 12) := box11987_1_gram16_run0Rows.map Grid.ofRows
private theorem box11987_1_gram16_run0_eq : (box11987_1_gram15_left.bind (run row11987Orientation.signs 9 0x704343104073431040314370431040717130)) = box11987_1_gram16_run0 := by decide +kernel

private theorem box11987_1_gram16_run : box11987_1_gram15_left.bind (run row11987Orientation.signs 9 0x704343104073431040314370431040717130) = box11987_1_gram16_run0 :=
  box11987_1_gram16_run0_eq

def box11987_1_gram16 : Tree 12 := .close 9 0x704343104073431040314370431040717130
private theorem box11987_1_gram16_checked : box11987_1_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram16_run (by decide +kernel)

private def box11987_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram15_right.bind (run row11987Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11987_1_gram17_run0 : Option (Grid 12) := box11987_1_gram17_run0Rows.map Grid.ofRows
private theorem box11987_1_gram17_run0_eq : (box11987_1_gram15_right.bind (run row11987Orientation.signs 1 0x7230)) = box11987_1_gram17_run0 := by decide +kernel

private theorem box11987_1_gram17_run : box11987_1_gram15_right.bind (run row11987Orientation.signs 1 0x7230) = box11987_1_gram17_run0 :=
  box11987_1_gram17_run0_eq

def box11987_1_gram17 : Tree 12 := .close 1 0x7230
private theorem box11987_1_gram17_checked : box11987_1_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box11987_1_gram17_run (by decide +kernel)

def box11987_1_gram15 : Tree 12 := .split 0 0x0 0 7 (143436753441737) box11987_1_gram16 box11987_1_gram17
private theorem box11987_1_gram15_checked : box11987_1_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box11987_1_gram15_run box11987_1_gram15_left_eq box11987_1_gram15_right_eq box11987_1_gram16_checked box11987_1_gram17_checked

def box11987_1_gram11 : Tree 12 := .split 0 0x0 0 5 (62142239410324) box11987_1_gram12 box11987_1_gram15
private theorem box11987_1_gram11_checked : box11987_1_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_1_gram11_run box11987_1_gram11_left_eq box11987_1_gram11_right_eq box11987_1_gram12_checked box11987_1_gram15_checked

def box11987_1_gram1 : Tree 12 := .split 0 0x0 0 7 (112005162850217) box11987_1_gram2 box11987_1_gram11
private theorem box11987_1_gram1_checked : box11987_1_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_1_gram1_run box11987_1_gram1_left_eq box11987_1_gram1_right_eq box11987_1_gram2_checked box11987_1_gram11_checked

private def box11987_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram0_right.bind (run row11987Orientation.signs 5 0x70a5b085a085b0756052))).map Grid.toRows)
private def box11987_1_gram18_run0 : Option (Grid 12) := box11987_1_gram18_run0Rows.map Grid.ofRows
private theorem box11987_1_gram18_run0_eq : (box11987_1_gram0_right.bind (run row11987Orientation.signs 5 0x70a5b085a085b0756052)) = box11987_1_gram18_run0 := by decide +kernel

private theorem box11987_1_gram18_run : box11987_1_gram0_right.bind (run row11987Orientation.signs 5 0x70a5b085a085b0756052) = box11987_1_gram18_run0 :=
  box11987_1_gram18_run0_eq

private def box11987_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram18_run0 0 0 0 7 (78169664255219) false).map Grid.toRows)
private def box11987_1_gram18_left : Option (Grid 12) := box11987_1_gram18_leftRows.map Grid.ofRows
private theorem box11987_1_gram18_left_eq : splitChild? row11987Orientation.signs box11987_1_gram18_run0 0 0 0 7 (78169664255219) false = box11987_1_gram18_left := by decide +kernel

private def box11987_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram18_run0 0 0 0 7 (78169664255219) true).map Grid.toRows)
private def box11987_1_gram18_right : Option (Grid 12) := box11987_1_gram18_rightRows.map Grid.ofRows
private theorem box11987_1_gram18_right_eq : splitChild? row11987Orientation.signs box11987_1_gram18_run0 0 0 0 7 (78169664255219) true = box11987_1_gram18_right := by decide +kernel

private def box11987_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram18_left.bind (run row11987Orientation.signs 9 0x548084704310421051a4a183407181702170))).map Grid.toRows)
private def box11987_1_gram19_run0 : Option (Grid 12) := box11987_1_gram19_run0Rows.map Grid.ofRows
private theorem box11987_1_gram19_run0_eq : (box11987_1_gram18_left.bind (run row11987Orientation.signs 9 0x548084704310421051a4a183407181702170)) = box11987_1_gram19_run0 := by decide +kernel

private theorem box11987_1_gram19_run : box11987_1_gram18_left.bind (run row11987Orientation.signs 9 0x548084704310421051a4a183407181702170) = box11987_1_gram19_run0 :=
  box11987_1_gram19_run0_eq

private def box11987_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram19_run0 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box11987_1_gram19_left : Option (Grid 12) := box11987_1_gram19_leftRows.map Grid.ofRows
private theorem box11987_1_gram19_left_eq : splitChild? row11987Orientation.signs box11987_1_gram19_run0 0 0 0 5 (157065249771694) false = box11987_1_gram19_left := by decide +kernel

private def box11987_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram19_run0 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box11987_1_gram19_right : Option (Grid 12) := box11987_1_gram19_rightRows.map Grid.ofRows
private theorem box11987_1_gram19_right_eq : splitChild? row11987Orientation.signs box11987_1_gram19_run0 0 0 0 5 (157065249771694) true = box11987_1_gram19_right := by decide +kernel

private theorem box11987_1_gram20_run : box11987_1_gram19_left.bind (run row11987Orientation.signs 0 0x0) = box11987_1_gram19_left :=
  run_from_zero row11987Orientation.signs 0 box11987_1_gram19_left

private def box11987_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram19_left 0 0 0 7 (48826617501637) false).map Grid.toRows)
private def box11987_1_gram20_left : Option (Grid 12) := box11987_1_gram20_leftRows.map Grid.ofRows
private theorem box11987_1_gram20_left_eq : splitChild? row11987Orientation.signs box11987_1_gram19_left 0 0 0 7 (48826617501637) false = box11987_1_gram20_left := by decide +kernel

private def box11987_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram19_left 0 0 0 7 (48826617501637) true).map Grid.toRows)
private def box11987_1_gram20_right : Option (Grid 12) := box11987_1_gram20_rightRows.map Grid.ofRows
private theorem box11987_1_gram20_right_eq : splitChild? row11987Orientation.signs box11987_1_gram19_left 0 0 0 7 (48826617501637) true = box11987_1_gram20_right := by decide +kernel

private def box11987_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram20_left.bind (run row11987Orientation.signs 32 0x72b6b285825476424271847064702170b85042b680b560745074b054718381526052b271407176b05480b47084706470517460745074b0547183b07376b281526052b271407164702170b130b276b375517450748254b154b054718376b281525480b470847042705340512053a8b276b285b875a875b1a451745074825440715480b47084704270817021708730))).map Grid.toRows)
private def box11987_1_gram21_run0 : Option (Grid 12) := box11987_1_gram21_run0Rows.map Grid.ofRows
private theorem box11987_1_gram21_run0_eq : (box11987_1_gram20_left.bind (run row11987Orientation.signs 32 0x72b6b285825476424271847064702170b85042b680b560745074b054718381526052b271407176b05480b47084706470517460745074b0547183b07376b281526052b271407164702170b130b276b375517450748254b154b054718376b281525480b470847042705340512053a8b276b285b875a875b1a451745074825440715480b47084704270817021708730)) = box11987_1_gram21_run0 := by decide +kernel

private def box11987_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram21_run0.bind (run row11987Orientation.signs 32 0x72b6b285825476424271847064702170b85042b680b560745074b054718381526052b271407176b05480b47084706470517460745074b0547183b07376b281526052b271407164702170b130b276))).map Grid.toRows)
private def box11987_1_gram21_run32 : Option (Grid 12) := box11987_1_gram21_run32Rows.map Grid.ofRows
private theorem box11987_1_gram21_run32_eq : (box11987_1_gram21_run0.bind (run row11987Orientation.signs 32 0x72b6b285825476424271847064702170b85042b680b560745074b054718381526052b271407176b05480b47084706470517460745074b0547183b07376b281526052b271407164702170b130b276)) = box11987_1_gram21_run32 := by decide +kernel

private def box11987_1_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram21_run32.bind (run row11987Orientation.signs 7 0x72b6b28582547642427184706470))).map Grid.toRows)
private def box11987_1_gram21_run64 : Option (Grid 12) := box11987_1_gram21_run64Rows.map Grid.ofRows
private theorem box11987_1_gram21_run64_eq : (box11987_1_gram21_run32.bind (run row11987Orientation.signs 7 0x72b6b28582547642427184706470)) = box11987_1_gram21_run64 := by decide +kernel

private theorem box11987_1_gram21_run : box11987_1_gram20_left.bind (run row11987Orientation.signs 71 0x72b6b285825476424271847064702170b85042b680b560745074b054718381526052b271407176b05480b47084706470517460745074b0547183b07376b281526052b271407164702170b130b276b375517450748254b154b054718376b281525480b470847042705340512053a8b276b285b875a875b1a451745074825440715480b47084704270817021708730) = box11987_1_gram21_run64 :=
  run_from_eq row11987Orientation.signs 32 39 0x72b6b285825476424271847064702170b85042b680b560745074b054718381526052b271407176b05480b47084706470517460745074b0547183b07376b281526052b271407164702170b130b276b375517450748254b154b054718376b281525480b470847042705340512053a8b276b285b875a875b1a451745074825440715480b47084704270817021708730 box11987_1_gram21_run0_eq (run_from_eq row11987Orientation.signs 32 7 0x72b6b285825476424271847064702170b85042b680b560745074b054718381526052b271407176b05480b47084706470517460745074b0547183b07376b281526052b271407164702170b130b276 box11987_1_gram21_run32_eq (box11987_1_gram21_run64_eq))

def box11987_1_gram21 : Tree 12 := .close 71 0x72b6b285825476424271847064702170b85042b680b560745074b054718381526052b271407176b05480b47084706470517460745074b0547183b07376b281526052b271407164702170b130b276b375517450748254b154b054718376b281525480b470847042705340512053a8b276b285b875a875b1a451745074825440715480b47084704270817021708730
private theorem box11987_1_gram21_checked : box11987_1_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram21_run (by decide +kernel)

private def box11987_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram20_right.bind (run row11987Orientation.signs 19 0x647076b2b27676b2b271b276b875b1a48254b0545480b4708470607242714071217087507130))).map Grid.toRows)
private def box11987_1_gram22_run0 : Option (Grid 12) := box11987_1_gram22_run0Rows.map Grid.ofRows
private theorem box11987_1_gram22_run0_eq : (box11987_1_gram20_right.bind (run row11987Orientation.signs 19 0x647076b2b27676b2b271b276b875b1a48254b0545480b4708470607242714071217087507130)) = box11987_1_gram22_run0 := by decide +kernel

private theorem box11987_1_gram22_run : box11987_1_gram20_right.bind (run row11987Orientation.signs 19 0x647076b2b27676b2b271b276b875b1a48254b0545480b4708470607242714071217087507130) = box11987_1_gram22_run0 :=
  box11987_1_gram22_run0_eq

private def box11987_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram22_run0 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box11987_1_gram22_left : Option (Grid 12) := box11987_1_gram22_leftRows.map Grid.ofRows
private theorem box11987_1_gram22_left_eq : splitChild? row11987Orientation.signs box11987_1_gram22_run0 0 0 0 5 (133334497181351) false = box11987_1_gram22_left := by decide +kernel

private def box11987_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram22_run0 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box11987_1_gram22_right : Option (Grid 12) := box11987_1_gram22_rightRows.map Grid.ofRows
private theorem box11987_1_gram22_right_eq : splitChild? row11987Orientation.signs box11987_1_gram22_run0 0 0 0 5 (133334497181351) true = box11987_1_gram22_right := by decide +kernel

private def box11987_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram22_left.bind (run row11987Orientation.signs 5 0xb850b154b05454805120))).map Grid.toRows)
private def box11987_1_gram23_run0 : Option (Grid 12) := box11987_1_gram23_run0Rows.map Grid.ofRows
private theorem box11987_1_gram23_run0_eq : (box11987_1_gram22_left.bind (run row11987Orientation.signs 5 0xb850b154b05454805120)) = box11987_1_gram23_run0 := by decide +kernel

private theorem box11987_1_gram23_run : box11987_1_gram22_left.bind (run row11987Orientation.signs 5 0xb850b154b05454805120) = box11987_1_gram23_run0 :=
  box11987_1_gram23_run0_eq

private def box11987_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram23_run0 0 0 0 7 (63498140878428) false).map Grid.toRows)
private def box11987_1_gram23_left : Option (Grid 12) := box11987_1_gram23_leftRows.map Grid.ofRows
private theorem box11987_1_gram23_left_eq : splitChild? row11987Orientation.signs box11987_1_gram23_run0 0 0 0 7 (63498140878428) false = box11987_1_gram23_left := by decide +kernel

private def box11987_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram23_run0 0 0 0 7 (63498140878428) true).map Grid.toRows)
private def box11987_1_gram23_right : Option (Grid 12) := box11987_1_gram23_rightRows.map Grid.ofRows
private theorem box11987_1_gram23_right_eq : splitChild? row11987Orientation.signs box11987_1_gram23_run0 0 0 0 7 (63498140878428) true = box11987_1_gram23_right := by decide +kernel

private def box11987_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram23_left.bind (run row11987Orientation.signs 7 0x7430431040754071548084707130))).map Grid.toRows)
private def box11987_1_gram24_run0 : Option (Grid 12) := box11987_1_gram24_run0Rows.map Grid.ofRows
private theorem box11987_1_gram24_run0_eq : (box11987_1_gram23_left.bind (run row11987Orientation.signs 7 0x7430431040754071548084707130)) = box11987_1_gram24_run0 := by decide +kernel

private theorem box11987_1_gram24_run : box11987_1_gram23_left.bind (run row11987Orientation.signs 7 0x7430431040754071548084707130) = box11987_1_gram24_run0 :=
  box11987_1_gram24_run0_eq

def box11987_1_gram24 : Tree 12 := .close 7 0x7430431040754071548084707130
private theorem box11987_1_gram24_checked : box11987_1_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram24_run (by decide +kernel)

private def box11987_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram23_right.bind (run row11987Orientation.signs 20 0x72b6b285825476428470b850642042b6b28560748254b05476b2b27142714071b470847021707130))).map Grid.toRows)
private def box11987_1_gram25_run0 : Option (Grid 12) := box11987_1_gram25_run0Rows.map Grid.ofRows
private theorem box11987_1_gram25_run0_eq : (box11987_1_gram23_right.bind (run row11987Orientation.signs 20 0x72b6b285825476428470b850642042b6b28560748254b05476b2b27142714071b470847021707130)) = box11987_1_gram25_run0 := by decide +kernel

private theorem box11987_1_gram25_run : box11987_1_gram23_right.bind (run row11987Orientation.signs 20 0x72b6b285825476428470b850642042b6b28560748254b05476b2b27142714071b470847021707130) = box11987_1_gram25_run0 :=
  box11987_1_gram25_run0_eq

def box11987_1_gram25 : Tree 12 := .close 20 0x72b6b285825476428470b850642042b6b28560748254b05476b2b27142714071b470847021707130
private theorem box11987_1_gram25_checked : box11987_1_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box11987_1_gram25_run (by decide +kernel)

def box11987_1_gram23 : Tree 12 := .split 5 0xb850b154b05454805120 0 7 (63498140878428) box11987_1_gram24 box11987_1_gram25
private theorem box11987_1_gram23_checked : box11987_1_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box11987_1_gram23_run box11987_1_gram23_left_eq box11987_1_gram23_right_eq box11987_1_gram24_checked box11987_1_gram25_checked

private def box11987_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram22_right.bind (run row11987Orientation.signs 18 0xb08680b586946074647276b0647042b6b285b085b875b0546052b4805480b85087508450))).map Grid.toRows)
private def box11987_1_gram26_run0 : Option (Grid 12) := box11987_1_gram26_run0Rows.map Grid.ofRows
private theorem box11987_1_gram26_run0_eq : (box11987_1_gram22_right.bind (run row11987Orientation.signs 18 0xb08680b586946074647276b0647042b6b285b085b875b0546052b4805480b85087508450)) = box11987_1_gram26_run0 := by decide +kernel

private theorem box11987_1_gram26_run : box11987_1_gram22_right.bind (run row11987Orientation.signs 18 0xb08680b586946074647276b0647042b6b285b085b875b0546052b4805480b85087508450) = box11987_1_gram26_run0 :=
  box11987_1_gram26_run0_eq

def box11987_1_gram26 : Tree 12 := .close 18 0xb08680b586946074647276b0647042b6b285b085b875b0546052b4805480b85087508450
private theorem box11987_1_gram26_checked : box11987_1_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box11987_1_gram26_run (by decide +kernel)

def box11987_1_gram22 : Tree 12 := .split 19 0x647076b2b27676b2b271b276b875b1a48254b0545480b4708470607242714071217087507130 0 5 (133334497181351) box11987_1_gram23 box11987_1_gram26
private theorem box11987_1_gram22_checked : box11987_1_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box11987_1_gram22_run box11987_1_gram22_left_eq box11987_1_gram22_right_eq box11987_1_gram23_checked box11987_1_gram26_checked

def box11987_1_gram20 : Tree 12 := .split 0 0x0 0 7 (48826617501637) box11987_1_gram21 box11987_1_gram22
private theorem box11987_1_gram20_checked : box11987_1_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box11987_1_gram20_run box11987_1_gram20_left_eq box11987_1_gram20_right_eq box11987_1_gram21_checked box11987_1_gram22_checked

private def box11987_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram19_right.bind (run row11987Orientation.signs 12 0x431040a743b570a5b385a085b375b4534351548053405130))).map Grid.toRows)
private def box11987_1_gram27_run0 : Option (Grid 12) := box11987_1_gram27_run0Rows.map Grid.ofRows
private theorem box11987_1_gram27_run0_eq : (box11987_1_gram19_right.bind (run row11987Orientation.signs 12 0x431040a743b570a5b385a085b375b4534351548053405130)) = box11987_1_gram27_run0 := by decide +kernel

private theorem box11987_1_gram27_run : box11987_1_gram19_right.bind (run row11987Orientation.signs 12 0x431040a743b570a5b385a085b375b4534351548053405130) = box11987_1_gram27_run0 :=
  box11987_1_gram27_run0_eq

def box11987_1_gram27 : Tree 12 := .close 12 0x431040a743b570a5b385a085b375b4534351548053405130
private theorem box11987_1_gram27_checked : box11987_1_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box11987_1_gram27_run (by decide +kernel)

def box11987_1_gram19 : Tree 12 := .split 9 0x548084704310421051a4a183407181702170 0 5 (157065249771694) box11987_1_gram20 box11987_1_gram27
private theorem box11987_1_gram19_checked : box11987_1_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box11987_1_gram19_run box11987_1_gram19_left_eq box11987_1_gram19_right_eq box11987_1_gram20_checked box11987_1_gram27_checked

private def box11987_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram18_right.bind (run row11987Orientation.signs 8 0x42a0a250b875a0748073507240718750))).map Grid.toRows)
private def box11987_1_gram28_run0 : Option (Grid 12) := box11987_1_gram28_run0Rows.map Grid.ofRows
private theorem box11987_1_gram28_run0_eq : (box11987_1_gram18_right.bind (run row11987Orientation.signs 8 0x42a0a250b875a0748073507240718750)) = box11987_1_gram28_run0 := by decide +kernel

private theorem box11987_1_gram28_run : box11987_1_gram18_right.bind (run row11987Orientation.signs 8 0x42a0a250b875a0748073507240718750) = box11987_1_gram28_run0 :=
  box11987_1_gram28_run0_eq

private def box11987_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram28_run0 0 0 0 5 (134694013473117) false).map Grid.toRows)
private def box11987_1_gram28_left : Option (Grid 12) := box11987_1_gram28_leftRows.map Grid.ofRows
private theorem box11987_1_gram28_left_eq : splitChild? row11987Orientation.signs box11987_1_gram28_run0 0 0 0 5 (134694013473117) false = box11987_1_gram28_left := by decide +kernel

private def box11987_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram28_run0 0 0 0 5 (134694013473117) true).map Grid.toRows)
private def box11987_1_gram28_right : Option (Grid 12) := box11987_1_gram28_rightRows.map Grid.ofRows
private theorem box11987_1_gram28_right_eq : splitChild? row11987Orientation.signs box11987_1_gram28_run0 0 0 0 5 (134694013473117) true = box11987_1_gram28_right := by decide +kernel

private def box11987_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram28_left.bind (run row11987Orientation.signs 13 0xb27676b2b27676b2b285407182507130b27670a5b07582a0a250))).map Grid.toRows)
private def box11987_1_gram29_run0 : Option (Grid 12) := box11987_1_gram29_run0Rows.map Grid.ofRows
private theorem box11987_1_gram29_run0_eq : (box11987_1_gram28_left.bind (run row11987Orientation.signs 13 0xb27676b2b27676b2b285407182507130b27670a5b07582a0a250)) = box11987_1_gram29_run0 := by decide +kernel

private theorem box11987_1_gram29_run : box11987_1_gram28_left.bind (run row11987Orientation.signs 13 0xb27676b2b27676b2b285407182507130b27670a5b07582a0a250) = box11987_1_gram29_run0 :=
  box11987_1_gram29_run0_eq

private def box11987_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram29_run0 0 0 0 7 (96733218903217) false).map Grid.toRows)
private def box11987_1_gram29_left : Option (Grid 12) := box11987_1_gram29_leftRows.map Grid.ofRows
private theorem box11987_1_gram29_left_eq : splitChild? row11987Orientation.signs box11987_1_gram29_run0 0 0 0 7 (96733218903217) false = box11987_1_gram29_left := by decide +kernel

private def box11987_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_1_gram29_run0 0 0 0 7 (96733218903217) true).map Grid.toRows)
private def box11987_1_gram29_right : Option (Grid 12) := box11987_1_gram29_rightRows.map Grid.ofRows
private theorem box11987_1_gram29_right_eq : splitChild? row11987Orientation.signs box11987_1_gram29_run0 0 0 0 7 (96733218903217) true = box11987_1_gram29_right := by decide +kernel

private def box11987_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram29_left.bind (run row11987Orientation.signs 32 0x60b5b085b8658694b0626042403186b0847043706520642060b842b6b28586946074b05476b2403154a0b4708470647043708450825074304310a0746074807342714071647021707130))).map Grid.toRows)
private def box11987_1_gram30_run0 : Option (Grid 12) := box11987_1_gram30_run0Rows.map Grid.ofRows
private theorem box11987_1_gram30_run0_eq : (box11987_1_gram29_left.bind (run row11987Orientation.signs 32 0x60b5b085b8658694b0626042403186b0847043706520642060b842b6b28586946074b05476b2403154a0b4708470647043708450825074304310a0746074807342714071647021707130)) = box11987_1_gram30_run0 := by decide +kernel

private def box11987_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram30_run0.bind (run row11987Orientation.signs 5 0x60b5b085b8658694b062))).map Grid.toRows)
private def box11987_1_gram30_run32 : Option (Grid 12) := box11987_1_gram30_run32Rows.map Grid.ofRows
private theorem box11987_1_gram30_run32_eq : (box11987_1_gram30_run0.bind (run row11987Orientation.signs 5 0x60b5b085b8658694b062)) = box11987_1_gram30_run32 := by decide +kernel

private theorem box11987_1_gram30_run : box11987_1_gram29_left.bind (run row11987Orientation.signs 37 0x60b5b085b8658694b0626042403186b0847043706520642060b842b6b28586946074b05476b2403154a0b4708470647043708450825074304310a0746074807342714071647021707130) = box11987_1_gram30_run32 :=
  run_from_eq row11987Orientation.signs 32 5 0x60b5b085b8658694b0626042403186b0847043706520642060b842b6b28586946074b05476b2403154a0b4708470647043708450825074304310a0746074807342714071647021707130 box11987_1_gram30_run0_eq (box11987_1_gram30_run32_eq)

def box11987_1_gram30 : Tree 12 := .close 37 0x60b5b085b8658694b0626042403186b0847043706520642060b842b6b28586946074b05476b2403154a0b4708470647043708450825074304310a0746074807342714071647021707130
private theorem box11987_1_gram30_checked : box11987_1_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box11987_1_gram30_run (by decide +kernel)

private def box11987_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram29_right.bind (run row11987Orientation.signs 31 0xb36263426432427163b043a032a0a250215071305130431050b863b7a0b7a387538772b642b670b5b285b875a875b375b075b4706470b370537051708750))).map Grid.toRows)
private def box11987_1_gram31_run0 : Option (Grid 12) := box11987_1_gram31_run0Rows.map Grid.ofRows
private theorem box11987_1_gram31_run0_eq : (box11987_1_gram29_right.bind (run row11987Orientation.signs 31 0xb36263426432427163b043a032a0a250215071305130431050b863b7a0b7a387538772b642b670b5b285b875a875b375b075b4706470b370537051708750)) = box11987_1_gram31_run0 := by decide +kernel

private theorem box11987_1_gram31_run : box11987_1_gram29_right.bind (run row11987Orientation.signs 31 0xb36263426432427163b043a032a0a250215071305130431050b863b7a0b7a387538772b642b670b5b285b875a875b375b075b4706470b370537051708750) = box11987_1_gram31_run0 :=
  box11987_1_gram31_run0_eq

def box11987_1_gram31 : Tree 12 := .close 31 0xb36263426432427163b043a032a0a250215071305130431050b863b7a0b7a387538772b642b670b5b285b875a875b375b075b4706470b370537051708750
private theorem box11987_1_gram31_checked : box11987_1_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box11987_1_gram31_run (by decide +kernel)

def box11987_1_gram29 : Tree 12 := .split 13 0xb27676b2b27676b2b285407182507130b27670a5b07582a0a250 0 7 (96733218903217) box11987_1_gram30 box11987_1_gram31
private theorem box11987_1_gram29_checked : box11987_1_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box11987_1_gram29_run box11987_1_gram29_left_eq box11987_1_gram29_right_eq box11987_1_gram30_checked box11987_1_gram31_checked

private def box11987_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_1_gram28_right.bind (run row11987Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11987_1_gram32_run0 : Option (Grid 12) := box11987_1_gram32_run0Rows.map Grid.ofRows
private theorem box11987_1_gram32_run0_eq : (box11987_1_gram28_right.bind (run row11987Orientation.signs 1 0x7150)) = box11987_1_gram32_run0 := by decide +kernel

private theorem box11987_1_gram32_run : box11987_1_gram28_right.bind (run row11987Orientation.signs 1 0x7150) = box11987_1_gram32_run0 :=
  box11987_1_gram32_run0_eq

def box11987_1_gram32 : Tree 12 := .close 1 0x7150
private theorem box11987_1_gram32_checked : box11987_1_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box11987_1_gram32_run (by decide +kernel)

def box11987_1_gram28 : Tree 12 := .split 8 0x42a0a250b875a0748073507240718750 0 5 (134694013473117) box11987_1_gram29 box11987_1_gram32
private theorem box11987_1_gram28_checked : box11987_1_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box11987_1_gram28_run box11987_1_gram28_left_eq box11987_1_gram28_right_eq box11987_1_gram29_checked box11987_1_gram32_checked

def box11987_1_gram18 : Tree 12 := .split 5 0x70a5b085a085b0756052 0 7 (78169664255219) box11987_1_gram19 box11987_1_gram28
private theorem box11987_1_gram18_checked : box11987_1_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11987_1_gram18_run box11987_1_gram18_left_eq box11987_1_gram18_right_eq box11987_1_gram19_checked box11987_1_gram28_checked

def box11987_1_gram0 : Tree 12 := .split 4 0x213053a8b8a54031 0 5 (109603744591009) box11987_1_gram1 box11987_1_gram18
private theorem box11987_1_gram0_checked : box11987_1_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_1_start = true :=
  Tree.checkToFrom_split_eq box11987_1_gram0_run box11987_1_gram0_left_eq box11987_1_gram0_right_eq box11987_1_gram1_checked box11987_1_gram18_checked

def box11987_1 : CoherenceTree 12 := .box box11987_1_gram0

theorem box11987_1_checked : box11987_1.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11987_1_gram0)
    box11987_1_start_eq box11987_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
