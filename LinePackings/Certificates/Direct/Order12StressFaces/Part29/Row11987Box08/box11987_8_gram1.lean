module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box08.Bounds

/-! # Gram checks for row 11987 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11987_8_gram1_run : box11987_8_gram0_left.bind (run row11987Orientation.signs 0 0x0) = box11987_8_gram0_left :=
  run_from_zero row11987Orientation.signs 0 box11987_8_gram0_left

private def box11987_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram0_left 0 0 0 7 (116715730778671) false).map Grid.toRows)
private def box11987_8_gram1_left : Option (Grid 12) := box11987_8_gram1_leftRows.map Grid.ofRows
private theorem box11987_8_gram1_left_eq : splitChild? row11987Orientation.signs box11987_8_gram0_left 0 0 0 7 (116715730778671) false = box11987_8_gram1_left := by decide +kernel

private def box11987_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram0_left 0 0 0 7 (116715730778671) true).map Grid.toRows)
private def box11987_8_gram1_right : Option (Grid 12) := box11987_8_gram1_rightRows.map Grid.ofRows
private theorem box11987_8_gram1_right_eq : splitChild? row11987Orientation.signs box11987_8_gram0_left 0 0 0 7 (116715730778671) true = box11987_8_gram1_right := by decide +kernel

private def box11987_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram1_left.bind (run row11987Orientation.signs 1 0x4071))).map Grid.toRows)
private def box11987_8_gram2_run0 : Option (Grid 12) := box11987_8_gram2_run0Rows.map Grid.ofRows
private theorem box11987_8_gram2_run0_eq : (box11987_8_gram1_left.bind (run row11987Orientation.signs 1 0x4071)) = box11987_8_gram2_run0 := by decide +kernel

private theorem box11987_8_gram2_run : box11987_8_gram1_left.bind (run row11987Orientation.signs 1 0x4071) = box11987_8_gram2_run0 :=
  box11987_8_gram2_run0_eq

private def box11987_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram2_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11987_8_gram2_left : Option (Grid 12) := box11987_8_gram2_leftRows.map Grid.ofRows
private theorem box11987_8_gram2_left_eq : splitChild? row11987Orientation.signs box11987_8_gram2_run0 0 0 0 5 (67768221606021) false = box11987_8_gram2_left := by decide +kernel

private def box11987_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram2_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11987_8_gram2_right : Option (Grid 12) := box11987_8_gram2_rightRows.map Grid.ofRows
private theorem box11987_8_gram2_right_eq : splitChild? row11987Orientation.signs box11987_8_gram2_run0 0 0 0 5 (67768221606021) true = box11987_8_gram2_right := by decide +kernel

private def box11987_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram2_left.bind (run row11987Orientation.signs 1 0xb052))).map Grid.toRows)
private def box11987_8_gram3_run0 : Option (Grid 12) := box11987_8_gram3_run0Rows.map Grid.ofRows
private theorem box11987_8_gram3_run0_eq : (box11987_8_gram2_left.bind (run row11987Orientation.signs 1 0xb052)) = box11987_8_gram3_run0 := by decide +kernel

private theorem box11987_8_gram3_run : box11987_8_gram2_left.bind (run row11987Orientation.signs 1 0xb052) = box11987_8_gram3_run0 :=
  box11987_8_gram3_run0_eq

private def box11987_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram3_run0 0 0 0 7 (71634985188296) false).map Grid.toRows)
private def box11987_8_gram3_left : Option (Grid 12) := box11987_8_gram3_leftRows.map Grid.ofRows
private theorem box11987_8_gram3_left_eq : splitChild? row11987Orientation.signs box11987_8_gram3_run0 0 0 0 7 (71634985188296) false = box11987_8_gram3_left := by decide +kernel

private def box11987_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram3_run0 0 0 0 7 (71634985188296) true).map Grid.toRows)
private def box11987_8_gram3_right : Option (Grid 12) := box11987_8_gram3_rightRows.map Grid.ofRows
private theorem box11987_8_gram3_right_eq : splitChild? row11987Orientation.signs box11987_8_gram3_run0 0 0 0 7 (71634985188296) true = box11987_8_gram3_right := by decide +kernel

private def box11987_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_8_gram4_run0 : Option (Grid 12) := box11987_8_gram4_run0Rows.map Grid.ofRows
private theorem box11987_8_gram4_run0_eq : (box11987_8_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_8_gram4_run0 := by decide +kernel

private theorem box11987_8_gram4_run : box11987_8_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_8_gram4_run0 :=
  box11987_8_gram4_run0_eq

def box11987_8_gram4 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_8_gram4_checked : box11987_8_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram4_run (by decide +kernel)

private def box11987_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram3_right.bind (run row11987Orientation.signs 8 0x54bab450a0b7b0545480847040717130))).map Grid.toRows)
private def box11987_8_gram5_run0 : Option (Grid 12) := box11987_8_gram5_run0Rows.map Grid.ofRows
private theorem box11987_8_gram5_run0_eq : (box11987_8_gram3_right.bind (run row11987Orientation.signs 8 0x54bab450a0b7b0545480847040717130)) = box11987_8_gram5_run0 := by decide +kernel

private theorem box11987_8_gram5_run : box11987_8_gram3_right.bind (run row11987Orientation.signs 8 0x54bab450a0b7b0545480847040717130) = box11987_8_gram5_run0 :=
  box11987_8_gram5_run0_eq

private def box11987_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram5_run0 0 0 0 7 (94175357983483) false).map Grid.toRows)
private def box11987_8_gram5_left : Option (Grid 12) := box11987_8_gram5_leftRows.map Grid.ofRows
private theorem box11987_8_gram5_left_eq : splitChild? row11987Orientation.signs box11987_8_gram5_run0 0 0 0 7 (94175357983483) false = box11987_8_gram5_left := by decide +kernel

private def box11987_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram5_run0 0 0 0 7 (94175357983483) true).map Grid.toRows)
private def box11987_8_gram5_right : Option (Grid 12) := box11987_8_gram5_rightRows.map Grid.ofRows
private theorem box11987_8_gram5_right_eq : splitChild? row11987Orientation.signs box11987_8_gram5_run0 0 0 0 7 (94175357983483) true = box11987_8_gram5_right := by decide +kernel

private def box11987_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram5_left.bind (run row11987Orientation.signs 1 0x7450))).map Grid.toRows)
private def box11987_8_gram6_run0 : Option (Grid 12) := box11987_8_gram6_run0Rows.map Grid.ofRows
private theorem box11987_8_gram6_run0_eq : (box11987_8_gram5_left.bind (run row11987Orientation.signs 1 0x7450)) = box11987_8_gram6_run0 := by decide +kernel

private theorem box11987_8_gram6_run : box11987_8_gram5_left.bind (run row11987Orientation.signs 1 0x7450) = box11987_8_gram6_run0 :=
  box11987_8_gram6_run0_eq

def box11987_8_gram6 : Tree 12 := .close 1 0x7450
private theorem box11987_8_gram6_checked : box11987_8_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram6_run (by decide +kernel)

private def box11987_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram5_right.bind (run row11987Orientation.signs 6 0x54a05470a075a07440717130))).map Grid.toRows)
private def box11987_8_gram7_run0 : Option (Grid 12) := box11987_8_gram7_run0Rows.map Grid.ofRows
private theorem box11987_8_gram7_run0_eq : (box11987_8_gram5_right.bind (run row11987Orientation.signs 6 0x54a05470a075a07440717130)) = box11987_8_gram7_run0 := by decide +kernel

private theorem box11987_8_gram7_run : box11987_8_gram5_right.bind (run row11987Orientation.signs 6 0x54a05470a075a07440717130) = box11987_8_gram7_run0 :=
  box11987_8_gram7_run0_eq

def box11987_8_gram7 : Tree 12 := .close 6 0x54a05470a075a07440717130
private theorem box11987_8_gram7_checked : box11987_8_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram7_run (by decide +kernel)

def box11987_8_gram5 : Tree 12 := .split 8 0x54bab450a0b7b0545480847040717130 0 7 (94175357983483) box11987_8_gram6 box11987_8_gram7
private theorem box11987_8_gram5_checked : box11987_8_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram5_run box11987_8_gram5_left_eq box11987_8_gram5_right_eq box11987_8_gram6_checked box11987_8_gram7_checked

def box11987_8_gram3 : Tree 12 := .split 1 0xb052 0 7 (71634985188296) box11987_8_gram4 box11987_8_gram5
private theorem box11987_8_gram3_checked : box11987_8_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram3_run box11987_8_gram3_left_eq box11987_8_gram3_right_eq box11987_8_gram4_checked box11987_8_gram5_checked

private def box11987_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075))).map Grid.toRows)
private def box11987_8_gram8_run0 : Option (Grid 12) := box11987_8_gram8_run0Rows.map Grid.ofRows
private theorem box11987_8_gram8_run0_eq : (box11987_8_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075)) = box11987_8_gram8_run0 := by decide +kernel

private theorem box11987_8_gram8_run : box11987_8_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075) = box11987_8_gram8_run0 :=
  box11987_8_gram8_run0_eq

private def box11987_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram8_run0 0 0 0 7 (71634985188296) false).map Grid.toRows)
private def box11987_8_gram8_left : Option (Grid 12) := box11987_8_gram8_leftRows.map Grid.ofRows
private theorem box11987_8_gram8_left_eq : splitChild? row11987Orientation.signs box11987_8_gram8_run0 0 0 0 7 (71634985188296) false = box11987_8_gram8_left := by decide +kernel

private def box11987_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram8_run0 0 0 0 7 (71634985188296) true).map Grid.toRows)
private def box11987_8_gram8_right : Option (Grid 12) := box11987_8_gram8_rightRows.map Grid.ofRows
private theorem box11987_8_gram8_right_eq : splitChild? row11987Orientation.signs box11987_8_gram8_run0 0 0 0 7 (71634985188296) true = box11987_8_gram8_right := by decide +kernel

private def box11987_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram8_left.bind (run row11987Orientation.signs 6 0x847042704210407121708730))).map Grid.toRows)
private def box11987_8_gram9_run0 : Option (Grid 12) := box11987_8_gram9_run0Rows.map Grid.ofRows
private theorem box11987_8_gram9_run0_eq : (box11987_8_gram8_left.bind (run row11987Orientation.signs 6 0x847042704210407121708730)) = box11987_8_gram9_run0 := by decide +kernel

private theorem box11987_8_gram9_run : box11987_8_gram8_left.bind (run row11987Orientation.signs 6 0x847042704210407121708730) = box11987_8_gram9_run0 :=
  box11987_8_gram9_run0_eq

private def box11987_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram9_run0 0 0 0 5 (90536815209986) false).map Grid.toRows)
private def box11987_8_gram9_left : Option (Grid 12) := box11987_8_gram9_leftRows.map Grid.ofRows
private theorem box11987_8_gram9_left_eq : splitChild? row11987Orientation.signs box11987_8_gram9_run0 0 0 0 5 (90536815209986) false = box11987_8_gram9_left := by decide +kernel

private def box11987_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram9_run0 0 0 0 5 (90536815209986) true).map Grid.toRows)
private def box11987_8_gram9_right : Option (Grid 12) := box11987_8_gram9_rightRows.map Grid.ofRows
private theorem box11987_8_gram9_right_eq : splitChild? row11987Orientation.signs box11987_8_gram9_run0 0 0 0 5 (90536815209986) true = box11987_8_gram9_right := by decide +kernel

private def box11987_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram9_left.bind (run row11987Orientation.signs 2 0x74505420))).map Grid.toRows)
private def box11987_8_gram10_run0 : Option (Grid 12) := box11987_8_gram10_run0Rows.map Grid.ofRows
private theorem box11987_8_gram10_run0_eq : (box11987_8_gram9_left.bind (run row11987Orientation.signs 2 0x74505420)) = box11987_8_gram10_run0 := by decide +kernel

private theorem box11987_8_gram10_run : box11987_8_gram9_left.bind (run row11987Orientation.signs 2 0x74505420) = box11987_8_gram10_run0 :=
  box11987_8_gram10_run0_eq

def box11987_8_gram10 : Tree 12 := .close 2 0x74505420
private theorem box11987_8_gram10_checked : box11987_8_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram10_run (by decide +kernel)

private def box11987_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram9_right.bind (run row11987Orientation.signs 18 0x3041437070b5b0754075b05454a0b450a0b5b0a540a5a075b054a0b5b4a5a085b0545480))).map Grid.toRows)
private def box11987_8_gram11_run0 : Option (Grid 12) := box11987_8_gram11_run0Rows.map Grid.ofRows
private theorem box11987_8_gram11_run0_eq : (box11987_8_gram9_right.bind (run row11987Orientation.signs 18 0x3041437070b5b0754075b05454a0b450a0b5b0a540a5a075b054a0b5b4a5a085b0545480)) = box11987_8_gram11_run0 := by decide +kernel

private theorem box11987_8_gram11_run : box11987_8_gram9_right.bind (run row11987Orientation.signs 18 0x3041437070b5b0754075b05454a0b450a0b5b0a540a5a075b054a0b5b4a5a085b0545480) = box11987_8_gram11_run0 :=
  box11987_8_gram11_run0_eq

def box11987_8_gram11 : Tree 12 := .close 18 0x3041437070b5b0754075b05454a0b450a0b5b0a540a5a075b054a0b5b4a5a085b0545480
private theorem box11987_8_gram11_checked : box11987_8_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram11_run (by decide +kernel)

def box11987_8_gram9 : Tree 12 := .split 6 0x847042704210407121708730 0 5 (90536815209986) box11987_8_gram10 box11987_8_gram11
private theorem box11987_8_gram9_checked : box11987_8_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram9_run box11987_8_gram9_left_eq box11987_8_gram9_right_eq box11987_8_gram10_checked box11987_8_gram11_checked

private def box11987_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram8_right.bind (run row11987Orientation.signs 3 0x421040712170))).map Grid.toRows)
private def box11987_8_gram12_run0 : Option (Grid 12) := box11987_8_gram12_run0Rows.map Grid.ofRows
private theorem box11987_8_gram12_run0_eq : (box11987_8_gram8_right.bind (run row11987Orientation.signs 3 0x421040712170)) = box11987_8_gram12_run0 := by decide +kernel

private theorem box11987_8_gram12_run : box11987_8_gram8_right.bind (run row11987Orientation.signs 3 0x421040712170) = box11987_8_gram12_run0 :=
  box11987_8_gram12_run0_eq

private def box11987_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram12_run0 0 0 0 5 (90536815209986) false).map Grid.toRows)
private def box11987_8_gram12_left : Option (Grid 12) := box11987_8_gram12_leftRows.map Grid.ofRows
private theorem box11987_8_gram12_left_eq : splitChild? row11987Orientation.signs box11987_8_gram12_run0 0 0 0 5 (90536815209986) false = box11987_8_gram12_left := by decide +kernel

private def box11987_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram12_run0 0 0 0 5 (90536815209986) true).map Grid.toRows)
private def box11987_8_gram12_right : Option (Grid 12) := box11987_8_gram12_rightRows.map Grid.ofRows
private theorem box11987_8_gram12_right_eq : splitChild? row11987Orientation.signs box11987_8_gram12_run0 0 0 0 5 (90536815209986) true = box11987_8_gram12_right := by decide +kernel

private theorem box11987_8_gram13_run : box11987_8_gram12_left.bind (run row11987Orientation.signs 0 0x0) = box11987_8_gram12_left :=
  run_from_zero row11987Orientation.signs 0 box11987_8_gram12_left

private def box11987_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram12_left 0 0 0 7 (94175357983483) false).map Grid.toRows)
private def box11987_8_gram13_left : Option (Grid 12) := box11987_8_gram13_leftRows.map Grid.ofRows
private theorem box11987_8_gram13_left_eq : splitChild? row11987Orientation.signs box11987_8_gram12_left 0 0 0 7 (94175357983483) false = box11987_8_gram13_left := by decide +kernel

private def box11987_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram12_left 0 0 0 7 (94175357983483) true).map Grid.toRows)
private def box11987_8_gram13_right : Option (Grid 12) := box11987_8_gram13_rightRows.map Grid.ofRows
private theorem box11987_8_gram13_right_eq : splitChild? row11987Orientation.signs box11987_8_gram12_left 0 0 0 7 (94175357983483) true = box11987_8_gram13_right := by decide +kernel

private def box11987_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram13_left.bind (run row11987Orientation.signs 11 0x547074505420741040a5a075a0744271407121707130))).map Grid.toRows)
private def box11987_8_gram14_run0 : Option (Grid 12) := box11987_8_gram14_run0Rows.map Grid.ofRows
private theorem box11987_8_gram14_run0_eq : (box11987_8_gram13_left.bind (run row11987Orientation.signs 11 0x547074505420741040a5a075a0744271407121707130)) = box11987_8_gram14_run0 := by decide +kernel

private theorem box11987_8_gram14_run : box11987_8_gram13_left.bind (run row11987Orientation.signs 11 0x547074505420741040a5a075a0744271407121707130) = box11987_8_gram14_run0 :=
  box11987_8_gram14_run0_eq

def box11987_8_gram14 : Tree 12 := .close 11 0x547074505420741040a5a075a0744271407121707130
private theorem box11987_8_gram14_checked : box11987_8_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram14_run (by decide +kernel)

private def box11987_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram13_right.bind (run row11987Orientation.signs 13 0x2130321021302150517454a04310a07460724071327051707130))).map Grid.toRows)
private def box11987_8_gram15_run0 : Option (Grid 12) := box11987_8_gram15_run0Rows.map Grid.ofRows
private theorem box11987_8_gram15_run0_eq : (box11987_8_gram13_right.bind (run row11987Orientation.signs 13 0x2130321021302150517454a04310a07460724071327051707130)) = box11987_8_gram15_run0 := by decide +kernel

private theorem box11987_8_gram15_run : box11987_8_gram13_right.bind (run row11987Orientation.signs 13 0x2130321021302150517454a04310a07460724071327051707130) = box11987_8_gram15_run0 :=
  box11987_8_gram15_run0_eq

private def box11987_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram15_run0 0 0 0 5 (79152518408003) false).map Grid.toRows)
private def box11987_8_gram15_left : Option (Grid 12) := box11987_8_gram15_leftRows.map Grid.ofRows
private theorem box11987_8_gram15_left_eq : splitChild? row11987Orientation.signs box11987_8_gram15_run0 0 0 0 5 (79152518408003) false = box11987_8_gram15_left := by decide +kernel

private def box11987_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram15_run0 0 0 0 5 (79152518408003) true).map Grid.toRows)
private def box11987_8_gram15_right : Option (Grid 12) := box11987_8_gram15_rightRows.map Grid.ofRows
private theorem box11987_8_gram15_right_eq : splitChild? row11987Orientation.signs box11987_8_gram15_run0 0 0 0 5 (79152518408003) true = box11987_8_gram15_right := by decide +kernel

private def box11987_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram15_left.bind (run row11987Orientation.signs 32 0x746276b1427174507250b1506150713021306120321051746074b154705460b2647276b17251405154a05170b4507450b250b1502150713021306420612051203210b276a0b5b0755174b154b054705476b26172427154a0b450b250b150215021303210b276a0b5b0a5a0755174b05454a0b450425021505120))).map Grid.toRows)
private def box11987_8_gram16_run0 : Option (Grid 12) := box11987_8_gram16_run0Rows.map Grid.ofRows
private theorem box11987_8_gram16_run0_eq : (box11987_8_gram15_left.bind (run row11987Orientation.signs 32 0x746276b1427174507250b1506150713021306120321051746074b154705460b2647276b17251405154a05170b4507450b250b1502150713021306420612051203210b276a0b5b0755174b154b054705476b26172427154a0b450b250b150215021303210b276a0b5b0a5a0755174b05454a0b450425021505120)) = box11987_8_gram16_run0 := by decide +kernel

private def box11987_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram16_run0.bind (run row11987Orientation.signs 29 0x746276b1427174507250b1506150713021306120321051746074b154705460b2647276b17251405154a05170b4507450b250b150215071302130))).map Grid.toRows)
private def box11987_8_gram16_run32 : Option (Grid 12) := box11987_8_gram16_run32Rows.map Grid.ofRows
private theorem box11987_8_gram16_run32_eq : (box11987_8_gram16_run0.bind (run row11987Orientation.signs 29 0x746276b1427174507250b1506150713021306120321051746074b154705460b2647276b17251405154a05170b4507450b250b150215071302130)) = box11987_8_gram16_run32 := by decide +kernel

private theorem box11987_8_gram16_run : box11987_8_gram15_left.bind (run row11987Orientation.signs 61 0x746276b1427174507250b1506150713021306120321051746074b154705460b2647276b17251405154a05170b4507450b250b1502150713021306420612051203210b276a0b5b0755174b154b054705476b26172427154a0b450b250b150215021303210b276a0b5b0a5a0755174b05454a0b450425021505120) = box11987_8_gram16_run32 :=
  run_from_eq row11987Orientation.signs 32 29 0x746276b1427174507250b1506150713021306120321051746074b154705460b2647276b17251405154a05170b4507450b250b1502150713021306420612051203210b276a0b5b0755174b154b054705476b26172427154a0b450b250b150215021303210b276a0b5b0a5a0755174b05454a0b450425021505120 box11987_8_gram16_run0_eq (box11987_8_gram16_run32_eq)

def box11987_8_gram16 : Tree 12 := .close 61 0x746276b1427174507250b1506150713021306120321051746074b154705460b2647276b17251405154a05170b4507450b250b1502150713021306420612051203210b276a0b5b0755174b154b054705476b26172427154a0b450b250b150215021303210b276a0b5b0a5a0755174b05454a0b450425021505120
private theorem box11987_8_gram16_checked : box11987_8_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram16_run (by decide +kernel)

private def box11987_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram15_right.bind (run row11987Orientation.signs 24 0x5120b27676b221303210b27676b2b276b285b850215072855174b05454a0b4508250b085a08582a380738750a2504250))).map Grid.toRows)
private def box11987_8_gram17_run0 : Option (Grid 12) := box11987_8_gram17_run0Rows.map Grid.ofRows
private theorem box11987_8_gram17_run0_eq : (box11987_8_gram15_right.bind (run row11987Orientation.signs 24 0x5120b27676b221303210b27676b2b276b285b850215072855174b05454a0b4508250b085a08582a380738750a2504250)) = box11987_8_gram17_run0 := by decide +kernel

private theorem box11987_8_gram17_run : box11987_8_gram15_right.bind (run row11987Orientation.signs 24 0x5120b27676b221303210b27676b2b276b285b850215072855174b05454a0b4508250b085a08582a380738750a2504250) = box11987_8_gram17_run0 :=
  box11987_8_gram17_run0_eq

private def box11987_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram17_run0 0 0 0 7 (105445544381077) false).map Grid.toRows)
private def box11987_8_gram17_left : Option (Grid 12) := box11987_8_gram17_leftRows.map Grid.ofRows
private theorem box11987_8_gram17_left_eq : splitChild? row11987Orientation.signs box11987_8_gram17_run0 0 0 0 7 (105445544381077) false = box11987_8_gram17_left := by decide +kernel

private def box11987_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram17_run0 0 0 0 7 (105445544381077) true).map Grid.toRows)
private def box11987_8_gram17_right : Option (Grid 12) := box11987_8_gram17_rightRows.map Grid.ofRows
private theorem box11987_8_gram17_right_eq : splitChild? row11987Orientation.signs box11987_8_gram17_run0 0 0 0 7 (105445544381077) true = box11987_8_gram17_right := by decide +kernel

private def box11987_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram17_left.bind (run row11987Orientation.signs 32 0x5042427140515470725021507130542042b6b27651745074705476b254714071b45174515470b17051707450b250b130642054205120b276b175b0755174b05476b2b07242714071b470217072507130))).map Grid.toRows)
private def box11987_8_gram18_run0 : Option (Grid 12) := box11987_8_gram18_run0Rows.map Grid.ofRows
private theorem box11987_8_gram18_run0_eq : (box11987_8_gram17_left.bind (run row11987Orientation.signs 32 0x5042427140515470725021507130542042b6b27651745074705476b254714071b45174515470b17051707450b250b130642054205120b276b175b0755174b05476b2b07242714071b470217072507130)) = box11987_8_gram18_run0 := by decide +kernel

private def box11987_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram18_run0.bind (run row11987Orientation.signs 8 0x50424271405154707250215071305420))).map Grid.toRows)
private def box11987_8_gram18_run32 : Option (Grid 12) := box11987_8_gram18_run32Rows.map Grid.ofRows
private theorem box11987_8_gram18_run32_eq : (box11987_8_gram18_run0.bind (run row11987Orientation.signs 8 0x50424271405154707250215071305420)) = box11987_8_gram18_run32 := by decide +kernel

private theorem box11987_8_gram18_run : box11987_8_gram17_left.bind (run row11987Orientation.signs 40 0x5042427140515470725021507130542042b6b27651745074705476b254714071b45174515470b17051707450b250b130642054205120b276b175b0755174b05476b2b07242714071b470217072507130) = box11987_8_gram18_run32 :=
  run_from_eq row11987Orientation.signs 32 8 0x5042427140515470725021507130542042b6b27651745074705476b254714071b45174515470b17051707450b250b130642054205120b276b175b0755174b05476b2b07242714071b470217072507130 box11987_8_gram18_run0_eq (box11987_8_gram18_run32_eq)

def box11987_8_gram18 : Tree 12 := .close 40 0x5042427140515470725021507130542042b6b27651745074705476b254714071b45174515470b17051707450b250b130642054205120b276b175b0755174b05476b2b07242714071b470217072507130
private theorem box11987_8_gram18_checked : box11987_8_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram18_run (by decide +kernel)

private def box11987_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram17_right.bind (run row11987Orientation.signs 32 0xb296b985b28592439582b96295804370b8504250431054bab4a7b27693849084b054924376b242719041403184a04370845074304310321054bab4a793849184a074403184a043708450825081507430213043103210a0758073403143702170875072307130))).map Grid.toRows)
private def box11987_8_gram19_run0 : Option (Grid 12) := box11987_8_gram19_run0Rows.map Grid.ofRows
private theorem box11987_8_gram19_run0_eq : (box11987_8_gram17_right.bind (run row11987Orientation.signs 32 0xb296b985b28592439582b96295804370b8504250431054bab4a7b27693849084b054924376b242719041403184a04370845074304310321054bab4a793849184a074403184a043708450825081507430213043103210a0758073403143702170875072307130)) = box11987_8_gram19_run0 := by decide +kernel

private def box11987_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram19_run0.bind (run row11987Orientation.signs 19 0xb296b985b28592439582b96295804370b8504250431054bab4a7b27693849084b054924376b2))).map Grid.toRows)
private def box11987_8_gram19_run32 : Option (Grid 12) := box11987_8_gram19_run32Rows.map Grid.ofRows
private theorem box11987_8_gram19_run32_eq : (box11987_8_gram19_run0.bind (run row11987Orientation.signs 19 0xb296b985b28592439582b96295804370b8504250431054bab4a7b27693849084b054924376b2)) = box11987_8_gram19_run32 := by decide +kernel

private theorem box11987_8_gram19_run : box11987_8_gram17_right.bind (run row11987Orientation.signs 51 0xb296b985b28592439582b96295804370b8504250431054bab4a7b27693849084b054924376b242719041403184a04370845074304310321054bab4a793849184a074403184a043708450825081507430213043103210a0758073403143702170875072307130) = box11987_8_gram19_run32 :=
  run_from_eq row11987Orientation.signs 32 19 0xb296b985b28592439582b96295804370b8504250431054bab4a7b27693849084b054924376b242719041403184a04370845074304310321054bab4a793849184a074403184a043708450825081507430213043103210a0758073403143702170875072307130 box11987_8_gram19_run0_eq (box11987_8_gram19_run32_eq)

def box11987_8_gram19 : Tree 12 := .close 51 0xb296b985b28592439582b96295804370b8504250431054bab4a7b27693849084b054924376b242719041403184a04370845074304310321054bab4a793849184a074403184a043708450825081507430213043103210a0758073403143702170875072307130
private theorem box11987_8_gram19_checked : box11987_8_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram19_run (by decide +kernel)

def box11987_8_gram17 : Tree 12 := .split 24 0x5120b27676b221303210b27676b2b276b285b850215072855174b05454a0b4508250b085a08582a380738750a2504250 0 7 (105445544381077) box11987_8_gram18 box11987_8_gram19
private theorem box11987_8_gram17_checked : box11987_8_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram17_run box11987_8_gram17_left_eq box11987_8_gram17_right_eq box11987_8_gram18_checked box11987_8_gram19_checked

def box11987_8_gram15 : Tree 12 := .split 13 0x2130321021302150517454a04310a07460724071327051707130 0 5 (79152518408003) box11987_8_gram16 box11987_8_gram17
private theorem box11987_8_gram15_checked : box11987_8_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram15_run box11987_8_gram15_left_eq box11987_8_gram15_right_eq box11987_8_gram16_checked box11987_8_gram17_checked

def box11987_8_gram13 : Tree 12 := .split 0 0x0 0 7 (94175357983483) box11987_8_gram14 box11987_8_gram15
private theorem box11987_8_gram13_checked : box11987_8_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram13_run box11987_8_gram13_left_eq box11987_8_gram13_right_eq box11987_8_gram14_checked box11987_8_gram15_checked

private def box11987_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram12_right.bind (run row11987Orientation.signs 3 0xb085a0858750))).map Grid.toRows)
private def box11987_8_gram20_run0 : Option (Grid 12) := box11987_8_gram20_run0Rows.map Grid.ofRows
private theorem box11987_8_gram20_run0_eq : (box11987_8_gram12_right.bind (run row11987Orientation.signs 3 0xb085a0858750)) = box11987_8_gram20_run0 := by decide +kernel

private theorem box11987_8_gram20_run : box11987_8_gram12_right.bind (run row11987Orientation.signs 3 0xb085a0858750) = box11987_8_gram20_run0 :=
  box11987_8_gram20_run0_eq

private def box11987_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram20_run0 0 0 0 7 (94175357983483) false).map Grid.toRows)
private def box11987_8_gram20_left : Option (Grid 12) := box11987_8_gram20_leftRows.map Grid.ofRows
private theorem box11987_8_gram20_left_eq : splitChild? row11987Orientation.signs box11987_8_gram20_run0 0 0 0 7 (94175357983483) false = box11987_8_gram20_left := by decide +kernel

private def box11987_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram20_run0 0 0 0 7 (94175357983483) true).map Grid.toRows)
private def box11987_8_gram20_right : Option (Grid 12) := box11987_8_gram20_rightRows.map Grid.ofRows
private theorem box11987_8_gram20_right_eq : splitChild? row11987Orientation.signs box11987_8_gram20_run0 0 0 0 7 (94175357983483) true = box11987_8_gram20_right := by decide +kernel

private def box11987_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram20_left.bind (run row11987Orientation.signs 8 0xb47084704310a0744071437032707130))).map Grid.toRows)
private def box11987_8_gram21_run0 : Option (Grid 12) := box11987_8_gram21_run0Rows.map Grid.ofRows
private theorem box11987_8_gram21_run0_eq : (box11987_8_gram20_left.bind (run row11987Orientation.signs 8 0xb47084704310a0744071437032707130)) = box11987_8_gram21_run0 := by decide +kernel

private theorem box11987_8_gram21_run : box11987_8_gram20_left.bind (run row11987Orientation.signs 8 0xb47084704310a0744071437032707130) = box11987_8_gram21_run0 :=
  box11987_8_gram21_run0_eq

private def box11987_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram21_run0 0 0 0 5 (101921112011968) false).map Grid.toRows)
private def box11987_8_gram21_left : Option (Grid 12) := box11987_8_gram21_leftRows.map Grid.ofRows
private theorem box11987_8_gram21_left_eq : splitChild? row11987Orientation.signs box11987_8_gram21_run0 0 0 0 5 (101921112011968) false = box11987_8_gram21_left := by decide +kernel

private def box11987_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram21_run0 0 0 0 5 (101921112011968) true).map Grid.toRows)
private def box11987_8_gram21_right : Option (Grid 12) := box11987_8_gram21_rightRows.map Grid.ofRows
private theorem box11987_8_gram21_right_eq : splitChild? row11987Orientation.signs box11987_8_gram21_run0 0 0 0 5 (101921112011968) true = box11987_8_gram21_right := by decide +kernel

private def box11987_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram21_left.bind (run row11987Orientation.signs 32 0x4310409890b68475b9a46074b054807376b260b2407154704370b4507450b25072507130b27687b5b07590a4b054705476b2407174a054a0b850b450b250b276a0b5b0a5a075b05454a07250))).map Grid.toRows)
private def box11987_8_gram22_run0 : Option (Grid 12) := box11987_8_gram22_run0Rows.map Grid.ofRows
private theorem box11987_8_gram22_run0_eq : (box11987_8_gram21_left.bind (run row11987Orientation.signs 32 0x4310409890b68475b9a46074b054807376b260b2407154704370b4507450b25072507130b27687b5b07590a4b054705476b2407174a054a0b850b450b250b276a0b5b0a5a075b05454a07250)) = box11987_8_gram22_run0 := by decide +kernel

private def box11987_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram22_run0.bind (run row11987Orientation.signs 6 0x4310409890b68475b9a46074))).map Grid.toRows)
private def box11987_8_gram22_run32 : Option (Grid 12) := box11987_8_gram22_run32Rows.map Grid.ofRows
private theorem box11987_8_gram22_run32_eq : (box11987_8_gram22_run0.bind (run row11987Orientation.signs 6 0x4310409890b68475b9a46074)) = box11987_8_gram22_run32 := by decide +kernel

private theorem box11987_8_gram22_run : box11987_8_gram21_left.bind (run row11987Orientation.signs 38 0x4310409890b68475b9a46074b054807376b260b2407154704370b4507450b25072507130b27687b5b07590a4b054705476b2407174a054a0b850b450b250b276a0b5b0a5a075b05454a07250) = box11987_8_gram22_run32 :=
  run_from_eq row11987Orientation.signs 32 6 0x4310409890b68475b9a46074b054807376b260b2407154704370b4507450b25072507130b27687b5b07590a4b054705476b2407174a054a0b850b450b250b276a0b5b0a5a075b05454a07250 box11987_8_gram22_run0_eq (box11987_8_gram22_run32_eq)

def box11987_8_gram22 : Tree 12 := .close 38 0x4310409890b68475b9a46074b054807376b260b2407154704370b4507450b25072507130b27687b5b07590a4b054705476b2407174a054a0b850b450b250b276a0b5b0a5a075b05454a07250
private theorem box11987_8_gram22_checked : box11987_8_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram22_run (by decide +kernel)

private def box11987_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram21_right.bind (run row11987Orientation.signs 32 0xa094a983a9729052974293424271958032702170429892b6b985978592857285938490849580b8508450825095a8b2a7a0b57285a8759084b0548073b4508450a250825054ba87b5a0b590a4b0548073a980b850b45087b590a4b054807354a0a980b850b450a0b590a4b05454a0b450b085a085a875b05482a354808750a250))).map Grid.toRows)
private def box11987_8_gram23_run0 : Option (Grid 12) := box11987_8_gram23_run0Rows.map Grid.ofRows
private theorem box11987_8_gram23_run0_eq : (box11987_8_gram21_right.bind (run row11987Orientation.signs 32 0xa094a983a9729052974293424271958032702170429892b6b985978592857285938490849580b8508450825095a8b2a7a0b57285a8759084b0548073b4508450a250825054ba87b5a0b590a4b0548073a980b850b45087b590a4b054807354a0a980b850b450a0b590a4b05454a0b450b085a085a875b05482a354808750a250)) = box11987_8_gram23_run0 := by decide +kernel

private def box11987_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram23_run0.bind (run row11987Orientation.signs 32 0xa094a983a9729052974293424271958032702170429892b6b985978592857285938490849580b8508450825095a8b2a7a0b57285a8759084b0548073b4508450))).map Grid.toRows)
private def box11987_8_gram23_run32 : Option (Grid 12) := box11987_8_gram23_run32Rows.map Grid.ofRows
private theorem box11987_8_gram23_run32_eq : (box11987_8_gram23_run0.bind (run row11987Orientation.signs 32 0xa094a983a9729052974293424271958032702170429892b6b985978592857285938490849580b8508450825095a8b2a7a0b57285a8759084b0548073b4508450)) = box11987_8_gram23_run32 := by decide +kernel

private theorem box11987_8_gram23_run : box11987_8_gram21_right.bind (run row11987Orientation.signs 64 0xa094a983a9729052974293424271958032702170429892b6b985978592857285938490849580b8508450825095a8b2a7a0b57285a8759084b0548073b4508450a250825054ba87b5a0b590a4b0548073a980b850b45087b590a4b054807354a0a980b850b450a0b590a4b05454a0b450b085a085a875b05482a354808750a250) = box11987_8_gram23_run32 :=
  run_from_eq row11987Orientation.signs 32 32 0xa094a983a9729052974293424271958032702170429892b6b985978592857285938490849580b8508450825095a8b2a7a0b57285a8759084b0548073b4508450a250825054ba87b5a0b590a4b0548073a980b850b45087b590a4b054807354a0a980b850b450a0b590a4b05454a0b450b085a085a875b05482a354808750a250 box11987_8_gram23_run0_eq (box11987_8_gram23_run32_eq)

def box11987_8_gram23 : Tree 12 := .close 64 0xa094a983a9729052974293424271958032702170429892b6b985978592857285938490849580b8508450825095a8b2a7a0b57285a8759084b0548073b4508450a250825054ba87b5a0b590a4b0548073a980b850b45087b590a4b054807354a0a980b850b450a0b590a4b05454a0b450b085a085a875b05482a354808750a250
private theorem box11987_8_gram23_checked : box11987_8_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram23_run (by decide +kernel)

def box11987_8_gram21 : Tree 12 := .split 8 0xb47084704310a0744071437032707130 0 5 (101921112011968) box11987_8_gram22 box11987_8_gram23
private theorem box11987_8_gram21_checked : box11987_8_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram21_run box11987_8_gram21_left_eq box11987_8_gram21_right_eq box11987_8_gram22_checked box11987_8_gram23_checked

private def box11987_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram20_right.bind (run row11987Orientation.signs 16 0xb27676b2b276b285825082a3a250b87590a4a074807360724071327087507130))).map Grid.toRows)
private def box11987_8_gram24_run0 : Option (Grid 12) := box11987_8_gram24_run0Rows.map Grid.ofRows
private theorem box11987_8_gram24_run0_eq : (box11987_8_gram20_right.bind (run row11987Orientation.signs 16 0xb27676b2b276b285825082a3a250b87590a4a074807360724071327087507130)) = box11987_8_gram24_run0 := by decide +kernel

private theorem box11987_8_gram24_run : box11987_8_gram20_right.bind (run row11987Orientation.signs 16 0xb27676b2b276b285825082a3a250b87590a4a074807360724071327087507130) = box11987_8_gram24_run0 :=
  box11987_8_gram24_run0_eq

private def box11987_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram24_run0 0 0 0 5 (101921112011968) false).map Grid.toRows)
private def box11987_8_gram24_left : Option (Grid 12) := box11987_8_gram24_leftRows.map Grid.ofRows
private theorem box11987_8_gram24_left_eq : splitChild? row11987Orientation.signs box11987_8_gram24_run0 0 0 0 5 (101921112011968) false = box11987_8_gram24_left := by decide +kernel

private def box11987_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram24_run0 0 0 0 5 (101921112011968) true).map Grid.toRows)
private def box11987_8_gram24_right : Option (Grid 12) := box11987_8_gram24_rightRows.map Grid.ofRows
private theorem box11987_8_gram24_right_eq : splitChild? row11987Orientation.signs box11987_8_gram24_run0 0 0 0 5 (101921112011968) true = box11987_8_gram24_right := by decide +kernel

private def box11987_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram24_left.bind (run row11987Orientation.signs 10 0xb27676b2b27676b2b27676b2b2857285b0758250))).map Grid.toRows)
private def box11987_8_gram25_run0 : Option (Grid 12) := box11987_8_gram25_run0Rows.map Grid.ofRows
private theorem box11987_8_gram25_run0_eq : (box11987_8_gram24_left.bind (run row11987Orientation.signs 10 0xb27676b2b27676b2b27676b2b2857285b0758250)) = box11987_8_gram25_run0 := by decide +kernel

private theorem box11987_8_gram25_run : box11987_8_gram24_left.bind (run row11987Orientation.signs 10 0xb27676b2b27676b2b27676b2b2857285b0758250) = box11987_8_gram25_run0 :=
  box11987_8_gram25_run0_eq

private def box11987_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram25_run0 0 0 0 7 (105445544381077) false).map Grid.toRows)
private def box11987_8_gram25_left : Option (Grid 12) := box11987_8_gram25_leftRows.map Grid.ofRows
private theorem box11987_8_gram25_left_eq : splitChild? row11987Orientation.signs box11987_8_gram25_run0 0 0 0 7 (105445544381077) false = box11987_8_gram25_left := by decide +kernel

private def box11987_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_8_gram25_run0 0 0 0 7 (105445544381077) true).map Grid.toRows)
private def box11987_8_gram25_right : Option (Grid 12) := box11987_8_gram25_rightRows.map Grid.ofRows
private theorem box11987_8_gram25_right_eq : splitChild? row11987Orientation.signs box11987_8_gram25_run0 0 0 0 7 (105445544381077) true = box11987_8_gram25_right := by decide +kernel

private def box11987_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram25_left.bind (run row11987Orientation.signs 19 0x429892b6b985924342719580437032709384908484a0845042504310a0b790a4407121707130))).map Grid.toRows)
private def box11987_8_gram26_run0 : Option (Grid 12) := box11987_8_gram26_run0Rows.map Grid.ofRows
private theorem box11987_8_gram26_run0_eq : (box11987_8_gram25_left.bind (run row11987Orientation.signs 19 0x429892b6b985924342719580437032709384908484a0845042504310a0b790a4407121707130)) = box11987_8_gram26_run0 := by decide +kernel

private theorem box11987_8_gram26_run : box11987_8_gram25_left.bind (run row11987Orientation.signs 19 0x429892b6b985924342719580437032709384908484a0845042504310a0b790a4407121707130) = box11987_8_gram26_run0 :=
  box11987_8_gram26_run0_eq

def box11987_8_gram26 : Tree 12 := .close 19 0x429892b6b985924342719580437032709384908484a0845042504310a0b790a4407121707130
private theorem box11987_8_gram26_checked : box11987_8_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box11987_8_gram26_run (by decide +kernel)

private def box11987_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram25_right.bind (run row11987Orientation.signs 29 0x80b6b0868694607476b260b264724271403186b084a04370425021304310a0b7b276b285b875a875b075807376b260b264703270875072307130))).map Grid.toRows)
private def box11987_8_gram27_run0 : Option (Grid 12) := box11987_8_gram27_run0Rows.map Grid.ofRows
private theorem box11987_8_gram27_run0_eq : (box11987_8_gram25_right.bind (run row11987Orientation.signs 29 0x80b6b0868694607476b260b264724271403186b084a04370425021304310a0b7b276b285b875a875b075807376b260b264703270875072307130)) = box11987_8_gram27_run0 := by decide +kernel

private theorem box11987_8_gram27_run : box11987_8_gram25_right.bind (run row11987Orientation.signs 29 0x80b6b0868694607476b260b264724271403186b084a04370425021304310a0b7b276b285b875a875b075807376b260b264703270875072307130) = box11987_8_gram27_run0 :=
  box11987_8_gram27_run0_eq

def box11987_8_gram27 : Tree 12 := .close 29 0x80b6b0868694607476b260b264724271403186b084a04370425021304310a0b7b276b285b875a875b075807376b260b264703270875072307130
private theorem box11987_8_gram27_checked : box11987_8_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram27_run (by decide +kernel)

def box11987_8_gram25 : Tree 12 := .split 10 0xb27676b2b27676b2b27676b2b2857285b0758250 0 7 (105445544381077) box11987_8_gram26 box11987_8_gram27
private theorem box11987_8_gram25_checked : box11987_8_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram25_run box11987_8_gram25_left_eq box11987_8_gram25_right_eq box11987_8_gram26_checked box11987_8_gram27_checked

private def box11987_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram24_right.bind (run row11987Orientation.signs 32 0x90626052927197a0978021506540649892b672b690b6b28591849084607476b260b2407186b084a054a082507130513053a872b681b570a5b285b085a085b875a875b175b075a07580736052517087508250))).map Grid.toRows)
private def box11987_8_gram28_run0 : Option (Grid 12) := box11987_8_gram28_run0Rows.map Grid.ofRows
private theorem box11987_8_gram28_run0_eq : (box11987_8_gram24_right.bind (run row11987Orientation.signs 32 0x90626052927197a0978021506540649892b672b690b6b28591849084607476b260b2407186b084a054a082507130513053a872b681b570a5b285b085a085b875a875b175b075a07580736052517087508250)) = box11987_8_gram28_run0 := by decide +kernel

private def box11987_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram28_run0.bind (run row11987Orientation.signs 9 0x90626052927197a0978021506540649892b6))).map Grid.toRows)
private def box11987_8_gram28_run32 : Option (Grid 12) := box11987_8_gram28_run32Rows.map Grid.ofRows
private theorem box11987_8_gram28_run32_eq : (box11987_8_gram28_run0.bind (run row11987Orientation.signs 9 0x90626052927197a0978021506540649892b6)) = box11987_8_gram28_run32 := by decide +kernel

private theorem box11987_8_gram28_run : box11987_8_gram24_right.bind (run row11987Orientation.signs 41 0x90626052927197a0978021506540649892b672b690b6b28591849084607476b260b2407186b084a054a082507130513053a872b681b570a5b285b085a085b875a875b175b075a07580736052517087508250) = box11987_8_gram28_run32 :=
  run_from_eq row11987Orientation.signs 32 9 0x90626052927197a0978021506540649892b672b690b6b28591849084607476b260b2407186b084a054a082507130513053a872b681b570a5b285b085a085b875a875b175b075a07580736052517087508250 box11987_8_gram28_run0_eq (box11987_8_gram28_run32_eq)

def box11987_8_gram28 : Tree 12 := .close 41 0x90626052927197a0978021506540649892b672b690b6b28591849084607476b260b2407186b084a054a082507130513053a872b681b570a5b285b085a085b875a875b175b075a07580736052517087508250
private theorem box11987_8_gram28_checked : box11987_8_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram28_run (by decide +kernel)

def box11987_8_gram24 : Tree 12 := .split 16 0xb27676b2b276b285825082a3a250b87590a4a074807360724071327087507130 0 5 (101921112011968) box11987_8_gram25 box11987_8_gram28
private theorem box11987_8_gram24_checked : box11987_8_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram24_run box11987_8_gram24_left_eq box11987_8_gram24_right_eq box11987_8_gram25_checked box11987_8_gram28_checked

def box11987_8_gram20 : Tree 12 := .split 3 0xb085a0858750 0 7 (94175357983483) box11987_8_gram21 box11987_8_gram24
private theorem box11987_8_gram20_checked : box11987_8_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram20_run box11987_8_gram20_left_eq box11987_8_gram20_right_eq box11987_8_gram21_checked box11987_8_gram24_checked

def box11987_8_gram12 : Tree 12 := .split 3 0x421040712170 0 5 (90536815209986) box11987_8_gram13 box11987_8_gram20
private theorem box11987_8_gram12_checked : box11987_8_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram12_run box11987_8_gram12_left_eq box11987_8_gram12_right_eq box11987_8_gram13_checked box11987_8_gram20_checked

def box11987_8_gram8 : Tree 12 := .split 2 0xa085b075 0 7 (71634985188296) box11987_8_gram9 box11987_8_gram12
private theorem box11987_8_gram8_checked : box11987_8_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_8_gram8_run box11987_8_gram8_left_eq box11987_8_gram8_right_eq box11987_8_gram9_checked box11987_8_gram12_checked

def box11987_8_gram2 : Tree 12 := .split 1 0x4071 0 5 (67768221606021) box11987_8_gram3 box11987_8_gram8
private theorem box11987_8_gram2_checked : box11987_8_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram2_run box11987_8_gram2_left_eq box11987_8_gram2_right_eq box11987_8_gram3_checked box11987_8_gram8_checked

private def box11987_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram1_right.bind (run row11987Orientation.signs 32 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370217074307130213043103210b2a7a274b1327032427140314370217071302130431042103210b2a7b276a274b17376b2b3725142703242714031b47043702170713021304310421032107032407140313270217071302130321070322170713021303210b276703243713270217071302130b072703232706072703232707230))).map Grid.toRows)
private def box11987_8_gram29_run0 : Option (Grid 12) := box11987_8_gram29_run0Rows.map Grid.ofRows
private theorem box11987_8_gram29_run0_eq : (box11987_8_gram1_right.bind (run row11987Orientation.signs 32 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370217074307130213043103210b2a7a274b1327032427140314370217071302130431042103210b2a7b276a274b17376b2b3725142703242714031b47043702170713021304310421032107032407140313270217071302130321070322170713021303210b276703243713270217071302130b072703232706072703232707230)) = box11987_8_gram29_run0 := by decide +kernel

private def box11987_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram29_run0.bind (run row11987Orientation.signs 32 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370217074307130213043103210b2a7a274b1327032427140314370217071302130431042103210b2a7b276a274b17376b2b3725142703242714031b47043702170))).map Grid.toRows)
private def box11987_8_gram29_run32 : Option (Grid 12) := box11987_8_gram29_run32Rows.map Grid.ofRows
private theorem box11987_8_gram29_run32_eq : (box11987_8_gram29_run0.bind (run row11987Orientation.signs 32 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370217074307130213043103210b2a7a274b1327032427140314370217071302130431042103210b2a7b276a274b17376b2b3725142703242714031b47043702170)) = box11987_8_gram29_run32 := by decide +kernel

private def box11987_8_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram29_run32.bind (run row11987Orientation.signs 32 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370))).map Grid.toRows)
private def box11987_8_gram29_run64 : Option (Grid 12) := box11987_8_gram29_run64Rows.map Grid.ofRows
private theorem box11987_8_gram29_run64_eq : (box11987_8_gram29_run32.bind (run row11987Orientation.signs 32 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370)) = box11987_8_gram29_run64 := by decide +kernel

private def box11987_8_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_8_gram29_run64.bind (run row11987Orientation.signs 3 0x746276b1b1a4))).map Grid.toRows)
private def box11987_8_gram29_run96 : Option (Grid 12) := box11987_8_gram29_run96Rows.map Grid.ofRows
private theorem box11987_8_gram29_run96_eq : (box11987_8_gram29_run64.bind (run row11987Orientation.signs 3 0x746276b1b1a4)) = box11987_8_gram29_run96 := by decide +kernel

private theorem box11987_8_gram29_run : box11987_8_gram1_right.bind (run row11987Orientation.signs 99 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370217074307130213043103210b2a7a274b1327032427140314370217071302130431042103210b2a7b276a274b17376b2b3725142703242714031b47043702170713021304310421032107032407140313270217071302130321070322170713021303210b276703243713270217071302130b072703232706072703232707230) = box11987_8_gram29_run96 :=
  run_from_eq row11987Orientation.signs 32 67 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370217074307130213043103210b2a7a274b1327032427140314370217071302130431042103210b2a7b276a274b17376b2b3725142703242714031b47043702170713021304310421032107032407140313270217071302130321070322170713021303210b276703243713270217071302130b072703232706072703232707230 box11987_8_gram29_run0_eq (run_from_eq row11987Orientation.signs 32 35 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370217074307130213043103210b2a7a274b1327032427140314370217071302130431042103210b2a7b276a274b17376b2b3725142703242714031b47043702170 box11987_8_gram29_run32_eq (run_from_eq row11987Orientation.signs 32 3 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370 box11987_8_gram29_run64_eq (box11987_8_gram29_run96_eq)))

def box11987_8_gram29 : Tree 12 := .close 99 0x746276b1b1a4a1746174b4a36472b372a372b172a172617276b142717430713021306420612043103210b2a7b276a274b15476b2b4725472b172617251727032427140314370217074307130213043103210b2a7a274b1327032427140314370217071302130431042103210b2a7b276a274b17376b2b3725142703242714031b47043702170713021304310421032107032407140313270217071302130321070322170713021303210b276703243713270217071302130b072703232706072703232707230
private theorem box11987_8_gram29_checked : box11987_8_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box11987_8_gram29_run (by decide +kernel)

def box11987_8_gram1 : Tree 12 := .split 0 0x0 0 7 (116715730778671) box11987_8_gram2 box11987_8_gram29
theorem box11987_8_gram1_checked : box11987_8_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_8_gram1_run box11987_8_gram1_left_eq box11987_8_gram1_right_eq box11987_8_gram2_checked box11987_8_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
