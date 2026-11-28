module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13.Bounds

/-! # Gram checks for row 12266 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12266_13_gram2_run : box12266_13_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_13_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_13_gram1_left

private def box12266_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram1_left 0 0 3 6 (115210183657349) false).map Grid.toRows)
private def box12266_13_gram2_left : Option (Grid 12) := box12266_13_gram2_leftRows.map Grid.ofRows
private theorem box12266_13_gram2_left_eq : splitChild? row12266Orientation.signs box12266_13_gram1_left 0 0 3 6 (115210183657349) false = box12266_13_gram2_left := by decide +kernel

private def box12266_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram1_left 0 0 3 6 (115210183657349) true).map Grid.toRows)
private def box12266_13_gram2_right : Option (Grid 12) := box12266_13_gram2_rightRows.map Grid.ofRows
private theorem box12266_13_gram2_right_eq : splitChild? row12266Orientation.signs box12266_13_gram1_left 0 0 3 6 (115210183657349) true = box12266_13_gram2_right := by decide +kernel

private theorem box12266_13_gram3_run : box12266_13_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_13_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_13_gram2_left

private def box12266_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram2_left 0 0 3 4 (73001715535639) false).map Grid.toRows)
private def box12266_13_gram3_left : Option (Grid 12) := box12266_13_gram3_leftRows.map Grid.ofRows
private theorem box12266_13_gram3_left_eq : splitChild? row12266Orientation.signs box12266_13_gram2_left 0 0 3 4 (73001715535639) false = box12266_13_gram3_left := by decide +kernel

private def box12266_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram2_left 0 0 3 4 (73001715535639) true).map Grid.toRows)
private def box12266_13_gram3_right : Option (Grid 12) := box12266_13_gram3_rightRows.map Grid.ofRows
private theorem box12266_13_gram3_right_eq : splitChild? row12266Orientation.signs box12266_13_gram2_left 0 0 3 4 (73001715535639) true = box12266_13_gram3_right := by decide +kernel

private def box12266_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_13_gram4_run0 : Option (Grid 12) := box12266_13_gram4_run0Rows.map Grid.ofRows
private theorem box12266_13_gram4_run0_eq : (box12266_13_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_13_gram4_run0 := by decide +kernel

private theorem box12266_13_gram4_run : box12266_13_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_13_gram4_run0 :=
  box12266_13_gram4_run0_eq

private def box12266_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram4_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box12266_13_gram4_left : Option (Grid 12) := box12266_13_gram4_leftRows.map Grid.ofRows
private theorem box12266_13_gram4_left_eq : splitChild? row12266Orientation.signs box12266_13_gram4_run0 0 0 4 6 (-163640562402262) false = box12266_13_gram4_left := by decide +kernel

private def box12266_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram4_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box12266_13_gram4_right : Option (Grid 12) := box12266_13_gram4_rightRows.map Grid.ofRows
private theorem box12266_13_gram4_right_eq : splitChild? row12266Orientation.signs box12266_13_gram4_run0 0 0 4 6 (-163640562402262) true = box12266_13_gram4_right := by decide +kernel

private def box12266_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_13_gram5_run0 : Option (Grid 12) := box12266_13_gram5_run0Rows.map Grid.ofRows
private theorem box12266_13_gram5_run0_eq : (box12266_13_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964)) = box12266_13_gram5_run0 := by decide +kernel

private theorem box12266_13_gram5_run : box12266_13_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964) = box12266_13_gram5_run0 :=
  box12266_13_gram5_run0_eq

private def box12266_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram5_run0 0 0 3 6 (71446237879838) false).map Grid.toRows)
private def box12266_13_gram5_left : Option (Grid 12) := box12266_13_gram5_leftRows.map Grid.ofRows
private theorem box12266_13_gram5_left_eq : splitChild? row12266Orientation.signs box12266_13_gram5_run0 0 0 3 6 (71446237879838) false = box12266_13_gram5_left := by decide +kernel

private def box12266_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram5_run0 0 0 3 6 (71446237879838) true).map Grid.toRows)
private def box12266_13_gram5_right : Option (Grid 12) := box12266_13_gram5_rightRows.map Grid.ofRows
private theorem box12266_13_gram5_right_eq : splitChild? row12266Orientation.signs box12266_13_gram5_run0 0 0 3 6 (71446237879838) true = box12266_13_gram5_right := by decide +kernel

private def box12266_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram5_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_13_gram6_run0 : Option (Grid 12) := box12266_13_gram6_run0Rows.map Grid.ofRows
private theorem box12266_13_gram6_run0_eq : (box12266_13_gram5_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_13_gram6_run0 := by decide +kernel

private theorem box12266_13_gram6_run : box12266_13_gram5_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_13_gram6_run0 :=
  box12266_13_gram6_run0_eq

private def box12266_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram6_run0 0 0 3 4 (50342003818983) false).map Grid.toRows)
private def box12266_13_gram6_left : Option (Grid 12) := box12266_13_gram6_leftRows.map Grid.ofRows
private theorem box12266_13_gram6_left_eq : splitChild? row12266Orientation.signs box12266_13_gram6_run0 0 0 3 4 (50342003818983) false = box12266_13_gram6_left := by decide +kernel

private def box12266_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram6_run0 0 0 3 4 (50342003818983) true).map Grid.toRows)
private def box12266_13_gram6_right : Option (Grid 12) := box12266_13_gram6_rightRows.map Grid.ofRows
private theorem box12266_13_gram6_right_eq : splitChild? row12266Orientation.signs box12266_13_gram6_run0 0 0 3 4 (50342003818983) true = box12266_13_gram6_right := by decide +kernel

private def box12266_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram6_left.bind (run row12266Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12266_13_gram7_run0 : Option (Grid 12) := box12266_13_gram7_run0Rows.map Grid.ofRows
private theorem box12266_13_gram7_run0_eq : (box12266_13_gram6_left.bind (run row12266Orientation.signs 1 0xa394)) = box12266_13_gram7_run0 := by decide +kernel

private theorem box12266_13_gram7_run : box12266_13_gram6_left.bind (run row12266Orientation.signs 1 0xa394) = box12266_13_gram7_run0 :=
  box12266_13_gram7_run0_eq

private def box12266_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram7_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box12266_13_gram7_left : Option (Grid 12) := box12266_13_gram7_leftRows.map Grid.ofRows
private theorem box12266_13_gram7_left_eq : splitChild? row12266Orientation.signs box12266_13_gram7_run0 0 0 4 6 (-186300274118918) false = box12266_13_gram7_left := by decide +kernel

private def box12266_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram7_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box12266_13_gram7_right : Option (Grid 12) := box12266_13_gram7_rightRows.map Grid.ofRows
private theorem box12266_13_gram7_right_eq : splitChild? row12266Orientation.signs box12266_13_gram7_run0 0 0 4 6 (-186300274118918) true = box12266_13_gram7_right := by decide +kernel

private def box12266_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram7_left.bind (run row12266Orientation.signs 3 0xa37663a4a364))).map Grid.toRows)
private def box12266_13_gram8_run0 : Option (Grid 12) := box12266_13_gram8_run0Rows.map Grid.ofRows
private theorem box12266_13_gram8_run0_eq : (box12266_13_gram7_left.bind (run row12266Orientation.signs 3 0xa37663a4a364)) = box12266_13_gram8_run0 := by decide +kernel

private theorem box12266_13_gram8_run : box12266_13_gram7_left.bind (run row12266Orientation.signs 3 0xa37663a4a364) = box12266_13_gram8_run0 :=
  box12266_13_gram8_run0_eq

def box12266_13_gram8 : Tree 12 := .close 3 0xa37663a4a364
private theorem box12266_13_gram8_checked : box12266_13_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram8_run (by decide +kernel)

private def box12266_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364))).map Grid.toRows)
private def box12266_13_gram9_run0 : Option (Grid 12) := box12266_13_gram9_run0Rows.map Grid.ofRows
private theorem box12266_13_gram9_run0_eq : (box12266_13_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364)) = box12266_13_gram9_run0 := by decide +kernel

private theorem box12266_13_gram9_run : box12266_13_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364) = box12266_13_gram9_run0 :=
  box12266_13_gram9_run0_eq

def box12266_13_gram9 : Tree 12 := .close 4 0x43a6a37663a4a364
private theorem box12266_13_gram9_checked : box12266_13_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram9_run (by decide +kernel)

def box12266_13_gram7 : Tree 12 := .split 1 0xa394 4 6 (-186300274118918) box12266_13_gram8 box12266_13_gram9
private theorem box12266_13_gram7_checked : box12266_13_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram7_run box12266_13_gram7_left_eq box12266_13_gram7_right_eq box12266_13_gram8_checked box12266_13_gram9_checked

private def box12266_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram6_right.bind (run row12266Orientation.signs 4 0x7430706360434031))).map Grid.toRows)
private def box12266_13_gram10_run0 : Option (Grid 12) := box12266_13_gram10_run0Rows.map Grid.ofRows
private theorem box12266_13_gram10_run0_eq : (box12266_13_gram6_right.bind (run row12266Orientation.signs 4 0x7430706360434031)) = box12266_13_gram10_run0 := by decide +kernel

private theorem box12266_13_gram10_run : box12266_13_gram6_right.bind (run row12266Orientation.signs 4 0x7430706360434031) = box12266_13_gram10_run0 :=
  box12266_13_gram10_run0_eq

private def box12266_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram10_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box12266_13_gram10_left : Option (Grid 12) := box12266_13_gram10_leftRows.map Grid.ofRows
private theorem box12266_13_gram10_left_eq : splitChild? row12266Orientation.signs box12266_13_gram10_run0 0 0 4 6 (-186300274118918) false = box12266_13_gram10_left := by decide +kernel

private def box12266_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram10_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box12266_13_gram10_right : Option (Grid 12) := box12266_13_gram10_rightRows.map Grid.ofRows
private theorem box12266_13_gram10_right_eq : splitChild? row12266Orientation.signs box12266_13_gram10_run0 0 0 4 6 (-186300274118918) true = box12266_13_gram10_right := by decide +kernel

private def box12266_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram10_left.bind (run row12266Orientation.signs 4 0x704374a6a796a964))).map Grid.toRows)
private def box12266_13_gram11_run0 : Option (Grid 12) := box12266_13_gram11_run0Rows.map Grid.ofRows
private theorem box12266_13_gram11_run0_eq : (box12266_13_gram10_left.bind (run row12266Orientation.signs 4 0x704374a6a796a964)) = box12266_13_gram11_run0 := by decide +kernel

private theorem box12266_13_gram11_run : box12266_13_gram10_left.bind (run row12266Orientation.signs 4 0x704374a6a796a964) = box12266_13_gram11_run0 :=
  box12266_13_gram11_run0_eq

def box12266_13_gram11 : Tree 12 := .close 4 0x704374a6a796a964
private theorem box12266_13_gram11_checked : box12266_13_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram11_run (by decide +kernel)

private def box12266_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram10_right.bind (run row12266Orientation.signs 6 0x743074a6a794a96470636043))).map Grid.toRows)
private def box12266_13_gram12_run0 : Option (Grid 12) := box12266_13_gram12_run0Rows.map Grid.ofRows
private theorem box12266_13_gram12_run0_eq : (box12266_13_gram10_right.bind (run row12266Orientation.signs 6 0x743074a6a794a96470636043)) = box12266_13_gram12_run0 := by decide +kernel

private theorem box12266_13_gram12_run : box12266_13_gram10_right.bind (run row12266Orientation.signs 6 0x743074a6a794a96470636043) = box12266_13_gram12_run0 :=
  box12266_13_gram12_run0_eq

def box12266_13_gram12 : Tree 12 := .close 6 0x743074a6a794a96470636043
private theorem box12266_13_gram12_checked : box12266_13_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram12_run (by decide +kernel)

def box12266_13_gram10 : Tree 12 := .split 4 0x7430706360434031 4 6 (-186300274118918) box12266_13_gram11 box12266_13_gram12
private theorem box12266_13_gram10_checked : box12266_13_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram10_run box12266_13_gram10_left_eq box12266_13_gram10_right_eq box12266_13_gram11_checked box12266_13_gram12_checked

def box12266_13_gram6 : Tree 12 := .split 1 0xa376 3 4 (50342003818983) box12266_13_gram7 box12266_13_gram10
private theorem box12266_13_gram6_checked : box12266_13_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram6_run box12266_13_gram6_left_eq box12266_13_gram6_right_eq box12266_13_gram7_checked box12266_13_gram10_checked

private def box12266_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_13_gram13_run0 : Option (Grid 12) := box12266_13_gram13_run0Rows.map Grid.ofRows
private theorem box12266_13_gram13_run0_eq : (box12266_13_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_13_gram13_run0 := by decide +kernel

private theorem box12266_13_gram13_run : box12266_13_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_13_gram13_run0 :=
  box12266_13_gram13_run0_eq

private def box12266_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram13_run0 0 0 3 4 (50342003818983) false).map Grid.toRows)
private def box12266_13_gram13_left : Option (Grid 12) := box12266_13_gram13_leftRows.map Grid.ofRows
private theorem box12266_13_gram13_left_eq : splitChild? row12266Orientation.signs box12266_13_gram13_run0 0 0 3 4 (50342003818983) false = box12266_13_gram13_left := by decide +kernel

private def box12266_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram13_run0 0 0 3 4 (50342003818983) true).map Grid.toRows)
private def box12266_13_gram13_right : Option (Grid 12) := box12266_13_gram13_rightRows.map Grid.ofRows
private theorem box12266_13_gram13_right_eq : splitChild? row12266Orientation.signs box12266_13_gram13_run0 0 0 3 4 (50342003818983) true = box12266_13_gram13_right := by decide +kernel

private def box12266_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram13_left.bind (run row12266Orientation.signs 9 0x63a4a36464a3a3424230a37663a432a4a394))).map Grid.toRows)
private def box12266_13_gram14_run0 : Option (Grid 12) := box12266_13_gram14_run0Rows.map Grid.ofRows
private theorem box12266_13_gram14_run0_eq : (box12266_13_gram13_left.bind (run row12266Orientation.signs 9 0x63a4a36464a3a3424230a37663a432a4a394)) = box12266_13_gram14_run0 := by decide +kernel

private theorem box12266_13_gram14_run : box12266_13_gram13_left.bind (run row12266Orientation.signs 9 0x63a4a36464a3a3424230a37663a432a4a394) = box12266_13_gram14_run0 :=
  box12266_13_gram14_run0_eq

def box12266_13_gram14 : Tree 12 := .close 9 0x63a4a36464a3a3424230a37663a432a4a394
private theorem box12266_13_gram14_checked : box12266_13_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram14_run (by decide +kernel)

private def box12266_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram13_right.bind (run row12266Orientation.signs 22 0x327663a472a3a243a3423240429692a432a442a3a376a732324042767263a3423240427672633240a3944031))).map Grid.toRows)
private def box12266_13_gram15_run0 : Option (Grid 12) := box12266_13_gram15_run0Rows.map Grid.ofRows
private theorem box12266_13_gram15_run0_eq : (box12266_13_gram13_right.bind (run row12266Orientation.signs 22 0x327663a472a3a243a3423240429692a432a442a3a376a732324042767263a3423240427672633240a3944031)) = box12266_13_gram15_run0 := by decide +kernel

private theorem box12266_13_gram15_run : box12266_13_gram13_right.bind (run row12266Orientation.signs 22 0x327663a472a3a243a3423240429692a432a442a3a376a732324042767263a3423240427672633240a3944031) = box12266_13_gram15_run0 :=
  box12266_13_gram15_run0_eq

def box12266_13_gram15 : Tree 12 := .close 22 0x327663a472a3a243a3423240429692a432a442a3a376a732324042767263a3423240427672633240a3944031
private theorem box12266_13_gram15_checked : box12266_13_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram15_run (by decide +kernel)

def box12266_13_gram13 : Tree 12 := .split 2 0x93a6a376 3 4 (50342003818983) box12266_13_gram14 box12266_13_gram15
private theorem box12266_13_gram13_checked : box12266_13_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram13_run box12266_13_gram13_left_eq box12266_13_gram13_right_eq box12266_13_gram14_checked box12266_13_gram15_checked

def box12266_13_gram5 : Tree 12 := .split 6 0x429674a692a642a6a796a964 3 6 (71446237879838) box12266_13_gram6 box12266_13_gram13
private theorem box12266_13_gram5_checked : box12266_13_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram5_run box12266_13_gram5_left_eq box12266_13_gram5_right_eq box12266_13_gram6_checked box12266_13_gram13_checked

private def box12266_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram4_right.bind (run row12266Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12266_13_gram16_run0 : Option (Grid 12) := box12266_13_gram16_run0Rows.map Grid.ofRows
private theorem box12266_13_gram16_run0_eq : (box12266_13_gram4_right.bind (run row12266Orientation.signs 1 0xa964)) = box12266_13_gram16_run0 := by decide +kernel

private theorem box12266_13_gram16_run : box12266_13_gram4_right.bind (run row12266Orientation.signs 1 0xa964) = box12266_13_gram16_run0 :=
  box12266_13_gram16_run0_eq

private def box12266_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram16_run0 0 0 3 6 (71446237879838) false).map Grid.toRows)
private def box12266_13_gram16_left : Option (Grid 12) := box12266_13_gram16_leftRows.map Grid.ofRows
private theorem box12266_13_gram16_left_eq : splitChild? row12266Orientation.signs box12266_13_gram16_run0 0 0 3 6 (71446237879838) false = box12266_13_gram16_left := by decide +kernel

private def box12266_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram16_run0 0 0 3 6 (71446237879838) true).map Grid.toRows)
private def box12266_13_gram16_right : Option (Grid 12) := box12266_13_gram16_rightRows.map Grid.ofRows
private theorem box12266_13_gram16_right_eq : splitChild? row12266Orientation.signs box12266_13_gram16_run0 0 0 3 6 (71446237879838) true = box12266_13_gram16_right := by decide +kernel

private def box12266_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram16_left.bind (run row12266Orientation.signs 10 0x74a6a79474a6a79474a6a7b27430726370636043))).map Grid.toRows)
private def box12266_13_gram17_run0 : Option (Grid 12) := box12266_13_gram17_run0Rows.map Grid.ofRows
private theorem box12266_13_gram17_run0_eq : (box12266_13_gram16_left.bind (run row12266Orientation.signs 10 0x74a6a79474a6a79474a6a7b27430726370636043)) = box12266_13_gram17_run0 := by decide +kernel

private theorem box12266_13_gram17_run : box12266_13_gram16_left.bind (run row12266Orientation.signs 10 0x74a6a79474a6a79474a6a7b27430726370636043) = box12266_13_gram17_run0 :=
  box12266_13_gram17_run0_eq

private def box12266_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram17_run0 0 0 3 4 (50342003818983) false).map Grid.toRows)
private def box12266_13_gram17_left : Option (Grid 12) := box12266_13_gram17_leftRows.map Grid.ofRows
private theorem box12266_13_gram17_left_eq : splitChild? row12266Orientation.signs box12266_13_gram17_run0 0 0 3 4 (50342003818983) false = box12266_13_gram17_left := by decide +kernel

private def box12266_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram17_run0 0 0 3 4 (50342003818983) true).map Grid.toRows)
private def box12266_13_gram17_right : Option (Grid 12) := box12266_13_gram17_rightRows.map Grid.ofRows
private theorem box12266_13_gram17_right_eq : splitChild? row12266Orientation.signs box12266_13_gram17_run0 0 0 3 4 (50342003818983) true = box12266_13_gram17_right := by decide +kernel

private def box12266_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram17_left.bind (run row12266Orientation.signs 7 0x743074a6a7944073704374314031))).map Grid.toRows)
private def box12266_13_gram18_run0 : Option (Grid 12) := box12266_13_gram18_run0Rows.map Grid.ofRows
private theorem box12266_13_gram18_run0_eq : (box12266_13_gram17_left.bind (run row12266Orientation.signs 7 0x743074a6a7944073704374314031)) = box12266_13_gram18_run0 := by decide +kernel

private theorem box12266_13_gram18_run : box12266_13_gram17_left.bind (run row12266Orientation.signs 7 0x743074a6a7944073704374314031) = box12266_13_gram18_run0 :=
  box12266_13_gram18_run0_eq

def box12266_13_gram18 : Tree 12 := .close 7 0x743074a6a7944073704374314031
private theorem box12266_13_gram18_checked : box12266_13_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram18_run (by decide +kernel)

private def box12266_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram17_right.bind (run row12266Orientation.signs 4 0x7063704360434031))).map Grid.toRows)
private def box12266_13_gram19_run0 : Option (Grid 12) := box12266_13_gram19_run0Rows.map Grid.ofRows
private theorem box12266_13_gram19_run0_eq : (box12266_13_gram17_right.bind (run row12266Orientation.signs 4 0x7063704360434031)) = box12266_13_gram19_run0 := by decide +kernel

private theorem box12266_13_gram19_run : box12266_13_gram17_right.bind (run row12266Orientation.signs 4 0x7063704360434031) = box12266_13_gram19_run0 :=
  box12266_13_gram19_run0_eq

def box12266_13_gram19 : Tree 12 := .close 4 0x7063704360434031
private theorem box12266_13_gram19_checked : box12266_13_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram19_run (by decide +kernel)

def box12266_13_gram17 : Tree 12 := .split 10 0x74a6a79474a6a79474a6a7b27430726370636043 3 4 (50342003818983) box12266_13_gram18 box12266_13_gram19
private theorem box12266_13_gram17_checked : box12266_13_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram17_run box12266_13_gram17_left_eq box12266_13_gram17_right_eq box12266_13_gram18_checked box12266_13_gram19_checked

private def box12266_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram16_right.bind (run row12266Orientation.signs 12 0xa36464a343a6a37663a4a364a39493a6a39493a6a376a394))).map Grid.toRows)
private def box12266_13_gram20_run0 : Option (Grid 12) := box12266_13_gram20_run0Rows.map Grid.ofRows
private theorem box12266_13_gram20_run0_eq : (box12266_13_gram16_right.bind (run row12266Orientation.signs 12 0xa36464a343a6a37663a4a364a39493a6a39493a6a376a394)) = box12266_13_gram20_run0 := by decide +kernel

private theorem box12266_13_gram20_run : box12266_13_gram16_right.bind (run row12266Orientation.signs 12 0xa36464a343a6a37663a4a364a39493a6a39493a6a376a394) = box12266_13_gram20_run0 :=
  box12266_13_gram20_run0_eq

def box12266_13_gram20 : Tree 12 := .close 12 0xa36464a343a6a37663a4a364a39493a6a39493a6a376a394
private theorem box12266_13_gram20_checked : box12266_13_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram20_run (by decide +kernel)

def box12266_13_gram16 : Tree 12 := .split 1 0xa964 3 6 (71446237879838) box12266_13_gram17 box12266_13_gram20
private theorem box12266_13_gram16_checked : box12266_13_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram16_run box12266_13_gram16_left_eq box12266_13_gram16_right_eq box12266_13_gram17_checked box12266_13_gram20_checked

def box12266_13_gram4 : Tree 12 := .split 2 0x74314031 4 6 (-163640562402262) box12266_13_gram5 box12266_13_gram16
private theorem box12266_13_gram4_checked : box12266_13_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram4_run box12266_13_gram4_left_eq box12266_13_gram4_right_eq box12266_13_gram5_checked box12266_13_gram16_checked

private def box12266_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_13_gram21_run0 : Option (Grid 12) := box12266_13_gram21_run0Rows.map Grid.ofRows
private theorem box12266_13_gram21_run0_eq : (box12266_13_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_13_gram21_run0 := by decide +kernel

private theorem box12266_13_gram21_run : box12266_13_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_13_gram21_run0 :=
  box12266_13_gram21_run0_eq

private def box12266_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram21_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box12266_13_gram21_left : Option (Grid 12) := box12266_13_gram21_leftRows.map Grid.ofRows
private theorem box12266_13_gram21_left_eq : splitChild? row12266Orientation.signs box12266_13_gram21_run0 0 0 4 6 (-163640562402262) false = box12266_13_gram21_left := by decide +kernel

private def box12266_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram21_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box12266_13_gram21_right : Option (Grid 12) := box12266_13_gram21_rightRows.map Grid.ofRows
private theorem box12266_13_gram21_right_eq : splitChild? row12266Orientation.signs box12266_13_gram21_run0 0 0 4 6 (-163640562402262) true = box12266_13_gram21_right := by decide +kernel

private def box12266_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram21_left.bind (run row12266Orientation.signs 4 0x429674a692a6a964))).map Grid.toRows)
private def box12266_13_gram22_run0 : Option (Grid 12) := box12266_13_gram22_run0Rows.map Grid.ofRows
private theorem box12266_13_gram22_run0_eq : (box12266_13_gram21_left.bind (run row12266Orientation.signs 4 0x429674a692a6a964)) = box12266_13_gram22_run0 := by decide +kernel

private theorem box12266_13_gram22_run : box12266_13_gram21_left.bind (run row12266Orientation.signs 4 0x429674a692a6a964) = box12266_13_gram22_run0 :=
  box12266_13_gram22_run0_eq

private def box12266_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram22_run0 0 0 3 6 (71446237879838) false).map Grid.toRows)
private def box12266_13_gram22_left : Option (Grid 12) := box12266_13_gram22_leftRows.map Grid.ofRows
private theorem box12266_13_gram22_left_eq : splitChild? row12266Orientation.signs box12266_13_gram22_run0 0 0 3 6 (71446237879838) false = box12266_13_gram22_left := by decide +kernel

private def box12266_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram22_run0 0 0 3 6 (71446237879838) true).map Grid.toRows)
private def box12266_13_gram22_right : Option (Grid 12) := box12266_13_gram22_rightRows.map Grid.ofRows
private theorem box12266_13_gram22_right_eq : splitChild? row12266Orientation.signs box12266_13_gram22_run0 0 0 3 6 (71446237879838) true = box12266_13_gram22_right := by decide +kernel

private theorem box12266_13_gram23_run : box12266_13_gram22_left.bind (run row12266Orientation.signs 0 0x0) = box12266_13_gram22_left :=
  run_from_zero row12266Orientation.signs 0 box12266_13_gram22_left

private def box12266_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram22_left 0 0 3 4 (95661427252294) false).map Grid.toRows)
private def box12266_13_gram23_left : Option (Grid 12) := box12266_13_gram23_leftRows.map Grid.ofRows
private theorem box12266_13_gram23_left_eq : splitChild? row12266Orientation.signs box12266_13_gram22_left 0 0 3 4 (95661427252294) false = box12266_13_gram23_left := by decide +kernel

private def box12266_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram22_left 0 0 3 4 (95661427252294) true).map Grid.toRows)
private def box12266_13_gram23_right : Option (Grid 12) := box12266_13_gram23_rightRows.map Grid.ofRows
private theorem box12266_13_gram23_right_eq : splitChild? row12266Orientation.signs box12266_13_gram22_left 0 0 3 4 (95661427252294) true = box12266_13_gram23_right := by decide +kernel

private def box12266_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram23_left.bind (run row12266Orientation.signs 4 0x7430706360434031))).map Grid.toRows)
private def box12266_13_gram24_run0 : Option (Grid 12) := box12266_13_gram24_run0Rows.map Grid.ofRows
private theorem box12266_13_gram24_run0_eq : (box12266_13_gram23_left.bind (run row12266Orientation.signs 4 0x7430706360434031)) = box12266_13_gram24_run0 := by decide +kernel

private theorem box12266_13_gram24_run : box12266_13_gram23_left.bind (run row12266Orientation.signs 4 0x7430706360434031) = box12266_13_gram24_run0 :=
  box12266_13_gram24_run0_eq

private def box12266_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram24_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box12266_13_gram24_left : Option (Grid 12) := box12266_13_gram24_leftRows.map Grid.ofRows
private theorem box12266_13_gram24_left_eq : splitChild? row12266Orientation.signs box12266_13_gram24_run0 0 0 4 6 (-186300274118918) false = box12266_13_gram24_left := by decide +kernel

private def box12266_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram24_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box12266_13_gram24_right : Option (Grid 12) := box12266_13_gram24_rightRows.map Grid.ofRows
private theorem box12266_13_gram24_right_eq : splitChild? row12266Orientation.signs box12266_13_gram24_run0 0 0 4 6 (-186300274118918) true = box12266_13_gram24_right := by decide +kernel

private def box12266_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram24_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964))).map Grid.toRows)
private def box12266_13_gram25_run0 : Option (Grid 12) := box12266_13_gram25_run0Rows.map Grid.ofRows
private theorem box12266_13_gram25_run0_eq : (box12266_13_gram24_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964)) = box12266_13_gram25_run0 := by decide +kernel

private theorem box12266_13_gram25_run : box12266_13_gram24_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964) = box12266_13_gram25_run0 :=
  box12266_13_gram25_run0_eq

private def box12266_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram25_run0 0 0 3 6 (49564264991083) false).map Grid.toRows)
private def box12266_13_gram25_left : Option (Grid 12) := box12266_13_gram25_leftRows.map Grid.ofRows
private theorem box12266_13_gram25_left_eq : splitChild? row12266Orientation.signs box12266_13_gram25_run0 0 0 3 6 (49564264991083) false = box12266_13_gram25_left := by decide +kernel

private def box12266_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram25_run0 0 0 3 6 (49564264991083) true).map Grid.toRows)
private def box12266_13_gram25_right : Option (Grid 12) := box12266_13_gram25_rightRows.map Grid.ofRows
private theorem box12266_13_gram25_right_eq : splitChild? row12266Orientation.signs box12266_13_gram25_run0 0 0 3 6 (49564264991083) true = box12266_13_gram25_right := by decide +kernel

private def box12266_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram25_left.bind (run row12266Orientation.signs 2 0x40737063))).map Grid.toRows)
private def box12266_13_gram26_run0 : Option (Grid 12) := box12266_13_gram26_run0Rows.map Grid.ofRows
private theorem box12266_13_gram26_run0_eq : (box12266_13_gram25_left.bind (run row12266Orientation.signs 2 0x40737063)) = box12266_13_gram26_run0 := by decide +kernel

private theorem box12266_13_gram26_run : box12266_13_gram25_left.bind (run row12266Orientation.signs 2 0x40737063) = box12266_13_gram26_run0 :=
  box12266_13_gram26_run0_eq

def box12266_13_gram26 : Tree 12 := .close 2 0x40737063
private theorem box12266_13_gram26_checked : box12266_13_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram26_run (by decide +kernel)

private def box12266_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram25_right.bind (run row12266Orientation.signs 16 0xa04343a2a342a04232404296a3764276a0769274726342637063604360323240))).map Grid.toRows)
private def box12266_13_gram27_run0 : Option (Grid 12) := box12266_13_gram27_run0Rows.map Grid.ofRows
private theorem box12266_13_gram27_run0_eq : (box12266_13_gram25_right.bind (run row12266Orientation.signs 16 0xa04343a2a342a04232404296a3764276a0769274726342637063604360323240)) = box12266_13_gram27_run0 := by decide +kernel

private theorem box12266_13_gram27_run : box12266_13_gram25_right.bind (run row12266Orientation.signs 16 0xa04343a2a342a04232404296a3764276a0769274726342637063604360323240) = box12266_13_gram27_run0 :=
  box12266_13_gram27_run0_eq

def box12266_13_gram27 : Tree 12 := .close 16 0xa04343a2a342a04232404296a3764276a0769274726342637063604360323240
private theorem box12266_13_gram27_checked : box12266_13_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram27_run (by decide +kernel)

def box12266_13_gram25 : Tree 12 := .split 5 0x429674a692a6a796a964 3 6 (49564264991083) box12266_13_gram26 box12266_13_gram27
private theorem box12266_13_gram25_checked : box12266_13_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram25_run box12266_13_gram25_left_eq box12266_13_gram25_right_eq box12266_13_gram26_checked box12266_13_gram27_checked

private def box12266_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram24_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964))).map Grid.toRows)
private def box12266_13_gram28_run0 : Option (Grid 12) := box12266_13_gram28_run0Rows.map Grid.ofRows
private theorem box12266_13_gram28_run0_eq : (box12266_13_gram24_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964)) = box12266_13_gram28_run0 := by decide +kernel

private theorem box12266_13_gram28_run : box12266_13_gram24_right.bind (run row12266Orientation.signs 4 0x704374a6a794a964) = box12266_13_gram28_run0 :=
  box12266_13_gram28_run0_eq

def box12266_13_gram28 : Tree 12 := .close 4 0x704374a6a794a964
private theorem box12266_13_gram28_checked : box12266_13_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram28_run (by decide +kernel)

def box12266_13_gram24 : Tree 12 := .split 4 0x7430706360434031 4 6 (-186300274118918) box12266_13_gram25 box12266_13_gram28
private theorem box12266_13_gram24_checked : box12266_13_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram24_run box12266_13_gram24_left_eq box12266_13_gram24_right_eq box12266_13_gram25_checked box12266_13_gram28_checked

private def box12266_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram23_right.bind (run row12266Orientation.signs 29 0x423140313240213043104263706360436032403132404231213043104263403132404310a3414231403132402130431042314031324043104031))).map Grid.toRows)
private def box12266_13_gram29_run0 : Option (Grid 12) := box12266_13_gram29_run0Rows.map Grid.ofRows
private theorem box12266_13_gram29_run0_eq : (box12266_13_gram23_right.bind (run row12266Orientation.signs 29 0x423140313240213043104263706360436032403132404231213043104263403132404310a3414231403132402130431042314031324043104031)) = box12266_13_gram29_run0 := by decide +kernel

private theorem box12266_13_gram29_run : box12266_13_gram23_right.bind (run row12266Orientation.signs 29 0x423140313240213043104263706360436032403132404231213043104263403132404310a3414231403132402130431042314031324043104031) = box12266_13_gram29_run0 :=
  box12266_13_gram29_run0_eq

private def box12266_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram29_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box12266_13_gram29_left : Option (Grid 12) := box12266_13_gram29_leftRows.map Grid.ofRows
private theorem box12266_13_gram29_left_eq : splitChild? row12266Orientation.signs box12266_13_gram29_run0 0 0 4 6 (-186300274118918) false = box12266_13_gram29_left := by decide +kernel

private def box12266_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram29_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box12266_13_gram29_right : Option (Grid 12) := box12266_13_gram29_rightRows.map Grid.ofRows
private theorem box12266_13_gram29_right_eq : splitChild? row12266Orientation.signs box12266_13_gram29_run0 0 0 4 6 (-186300274118918) true = box12266_13_gram29_right := by decide +kernel

private def box12266_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram29_left.bind (run row12266Orientation.signs 32 0xa2717240a1402140a19774a6a0767094917472a342a360a3a27371432143a972a372a742a342a0424231724032407430213074a64296a0767094927472639062a742603242313240743021304296709472639062603242314031324074302130431072a974a692a6a7964296a9647063604342314031324021304310))).map Grid.toRows)
private def box12266_13_gram30_run0 : Option (Grid 12) := box12266_13_gram30_run0Rows.map Grid.ofRows
private theorem box12266_13_gram30_run0_eq : (box12266_13_gram29_left.bind (run row12266Orientation.signs 32 0xa2717240a1402140a19774a6a0767094917472a342a360a3a27371432143a972a372a742a342a0424231724032407430213074a64296a0767094927472639062a742603242313240743021304296709472639062603242314031324074302130431072a974a692a6a7964296a9647063604342314031324021304310)) = box12266_13_gram30_run0 := by decide +kernel

private def box12266_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram30_run0.bind (run row12266Orientation.signs 30 0xa2717240a1402140a19774a6a0767094917472a342a360a3a27371432143a972a372a742a342a0424231724032407430213074a64296a07670949274))).map Grid.toRows)
private def box12266_13_gram30_run32 : Option (Grid 12) := box12266_13_gram30_run32Rows.map Grid.ofRows
private theorem box12266_13_gram30_run32_eq : (box12266_13_gram30_run0.bind (run row12266Orientation.signs 30 0xa2717240a1402140a19774a6a0767094917472a342a360a3a27371432143a972a372a742a342a0424231724032407430213074a64296a07670949274)) = box12266_13_gram30_run32 := by decide +kernel

private theorem box12266_13_gram30_run : box12266_13_gram29_left.bind (run row12266Orientation.signs 62 0xa2717240a1402140a19774a6a0767094917472a342a360a3a27371432143a972a372a742a342a0424231724032407430213074a64296a0767094927472639062a742603242313240743021304296709472639062603242314031324074302130431072a974a692a6a7964296a9647063604342314031324021304310) = box12266_13_gram30_run32 :=
  run_from_eq row12266Orientation.signs 32 30 0xa2717240a1402140a19774a6a0767094917472a342a360a3a27371432143a972a372a742a342a0424231724032407430213074a64296a0767094927472639062a742603242313240743021304296709472639062603242314031324074302130431072a974a692a6a7964296a9647063604342314031324021304310 box12266_13_gram30_run0_eq (box12266_13_gram30_run32_eq)

def box12266_13_gram30 : Tree 12 := .close 62 0xa2717240a1402140a19774a6a0767094917472a342a360a3a27371432143a972a372a742a342a0424231724032407430213074a64296a0767094927472639062a742603242313240743021304296709472639062603242314031324074302130431072a974a692a6a7964296a9647063604342314031324021304310
private theorem box12266_13_gram30_checked : box12266_13_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram30_run (by decide +kernel)

private def box12266_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram29_right.bind (run row12266Orientation.signs 15 0x7432427172403240743074a6429692a4a794a96472634263706360437430))).map Grid.toRows)
private def box12266_13_gram31_run0 : Option (Grid 12) := box12266_13_gram31_run0Rows.map Grid.ofRows
private theorem box12266_13_gram31_run0_eq : (box12266_13_gram29_right.bind (run row12266Orientation.signs 15 0x7432427172403240743074a6429692a4a794a96472634263706360437430)) = box12266_13_gram31_run0 := by decide +kernel

private theorem box12266_13_gram31_run : box12266_13_gram29_right.bind (run row12266Orientation.signs 15 0x7432427172403240743074a6429692a4a794a96472634263706360437430) = box12266_13_gram31_run0 :=
  box12266_13_gram31_run0_eq

def box12266_13_gram31 : Tree 12 := .close 15 0x7432427172403240743074a6429692a4a794a96472634263706360437430
private theorem box12266_13_gram31_checked : box12266_13_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram31_run (by decide +kernel)

def box12266_13_gram29 : Tree 12 := .split 29 0x423140313240213043104263706360436032403132404231213043104263403132404310a3414231403132402130431042314031324043104031 4 6 (-186300274118918) box12266_13_gram30 box12266_13_gram31
private theorem box12266_13_gram29_checked : box12266_13_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram29_run box12266_13_gram29_left_eq box12266_13_gram29_right_eq box12266_13_gram30_checked box12266_13_gram31_checked

def box12266_13_gram23 : Tree 12 := .split 0 0x0 3 4 (95661427252294) box12266_13_gram24 box12266_13_gram29
private theorem box12266_13_gram23_checked : box12266_13_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram23_run box12266_13_gram23_left_eq box12266_13_gram23_right_eq box12266_13_gram24_checked box12266_13_gram29_checked

private def box12266_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram22_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_13_gram32_run0 : Option (Grid 12) := box12266_13_gram32_run0Rows.map Grid.ofRows
private theorem box12266_13_gram32_run0_eq : (box12266_13_gram22_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_13_gram32_run0 := by decide +kernel

private theorem box12266_13_gram32_run : box12266_13_gram22_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_13_gram32_run0 :=
  box12266_13_gram32_run0_eq

private def box12266_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram32_run0 0 0 3 4 (95661427252294) false).map Grid.toRows)
private def box12266_13_gram32_left : Option (Grid 12) := box12266_13_gram32_leftRows.map Grid.ofRows
private theorem box12266_13_gram32_left_eq : splitChild? row12266Orientation.signs box12266_13_gram32_run0 0 0 3 4 (95661427252294) false = box12266_13_gram32_left := by decide +kernel

private def box12266_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram32_run0 0 0 3 4 (95661427252294) true).map Grid.toRows)
private def box12266_13_gram32_right : Option (Grid 12) := box12266_13_gram32_rightRows.map Grid.ofRows
private theorem box12266_13_gram32_right_eq : splitChild? row12266Orientation.signs box12266_13_gram32_run0 0 0 3 4 (95661427252294) true = box12266_13_gram32_right := by decide +kernel

private def box12266_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram32_left.bind (run row12266Orientation.signs 32 0xa34232404296a376927442a3a342a7327432324074a6a37642a3a342a73242312130a3767263a7323240a3767263a342a7324231324021307263a3424231324021304276a394726340313240))).map Grid.toRows)
private def box12266_13_gram33_run0 : Option (Grid 12) := box12266_13_gram33_run0Rows.map Grid.ofRows
private theorem box12266_13_gram33_run0_eq : (box12266_13_gram32_left.bind (run row12266Orientation.signs 32 0xa34232404296a376927442a3a342a7327432324074a6a37642a3a342a73242312130a3767263a7323240a3767263a342a7324231324021307263a3424231324021304276a394726340313240)) = box12266_13_gram33_run0 := by decide +kernel

private def box12266_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram33_run0.bind (run row12266Orientation.signs 6 0xa34232404296a376927442a3))).map Grid.toRows)
private def box12266_13_gram33_run32 : Option (Grid 12) := box12266_13_gram33_run32Rows.map Grid.ofRows
private theorem box12266_13_gram33_run32_eq : (box12266_13_gram33_run0.bind (run row12266Orientation.signs 6 0xa34232404296a376927442a3)) = box12266_13_gram33_run32 := by decide +kernel

private theorem box12266_13_gram33_run : box12266_13_gram32_left.bind (run row12266Orientation.signs 38 0xa34232404296a376927442a3a342a7327432324074a6a37642a3a342a73242312130a3767263a7323240a3767263a342a7324231324021307263a3424231324021304276a394726340313240) = box12266_13_gram33_run32 :=
  run_from_eq row12266Orientation.signs 32 6 0xa34232404296a376927442a3a342a7327432324074a6a37642a3a342a73242312130a3767263a7323240a3767263a342a7324231324021307263a3424231324021304276a394726340313240 box12266_13_gram33_run0_eq (box12266_13_gram33_run32_eq)

def box12266_13_gram33 : Tree 12 := .close 38 0xa34232404296a376927442a3a342a7327432324074a6a37642a3a342a73242312130a3767263a7323240a3767263a342a7324231324021307263a3424231324021304276a394726340313240
private theorem box12266_13_gram33_checked : box12266_13_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram33_run (by decide +kernel)

private def box12266_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram32_right.bind (run row12266Orientation.signs 32 0xa043a342a042324043104296a376927442a3a732743240313240431074a64296a3769243a342a7324231324021307263a34242314031324021304310a39442314031324043104031))).map Grid.toRows)
private def box12266_13_gram34_run0 : Option (Grid 12) := box12266_13_gram34_run0Rows.map Grid.ofRows
private theorem box12266_13_gram34_run0_eq : (box12266_13_gram32_right.bind (run row12266Orientation.signs 32 0xa043a342a042324043104296a376927442a3a732743240313240431074a64296a3769243a342a7324231324021307263a34242314031324021304310a39442314031324043104031)) = box12266_13_gram34_run0 := by decide +kernel

private def box12266_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram34_run0.bind (run row12266Orientation.signs 4 0xa043a342a0423240))).map Grid.toRows)
private def box12266_13_gram34_run32 : Option (Grid 12) := box12266_13_gram34_run32Rows.map Grid.ofRows
private theorem box12266_13_gram34_run32_eq : (box12266_13_gram34_run0.bind (run row12266Orientation.signs 4 0xa043a342a0423240)) = box12266_13_gram34_run32 := by decide +kernel

private theorem box12266_13_gram34_run : box12266_13_gram32_right.bind (run row12266Orientation.signs 36 0xa043a342a042324043104296a376927442a3a732743240313240431074a64296a3769243a342a7324231324021307263a34242314031324021304310a39442314031324043104031) = box12266_13_gram34_run32 :=
  run_from_eq row12266Orientation.signs 32 4 0xa043a342a042324043104296a376927442a3a732743240313240431074a64296a3769243a342a7324231324021307263a34242314031324021304310a39442314031324043104031 box12266_13_gram34_run0_eq (box12266_13_gram34_run32_eq)

def box12266_13_gram34 : Tree 12 := .close 36 0xa043a342a042324043104296a376927442a3a732743240313240431074a64296a3769243a342a7324231324021307263a34242314031324021304310a39442314031324043104031
private theorem box12266_13_gram34_checked : box12266_13_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram34_run (by decide +kernel)

def box12266_13_gram32 : Tree 12 := .split 2 0x93a6a376 3 4 (95661427252294) box12266_13_gram33 box12266_13_gram34
private theorem box12266_13_gram32_checked : box12266_13_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram32_run box12266_13_gram32_left_eq box12266_13_gram32_right_eq box12266_13_gram33_checked box12266_13_gram34_checked

def box12266_13_gram22 : Tree 12 := .split 4 0x429674a692a6a964 3 6 (71446237879838) box12266_13_gram23 box12266_13_gram32
private theorem box12266_13_gram22_checked : box12266_13_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram22_run box12266_13_gram22_left_eq box12266_13_gram22_right_eq box12266_13_gram23_checked box12266_13_gram32_checked

private def box12266_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram21_right.bind (run row12266Orientation.signs 2 0x74a6a964))).map Grid.toRows)
private def box12266_13_gram35_run0 : Option (Grid 12) := box12266_13_gram35_run0Rows.map Grid.ofRows
private theorem box12266_13_gram35_run0_eq : (box12266_13_gram21_right.bind (run row12266Orientation.signs 2 0x74a6a964)) = box12266_13_gram35_run0 := by decide +kernel

private theorem box12266_13_gram35_run : box12266_13_gram21_right.bind (run row12266Orientation.signs 2 0x74a6a964) = box12266_13_gram35_run0 :=
  box12266_13_gram35_run0_eq

private def box12266_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram35_run0 0 0 3 6 (71446237879838) false).map Grid.toRows)
private def box12266_13_gram35_left : Option (Grid 12) := box12266_13_gram35_leftRows.map Grid.ofRows
private theorem box12266_13_gram35_left_eq : splitChild? row12266Orientation.signs box12266_13_gram35_run0 0 0 3 6 (71446237879838) false = box12266_13_gram35_left := by decide +kernel

private def box12266_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram35_run0 0 0 3 6 (71446237879838) true).map Grid.toRows)
private def box12266_13_gram35_right : Option (Grid 12) := box12266_13_gram35_rightRows.map Grid.ofRows
private theorem box12266_13_gram35_right_eq : splitChild? row12266Orientation.signs box12266_13_gram35_run0 0 0 3 6 (71446237879838) true = box12266_13_gram35_right := by decide +kernel

private def box12266_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram35_left.bind (run row12266Orientation.signs 7 0x74a6a79474a6a794743070636043))).map Grid.toRows)
private def box12266_13_gram36_run0 : Option (Grid 12) := box12266_13_gram36_run0Rows.map Grid.ofRows
private theorem box12266_13_gram36_run0_eq : (box12266_13_gram35_left.bind (run row12266Orientation.signs 7 0x74a6a79474a6a794743070636043)) = box12266_13_gram36_run0 := by decide +kernel

private theorem box12266_13_gram36_run : box12266_13_gram35_left.bind (run row12266Orientation.signs 7 0x74a6a79474a6a794743070636043) = box12266_13_gram36_run0 :=
  box12266_13_gram36_run0_eq

private def box12266_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram36_run0 0 0 3 4 (95661427252294) false).map Grid.toRows)
private def box12266_13_gram36_left : Option (Grid 12) := box12266_13_gram36_leftRows.map Grid.ofRows
private theorem box12266_13_gram36_left_eq : splitChild? row12266Orientation.signs box12266_13_gram36_run0 0 0 3 4 (95661427252294) false = box12266_13_gram36_left := by decide +kernel

private def box12266_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram36_run0 0 0 3 4 (95661427252294) true).map Grid.toRows)
private def box12266_13_gram36_right : Option (Grid 12) := box12266_13_gram36_rightRows.map Grid.ofRows
private theorem box12266_13_gram36_right_eq : splitChild? row12266Orientation.signs box12266_13_gram36_run0 0 0 3 4 (95661427252294) true = box12266_13_gram36_right := by decide +kernel

private def box12266_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram36_left.bind (run row12266Orientation.signs 1 0x7043))).map Grid.toRows)
private def box12266_13_gram37_run0 : Option (Grid 12) := box12266_13_gram37_run0Rows.map Grid.ofRows
private theorem box12266_13_gram37_run0_eq : (box12266_13_gram36_left.bind (run row12266Orientation.signs 1 0x7043)) = box12266_13_gram37_run0 := by decide +kernel

private theorem box12266_13_gram37_run : box12266_13_gram36_left.bind (run row12266Orientation.signs 1 0x7043) = box12266_13_gram37_run0 :=
  box12266_13_gram37_run0_eq

def box12266_13_gram37 : Tree 12 := .close 1 0x7043
private theorem box12266_13_gram37_checked : box12266_13_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram37_run (by decide +kernel)

private def box12266_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram36_right.bind (run row12266Orientation.signs 4 0x6073704360434031))).map Grid.toRows)
private def box12266_13_gram38_run0 : Option (Grid 12) := box12266_13_gram38_run0Rows.map Grid.ofRows
private theorem box12266_13_gram38_run0_eq : (box12266_13_gram36_right.bind (run row12266Orientation.signs 4 0x6073704360434031)) = box12266_13_gram38_run0 := by decide +kernel

private theorem box12266_13_gram38_run : box12266_13_gram36_right.bind (run row12266Orientation.signs 4 0x6073704360434031) = box12266_13_gram38_run0 :=
  box12266_13_gram38_run0_eq

def box12266_13_gram38 : Tree 12 := .close 4 0x6073704360434031
private theorem box12266_13_gram38_checked : box12266_13_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram38_run (by decide +kernel)

def box12266_13_gram36 : Tree 12 := .split 7 0x74a6a79474a6a794743070636043 3 4 (95661427252294) box12266_13_gram37 box12266_13_gram38
private theorem box12266_13_gram36_checked : box12266_13_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram36_run box12266_13_gram36_left_eq box12266_13_gram36_right_eq box12266_13_gram37_checked box12266_13_gram38_checked

private theorem box12266_13_gram39_run : box12266_13_gram35_right.bind (run row12266Orientation.signs 0 0x0) = box12266_13_gram35_right :=
  run_from_zero row12266Orientation.signs 0 box12266_13_gram35_right

private def box12266_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram35_right 0 0 3 4 (95661427252294) false).map Grid.toRows)
private def box12266_13_gram39_left : Option (Grid 12) := box12266_13_gram39_leftRows.map Grid.ofRows
private theorem box12266_13_gram39_left_eq : splitChild? row12266Orientation.signs box12266_13_gram35_right 0 0 3 4 (95661427252294) false = box12266_13_gram39_left := by decide +kernel

private def box12266_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram35_right 0 0 3 4 (95661427252294) true).map Grid.toRows)
private def box12266_13_gram39_right : Option (Grid 12) := box12266_13_gram39_rightRows.map Grid.ofRows
private theorem box12266_13_gram39_right_eq : splitChild? row12266Orientation.signs box12266_13_gram35_right 0 0 3 4 (95661427252294) true = box12266_13_gram39_right := by decide +kernel

private def box12266_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram39_left.bind (run row12266Orientation.signs 2 0xa3944031))).map Grid.toRows)
private def box12266_13_gram40_run0 : Option (Grid 12) := box12266_13_gram40_run0Rows.map Grid.ofRows
private theorem box12266_13_gram40_run0_eq : (box12266_13_gram39_left.bind (run row12266Orientation.signs 2 0xa3944031)) = box12266_13_gram40_run0 := by decide +kernel

private theorem box12266_13_gram40_run : box12266_13_gram39_left.bind (run row12266Orientation.signs 2 0xa3944031) = box12266_13_gram40_run0 :=
  box12266_13_gram40_run0_eq

private def box12266_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram40_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box12266_13_gram40_left : Option (Grid 12) := box12266_13_gram40_leftRows.map Grid.ofRows
private theorem box12266_13_gram40_left_eq : splitChild? row12266Orientation.signs box12266_13_gram40_run0 0 0 4 6 (-140980850685607) false = box12266_13_gram40_left := by decide +kernel

private def box12266_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram40_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box12266_13_gram40_right : Option (Grid 12) := box12266_13_gram40_rightRows.map Grid.ofRows
private theorem box12266_13_gram40_right_eq : splitChild? row12266Orientation.signs box12266_13_gram40_run0 0 0 4 6 (-140980850685607) true = box12266_13_gram40_right := by decide +kernel

private def box12266_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram40_left.bind (run row12266Orientation.signs 17 0xa243423132402130a376427663a4a3647263426332404296a37674a692a6a796a964))).map Grid.toRows)
private def box12266_13_gram41_run0 : Option (Grid 12) := box12266_13_gram41_run0Rows.map Grid.ofRows
private theorem box12266_13_gram41_run0_eq : (box12266_13_gram40_left.bind (run row12266Orientation.signs 17 0xa243423132402130a376427663a4a3647263426332404296a37674a692a6a796a964)) = box12266_13_gram41_run0 := by decide +kernel

private theorem box12266_13_gram41_run : box12266_13_gram40_left.bind (run row12266Orientation.signs 17 0xa243423132402130a376427663a4a3647263426332404296a37674a692a6a796a964) = box12266_13_gram41_run0 :=
  box12266_13_gram41_run0_eq

def box12266_13_gram41 : Tree 12 := .close 17 0xa243423132402130a376427663a4a3647263426332404296a37674a692a6a796a964
private theorem box12266_13_gram41_checked : box12266_13_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram41_run (by decide +kernel)

private def box12266_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram40_right.bind (run row12266Orientation.signs 7 0xa376a794a3646340743070636043))).map Grid.toRows)
private def box12266_13_gram42_run0 : Option (Grid 12) := box12266_13_gram42_run0Rows.map Grid.ofRows
private theorem box12266_13_gram42_run0_eq : (box12266_13_gram40_right.bind (run row12266Orientation.signs 7 0xa376a794a3646340743070636043)) = box12266_13_gram42_run0 := by decide +kernel

private theorem box12266_13_gram42_run : box12266_13_gram40_right.bind (run row12266Orientation.signs 7 0xa376a794a3646340743070636043) = box12266_13_gram42_run0 :=
  box12266_13_gram42_run0_eq

def box12266_13_gram42 : Tree 12 := .close 7 0xa376a794a3646340743070636043
private theorem box12266_13_gram42_checked : box12266_13_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram42_run (by decide +kernel)

def box12266_13_gram40 : Tree 12 := .split 2 0xa3944031 4 6 (-140980850685607) box12266_13_gram41 box12266_13_gram42
private theorem box12266_13_gram40_checked : box12266_13_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram40_run box12266_13_gram40_left_eq box12266_13_gram40_right_eq box12266_13_gram41_checked box12266_13_gram42_checked

private def box12266_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram39_right.bind (run row12266Orientation.signs 5 0x40314310403143104031))).map Grid.toRows)
private def box12266_13_gram43_run0 : Option (Grid 12) := box12266_13_gram43_run0Rows.map Grid.ofRows
private theorem box12266_13_gram43_run0_eq : (box12266_13_gram39_right.bind (run row12266Orientation.signs 5 0x40314310403143104031)) = box12266_13_gram43_run0 := by decide +kernel

private theorem box12266_13_gram43_run : box12266_13_gram39_right.bind (run row12266Orientation.signs 5 0x40314310403143104031) = box12266_13_gram43_run0 :=
  box12266_13_gram43_run0_eq

private def box12266_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram43_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box12266_13_gram43_left : Option (Grid 12) := box12266_13_gram43_leftRows.map Grid.ofRows
private theorem box12266_13_gram43_left_eq : splitChild? row12266Orientation.signs box12266_13_gram43_run0 0 0 4 6 (-140980850685607) false = box12266_13_gram43_left := by decide +kernel

private def box12266_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram43_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box12266_13_gram43_right : Option (Grid 12) := box12266_13_gram43_rightRows.map Grid.ofRows
private theorem box12266_13_gram43_right_eq : splitChild? row12266Orientation.signs box12266_13_gram43_run0 0 0 4 6 (-140980850685607) true = box12266_13_gram43_right := by decide +kernel

private def box12266_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram43_left.bind (run row12266Orientation.signs 32 0x207472a3a273a7637043a372a742a34270427432423172403240743021304296726370639243604360324231324093a64296a376936440314310421074a692a6a796a96440314310))).map Grid.toRows)
private def box12266_13_gram44_run0 : Option (Grid 12) := box12266_13_gram44_run0Rows.map Grid.ofRows
private theorem box12266_13_gram44_run0_eq : (box12266_13_gram43_left.bind (run row12266Orientation.signs 32 0x207472a3a273a7637043a372a742a34270427432423172403240743021304296726370639243604360324231324093a64296a376936440314310421074a692a6a796a96440314310)) = box12266_13_gram44_run0 := by decide +kernel

private def box12266_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram44_run0.bind (run row12266Orientation.signs 4 0x207472a3a273a763))).map Grid.toRows)
private def box12266_13_gram44_run32 : Option (Grid 12) := box12266_13_gram44_run32Rows.map Grid.ofRows
private theorem box12266_13_gram44_run32_eq : (box12266_13_gram44_run0.bind (run row12266Orientation.signs 4 0x207472a3a273a763)) = box12266_13_gram44_run32 := by decide +kernel

private theorem box12266_13_gram44_run : box12266_13_gram43_left.bind (run row12266Orientation.signs 36 0x207472a3a273a7637043a372a742a34270427432423172403240743021304296726370639243604360324231324093a64296a376936440314310421074a692a6a796a96440314310) = box12266_13_gram44_run32 :=
  run_from_eq row12266Orientation.signs 32 4 0x207472a3a273a7637043a372a742a34270427432423172403240743021304296726370639243604360324231324093a64296a376936440314310421074a692a6a796a96440314310 box12266_13_gram44_run0_eq (box12266_13_gram44_run32_eq)

def box12266_13_gram44 : Tree 12 := .close 36 0x207472a3a273a7637043a372a742a34270427432423172403240743021304296726370639243604360324231324093a64296a376936440314310421074a692a6a796a96440314310
private theorem box12266_13_gram44_checked : box12266_13_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram44_run (by decide +kernel)

private def box12266_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram43_right.bind (run row12266Orientation.signs 4 0x6340604340314310))).map Grid.toRows)
private def box12266_13_gram45_run0 : Option (Grid 12) := box12266_13_gram45_run0Rows.map Grid.ofRows
private theorem box12266_13_gram45_run0_eq : (box12266_13_gram43_right.bind (run row12266Orientation.signs 4 0x6340604340314310)) = box12266_13_gram45_run0 := by decide +kernel

private theorem box12266_13_gram45_run : box12266_13_gram43_right.bind (run row12266Orientation.signs 4 0x6340604340314310) = box12266_13_gram45_run0 :=
  box12266_13_gram45_run0_eq

def box12266_13_gram45 : Tree 12 := .close 4 0x6340604340314310
private theorem box12266_13_gram45_checked : box12266_13_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram45_run (by decide +kernel)

def box12266_13_gram43 : Tree 12 := .split 5 0x40314310403143104031 4 6 (-140980850685607) box12266_13_gram44 box12266_13_gram45
private theorem box12266_13_gram43_checked : box12266_13_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram43_run box12266_13_gram43_left_eq box12266_13_gram43_right_eq box12266_13_gram44_checked box12266_13_gram45_checked

def box12266_13_gram39 : Tree 12 := .split 0 0x0 3 4 (95661427252294) box12266_13_gram40 box12266_13_gram43
private theorem box12266_13_gram39_checked : box12266_13_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram39_run box12266_13_gram39_left_eq box12266_13_gram39_right_eq box12266_13_gram40_checked box12266_13_gram43_checked

def box12266_13_gram35 : Tree 12 := .split 2 0x74a6a964 3 6 (71446237879838) box12266_13_gram36 box12266_13_gram39
private theorem box12266_13_gram35_checked : box12266_13_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram35_run box12266_13_gram35_left_eq box12266_13_gram35_right_eq box12266_13_gram36_checked box12266_13_gram39_checked

def box12266_13_gram21 : Tree 12 := .split 1 0x4031 4 6 (-163640562402262) box12266_13_gram22 box12266_13_gram35
private theorem box12266_13_gram21_checked : box12266_13_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram21_run box12266_13_gram21_left_eq box12266_13_gram21_right_eq box12266_13_gram22_checked box12266_13_gram35_checked

def box12266_13_gram3 : Tree 12 := .split 0 0x0 3 4 (73001715535639) box12266_13_gram4 box12266_13_gram21
private theorem box12266_13_gram3_checked : box12266_13_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram3_run box12266_13_gram3_left_eq box12266_13_gram3_right_eq box12266_13_gram4_checked box12266_13_gram21_checked

private def box12266_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram2_right.bind (run row12266Orientation.signs 2 0x93766083))).map Grid.toRows)
private def box12266_13_gram46_run0 : Option (Grid 12) := box12266_13_gram46_run0Rows.map Grid.ofRows
private theorem box12266_13_gram46_run0_eq : (box12266_13_gram2_right.bind (run row12266Orientation.signs 2 0x93766083)) = box12266_13_gram46_run0 := by decide +kernel

private theorem box12266_13_gram46_run : box12266_13_gram2_right.bind (run row12266Orientation.signs 2 0x93766083) = box12266_13_gram46_run0 :=
  box12266_13_gram46_run0_eq

private def box12266_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram46_run0 0 0 3 4 (73001715535639) false).map Grid.toRows)
private def box12266_13_gram46_left : Option (Grid 12) := box12266_13_gram46_leftRows.map Grid.ofRows
private theorem box12266_13_gram46_left_eq : splitChild? row12266Orientation.signs box12266_13_gram46_run0 0 0 3 4 (73001715535639) false = box12266_13_gram46_left := by decide +kernel

private def box12266_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram46_run0 0 0 3 4 (73001715535639) true).map Grid.toRows)
private def box12266_13_gram46_right : Option (Grid 12) := box12266_13_gram46_rightRows.map Grid.ofRows
private theorem box12266_13_gram46_right_eq : splitChild? row12266Orientation.signs box12266_13_gram46_run0 0 0 3 4 (73001715535639) true = box12266_13_gram46_right := by decide +kernel

private def box12266_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram46_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_13_gram47_run0 : Option (Grid 12) := box12266_13_gram47_run0Rows.map Grid.ofRows
private theorem box12266_13_gram47_run0_eq : (box12266_13_gram46_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_13_gram47_run0 := by decide +kernel

private theorem box12266_13_gram47_run : box12266_13_gram46_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_13_gram47_run0 :=
  box12266_13_gram47_run0_eq

private def box12266_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram47_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box12266_13_gram47_left : Option (Grid 12) := box12266_13_gram47_leftRows.map Grid.ofRows
private theorem box12266_13_gram47_left_eq : splitChild? row12266Orientation.signs box12266_13_gram47_run0 0 0 4 6 (-163640562402262) false = box12266_13_gram47_left := by decide +kernel

private def box12266_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram47_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box12266_13_gram47_right : Option (Grid 12) := box12266_13_gram47_rightRows.map Grid.ofRows
private theorem box12266_13_gram47_right_eq : splitChild? row12266Orientation.signs box12266_13_gram47_run0 0 0 4 6 (-163640562402262) true = box12266_13_gram47_right := by decide +kernel

private def box12266_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram47_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964))).map Grid.toRows)
private def box12266_13_gram48_run0 : Option (Grid 12) := box12266_13_gram48_run0Rows.map Grid.ofRows
private theorem box12266_13_gram48_run0_eq : (box12266_13_gram47_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964)) = box12266_13_gram48_run0 := by decide +kernel

private theorem box12266_13_gram48_run : box12266_13_gram47_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964) = box12266_13_gram48_run0 :=
  box12266_13_gram48_run0_eq

private def box12266_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram48_run0 0 0 3 6 (152991944150570) false).map Grid.toRows)
private def box12266_13_gram48_left : Option (Grid 12) := box12266_13_gram48_leftRows.map Grid.ofRows
private theorem box12266_13_gram48_left_eq : splitChild? row12266Orientation.signs box12266_13_gram48_run0 0 0 3 6 (152991944150570) false = box12266_13_gram48_left := by decide +kernel

private def box12266_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram48_run0 0 0 3 6 (152991944150570) true).map Grid.toRows)
private def box12266_13_gram48_right : Option (Grid 12) := box12266_13_gram48_rightRows.map Grid.ofRows
private theorem box12266_13_gram48_right_eq : splitChild? row12266Orientation.signs box12266_13_gram48_run0 0 0 3 6 (152991944150570) true = box12266_13_gram48_right := by decide +kernel

private def box12266_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram48_left.bind (run row12266Orientation.signs 26 0x4231432142302130321032a9439774a693a64296a37692a3a793a963a943213032a993a6a396a376a943a796a396a94393a6a376))).map Grid.toRows)
private def box12266_13_gram49_run0 : Option (Grid 12) := box12266_13_gram49_run0Rows.map Grid.ofRows
private theorem box12266_13_gram49_run0_eq : (box12266_13_gram48_left.bind (run row12266Orientation.signs 26 0x4231432142302130321032a9439774a693a64296a37692a3a793a963a943213032a993a6a396a376a943a796a396a94393a6a376)) = box12266_13_gram49_run0 := by decide +kernel

private theorem box12266_13_gram49_run : box12266_13_gram48_left.bind (run row12266Orientation.signs 26 0x4231432142302130321032a9439774a693a64296a37692a3a793a963a943213032a993a6a396a376a943a796a396a94393a6a376) = box12266_13_gram49_run0 :=
  box12266_13_gram49_run0_eq

def box12266_13_gram49 : Tree 12 := .close 26 0x4231432142302130321032a9439774a693a64296a37692a3a793a963a943213032a993a6a396a376a943a796a396a94393a6a376
private theorem box12266_13_gram49_checked : box12266_13_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram49_run (by decide +kernel)

private def box12266_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram48_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376))).map Grid.toRows)
private def box12266_13_gram50_run0 : Option (Grid 12) := box12266_13_gram50_run0Rows.map Grid.ofRows
private theorem box12266_13_gram50_run0_eq : (box12266_13_gram48_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376)) = box12266_13_gram50_run0 := by decide +kernel

private theorem box12266_13_gram50_run : box12266_13_gram48_right.bind (run row12266Orientation.signs 7 0xa396a376a793a94393a6a396a376) = box12266_13_gram50_run0 :=
  box12266_13_gram50_run0_eq

def box12266_13_gram50 : Tree 12 := .close 7 0xa396a376a793a94393a6a396a376
private theorem box12266_13_gram50_checked : box12266_13_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram50_run (by decide +kernel)

def box12266_13_gram48 : Tree 12 := .split 4 0xa796a3966394a964 3 6 (152991944150570) box12266_13_gram49 box12266_13_gram50
private theorem box12266_13_gram48_checked : box12266_13_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram48_run box12266_13_gram48_left_eq box12266_13_gram48_right_eq box12266_13_gram49_checked box12266_13_gram50_checked

private def box12266_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram47_right.bind (run row12266Orientation.signs 2 0x74a6a964))).map Grid.toRows)
private def box12266_13_gram51_run0 : Option (Grid 12) := box12266_13_gram51_run0Rows.map Grid.ofRows
private theorem box12266_13_gram51_run0_eq : (box12266_13_gram47_right.bind (run row12266Orientation.signs 2 0x74a6a964)) = box12266_13_gram51_run0 := by decide +kernel

private theorem box12266_13_gram51_run : box12266_13_gram47_right.bind (run row12266Orientation.signs 2 0x74a6a964) = box12266_13_gram51_run0 :=
  box12266_13_gram51_run0_eq

private def box12266_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram51_run0 0 0 3 6 (158956891551469) false).map Grid.toRows)
private def box12266_13_gram51_left : Option (Grid 12) := box12266_13_gram51_leftRows.map Grid.ofRows
private theorem box12266_13_gram51_left_eq : splitChild? row12266Orientation.signs box12266_13_gram51_run0 0 0 3 6 (158956891551469) false = box12266_13_gram51_left := by decide +kernel

private def box12266_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram51_run0 0 0 3 6 (158956891551469) true).map Grid.toRows)
private def box12266_13_gram51_right : Option (Grid 12) := box12266_13_gram51_rightRows.map Grid.ofRows
private theorem box12266_13_gram51_right_eq : splitChild? row12266Orientation.signs box12266_13_gram51_run0 0 0 3 6 (158956891551469) true = box12266_13_gram51_right := by decide +kernel

private def box12266_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram51_left.bind (run row12266Orientation.signs 4 0xa39493a6a394a376))).map Grid.toRows)
private def box12266_13_gram52_run0 : Option (Grid 12) := box12266_13_gram52_run0Rows.map Grid.ofRows
private theorem box12266_13_gram52_run0_eq : (box12266_13_gram51_left.bind (run row12266Orientation.signs 4 0xa39493a6a394a376)) = box12266_13_gram52_run0 := by decide +kernel

private theorem box12266_13_gram52_run : box12266_13_gram51_left.bind (run row12266Orientation.signs 4 0xa39493a6a394a376) = box12266_13_gram52_run0 :=
  box12266_13_gram52_run0_eq

private def box12266_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram52_run0 0 0 3 4 (50342003818983) false).map Grid.toRows)
private def box12266_13_gram52_left : Option (Grid 12) := box12266_13_gram52_leftRows.map Grid.ofRows
private theorem box12266_13_gram52_left_eq : splitChild? row12266Orientation.signs box12266_13_gram52_run0 0 0 3 4 (50342003818983) false = box12266_13_gram52_left := by decide +kernel

private def box12266_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram52_run0 0 0 3 4 (50342003818983) true).map Grid.toRows)
private def box12266_13_gram52_right : Option (Grid 12) := box12266_13_gram52_rightRows.map Grid.ofRows
private theorem box12266_13_gram52_right_eq : splitChild? row12266Orientation.signs box12266_13_gram52_run0 0 0 3 4 (50342003818983) true = box12266_13_gram52_right := by decide +kernel

private def box12266_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram52_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3))).map Grid.toRows)
private def box12266_13_gram53_run0 : Option (Grid 12) := box12266_13_gram53_run0Rows.map Grid.ofRows
private theorem box12266_13_gram53_run0_eq : (box12266_13_gram52_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3)) = box12266_13_gram53_run0 := by decide +kernel

private theorem box12266_13_gram53_run : box12266_13_gram52_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3) = box12266_13_gram53_run0 :=
  box12266_13_gram53_run0_eq

def box12266_13_gram53 : Tree 12 := .close 4 0x63a4a394a96464a3
private theorem box12266_13_gram53_checked : box12266_13_gram53.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram53_run (by decide +kernel)

private theorem box12266_13_gram54_run : box12266_13_gram52_right.bind (run row12266Orientation.signs 0 0x0) = box12266_13_gram52_right :=
  run_from_zero row12266Orientation.signs 0 box12266_13_gram52_right

private def box12266_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram52_right 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box12266_13_gram54_left : Option (Grid 12) := box12266_13_gram54_leftRows.map Grid.ofRows
private theorem box12266_13_gram54_left_eq : splitChild? row12266Orientation.signs box12266_13_gram52_right 0 0 4 6 (-140980850685607) false = box12266_13_gram54_left := by decide +kernel

private def box12266_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram52_right 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box12266_13_gram54_right : Option (Grid 12) := box12266_13_gram54_rightRows.map Grid.ofRows
private theorem box12266_13_gram54_right_eq : splitChild? row12266Orientation.signs box12266_13_gram52_right 0 0 4 6 (-140980850685607) true = box12266_13_gram54_right := by decide +kernel

private def box12266_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram54_left.bind (run row12266Orientation.signs 10 0x76a3a793a943974374a6a37693a4a794a394a964))).map Grid.toRows)
private def box12266_13_gram55_run0 : Option (Grid 12) := box12266_13_gram55_run0Rows.map Grid.ofRows
private theorem box12266_13_gram55_run0_eq : (box12266_13_gram54_left.bind (run row12266Orientation.signs 10 0x76a3a793a943974374a6a37693a4a794a394a964)) = box12266_13_gram55_run0 := by decide +kernel

private theorem box12266_13_gram55_run : box12266_13_gram54_left.bind (run row12266Orientation.signs 10 0x76a3a793a943974374a6a37693a4a794a394a964) = box12266_13_gram55_run0 :=
  box12266_13_gram55_run0_eq

def box12266_13_gram55 : Tree 12 := .close 10 0x76a3a793a943974374a6a37693a4a794a394a964
private theorem box12266_13_gram55_checked : box12266_13_gram55.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram55_run (by decide +kernel)

private def box12266_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram54_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964))).map Grid.toRows)
private def box12266_13_gram56_run0 : Option (Grid 12) := box12266_13_gram56_run0Rows.map Grid.ofRows
private theorem box12266_13_gram56_run0_eq : (box12266_13_gram54_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964)) = box12266_13_gram56_run0 := by decide +kernel

private theorem box12266_13_gram56_run : box12266_13_gram54_right.bind (run row12266Orientation.signs 4 0xa376a794a394a964) = box12266_13_gram56_run0 :=
  box12266_13_gram56_run0_eq

def box12266_13_gram56 : Tree 12 := .close 4 0xa376a794a394a964
private theorem box12266_13_gram56_checked : box12266_13_gram56.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram56_run (by decide +kernel)

def box12266_13_gram54 : Tree 12 := .split 0 0x0 4 6 (-140980850685607) box12266_13_gram55 box12266_13_gram56
private theorem box12266_13_gram54_checked : box12266_13_gram54.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram54_run box12266_13_gram54_left_eq box12266_13_gram54_right_eq box12266_13_gram55_checked box12266_13_gram56_checked

def box12266_13_gram52 : Tree 12 := .split 4 0xa39493a6a394a376 3 4 (50342003818983) box12266_13_gram53 box12266_13_gram54
private theorem box12266_13_gram52_checked : box12266_13_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram52_run box12266_13_gram52_left_eq box12266_13_gram52_right_eq box12266_13_gram53_checked box12266_13_gram54_checked

private def box12266_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram51_right.bind (run row12266Orientation.signs 26 0x427172614261724174212130321032a774a642969276a394a7327261726032606130213093a6a3763276a3947083608387637063))).map Grid.toRows)
private def box12266_13_gram57_run0 : Option (Grid 12) := box12266_13_gram57_run0Rows.map Grid.ofRows
private theorem box12266_13_gram57_run0_eq : (box12266_13_gram51_right.bind (run row12266Orientation.signs 26 0x427172614261724174212130321032a774a642969276a394a7327261726032606130213093a6a3763276a3947083608387637063)) = box12266_13_gram57_run0 := by decide +kernel

private theorem box12266_13_gram57_run : box12266_13_gram51_right.bind (run row12266Orientation.signs 26 0x427172614261724174212130321032a774a642969276a394a7327261726032606130213093a6a3763276a3947083608387637063) = box12266_13_gram57_run0 :=
  box12266_13_gram57_run0_eq

def box12266_13_gram57 : Tree 12 := .close 26 0x427172614261724174212130321032a774a642969276a394a7327261726032606130213093a6a3763276a3947083608387637063
private theorem box12266_13_gram57_checked : box12266_13_gram57.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram57_run (by decide +kernel)

def box12266_13_gram51 : Tree 12 := .split 2 0x74a6a964 3 6 (158956891551469) box12266_13_gram52 box12266_13_gram57
private theorem box12266_13_gram51_checked : box12266_13_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram51_run box12266_13_gram51_left_eq box12266_13_gram51_right_eq box12266_13_gram52_checked box12266_13_gram57_checked

def box12266_13_gram47 : Tree 12 := .split 2 0x74314031 4 6 (-163640562402262) box12266_13_gram48 box12266_13_gram51
private theorem box12266_13_gram47_checked : box12266_13_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram47_run box12266_13_gram47_left_eq box12266_13_gram47_right_eq box12266_13_gram48_checked box12266_13_gram51_checked

private def box12266_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram46_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_13_gram58_run0 : Option (Grid 12) := box12266_13_gram58_run0Rows.map Grid.ofRows
private theorem box12266_13_gram58_run0_eq : (box12266_13_gram46_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_13_gram58_run0 := by decide +kernel

private theorem box12266_13_gram58_run : box12266_13_gram46_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_13_gram58_run0 :=
  box12266_13_gram58_run0_eq

private def box12266_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram58_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box12266_13_gram58_left : Option (Grid 12) := box12266_13_gram58_leftRows.map Grid.ofRows
private theorem box12266_13_gram58_left_eq : splitChild? row12266Orientation.signs box12266_13_gram58_run0 0 0 4 6 (-163640562402262) false = box12266_13_gram58_left := by decide +kernel

private def box12266_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram58_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box12266_13_gram58_right : Option (Grid 12) := box12266_13_gram58_rightRows.map Grid.ofRows
private theorem box12266_13_gram58_right_eq : splitChild? row12266Orientation.signs box12266_13_gram58_run0 0 0 4 6 (-163640562402262) true = box12266_13_gram58_right := by decide +kernel

private def box12266_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram58_left.bind (run row12266Orientation.signs 8 0x9041914393a6a376a796a3966394a964))).map Grid.toRows)
private def box12266_13_gram59_run0 : Option (Grid 12) := box12266_13_gram59_run0Rows.map Grid.ofRows
private theorem box12266_13_gram59_run0_eq : (box12266_13_gram58_left.bind (run row12266Orientation.signs 8 0x9041914393a6a376a796a3966394a964)) = box12266_13_gram59_run0 := by decide +kernel

private theorem box12266_13_gram59_run : box12266_13_gram58_left.bind (run row12266Orientation.signs 8 0x9041914393a6a376a796a3966394a964) = box12266_13_gram59_run0 :=
  box12266_13_gram59_run0_eq

private def box12266_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram59_run0 0 0 3 6 (148712530516580) false).map Grid.toRows)
private def box12266_13_gram59_left : Option (Grid 12) := box12266_13_gram59_leftRows.map Grid.ofRows
private theorem box12266_13_gram59_left_eq : splitChild? row12266Orientation.signs box12266_13_gram59_run0 0 0 3 6 (148712530516580) false = box12266_13_gram59_left := by decide +kernel

private def box12266_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram59_run0 0 0 3 6 (148712530516580) true).map Grid.toRows)
private def box12266_13_gram59_right : Option (Grid 12) := box12266_13_gram59_rightRows.map Grid.ofRows
private theorem box12266_13_gram59_right_eq : splitChild? row12266Orientation.signs box12266_13_gram59_run0 0 0 3 6 (148712530516580) true = box12266_13_gram59_right := by decide +kernel

private def box12266_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram59_left.bind (run row12266Orientation.signs 32 0x3276729442a3a24343a27490324074a6a376426390439062a3427042a7326032324074a692a372634263a342a7323240429692a3726342633240429692a393a6a3767063))).map Grid.toRows)
private def box12266_13_gram60_run0 : Option (Grid 12) := box12266_13_gram60_run0Rows.map Grid.ofRows
private theorem box12266_13_gram60_run0_eq : (box12266_13_gram59_left.bind (run row12266Orientation.signs 32 0x3276729442a3a24343a27490324074a6a376426390439062a3427042a7326032324074a692a372634263a342a7323240429692a3726342633240429692a393a6a3767063)) = box12266_13_gram60_run0 := by decide +kernel

private def box12266_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram60_run0.bind (run row12266Orientation.signs 2 0x32767294))).map Grid.toRows)
private def box12266_13_gram60_run32 : Option (Grid 12) := box12266_13_gram60_run32Rows.map Grid.ofRows
private theorem box12266_13_gram60_run32_eq : (box12266_13_gram60_run0.bind (run row12266Orientation.signs 2 0x32767294)) = box12266_13_gram60_run32 := by decide +kernel

private theorem box12266_13_gram60_run : box12266_13_gram59_left.bind (run row12266Orientation.signs 34 0x3276729442a3a24343a27490324074a6a376426390439062a3427042a7326032324074a692a372634263a342a7323240429692a3726342633240429692a393a6a3767063) = box12266_13_gram60_run32 :=
  run_from_eq row12266Orientation.signs 32 2 0x3276729442a3a24343a27490324074a6a376426390439062a3427042a7326032324074a692a372634263a342a7323240429692a3726342633240429692a393a6a3767063 box12266_13_gram60_run0_eq (box12266_13_gram60_run32_eq)

def box12266_13_gram60 : Tree 12 := .close 34 0x3276729442a3a24343a27490324074a6a376426390439062a3427042a7326032324074a692a372634263a342a7323240429692a3726342633240429692a393a6a3767063
private theorem box12266_13_gram60_checked : box12266_13_gram60.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram60_run (by decide +kernel)

private def box12266_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram59_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376))).map Grid.toRows)
private def box12266_13_gram61_run0 : Option (Grid 12) := box12266_13_gram61_run0Rows.map Grid.ofRows
private theorem box12266_13_gram61_run0_eq : (box12266_13_gram59_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376)) = box12266_13_gram61_run0 := by decide +kernel

private theorem box12266_13_gram61_run : box12266_13_gram59_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376) = box12266_13_gram61_run0 :=
  box12266_13_gram61_run0_eq

def box12266_13_gram61 : Tree 12 := .close 10 0x432032a94296a376a96492a3a793649393a6a376
private theorem box12266_13_gram61_checked : box12266_13_gram61.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram61_run (by decide +kernel)

def box12266_13_gram59 : Tree 12 := .split 8 0x9041914393a6a376a796a3966394a964 3 6 (148712530516580) box12266_13_gram60 box12266_13_gram61
private theorem box12266_13_gram59_checked : box12266_13_gram59.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram59_run box12266_13_gram59_left_eq box12266_13_gram59_right_eq box12266_13_gram60_checked box12266_13_gram61_checked

private def box12266_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram58_right.bind (run row12266Orientation.signs 2 0x9143a964))).map Grid.toRows)
private def box12266_13_gram62_run0 : Option (Grid 12) := box12266_13_gram62_run0Rows.map Grid.ofRows
private theorem box12266_13_gram62_run0_eq : (box12266_13_gram58_right.bind (run row12266Orientation.signs 2 0x9143a964)) = box12266_13_gram62_run0 := by decide +kernel

private theorem box12266_13_gram62_run : box12266_13_gram58_right.bind (run row12266Orientation.signs 2 0x9143a964) = box12266_13_gram62_run0 :=
  box12266_13_gram62_run0_eq

private def box12266_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram62_run0 0 0 3 6 (158974129434860) false).map Grid.toRows)
private def box12266_13_gram62_left : Option (Grid 12) := box12266_13_gram62_leftRows.map Grid.ofRows
private theorem box12266_13_gram62_left_eq : splitChild? row12266Orientation.signs box12266_13_gram62_run0 0 0 3 6 (158974129434860) false = box12266_13_gram62_left := by decide +kernel

private def box12266_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram62_run0 0 0 3 6 (158974129434860) true).map Grid.toRows)
private def box12266_13_gram62_right : Option (Grid 12) := box12266_13_gram62_rightRows.map Grid.ofRows
private theorem box12266_13_gram62_right_eq : splitChild? row12266Orientation.signs box12266_13_gram62_run0 0 0 3 6 (158974129434860) true = box12266_13_gram62_right := by decide +kernel

private def box12266_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram62_left.bind (run row12266Orientation.signs 3 0xa37672637063))).map Grid.toRows)
private def box12266_13_gram63_run0 : Option (Grid 12) := box12266_13_gram63_run0Rows.map Grid.ofRows
private theorem box12266_13_gram63_run0_eq : (box12266_13_gram62_left.bind (run row12266Orientation.signs 3 0xa37672637063)) = box12266_13_gram63_run0 := by decide +kernel

private theorem box12266_13_gram63_run : box12266_13_gram62_left.bind (run row12266Orientation.signs 3 0xa37672637063) = box12266_13_gram63_run0 :=
  box12266_13_gram63_run0_eq

private def box12266_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram63_run0 0 0 3 4 (95661427252294) false).map Grid.toRows)
private def box12266_13_gram63_left : Option (Grid 12) := box12266_13_gram63_leftRows.map Grid.ofRows
private theorem box12266_13_gram63_left_eq : splitChild? row12266Orientation.signs box12266_13_gram63_run0 0 0 3 4 (95661427252294) false = box12266_13_gram63_left := by decide +kernel

private def box12266_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram63_run0 0 0 3 4 (95661427252294) true).map Grid.toRows)
private def box12266_13_gram63_right : Option (Grid 12) := box12266_13_gram63_rightRows.map Grid.ofRows
private theorem box12266_13_gram63_right_eq : splitChild? row12266Orientation.signs box12266_13_gram63_run0 0 0 3 4 (95661427252294) true = box12266_13_gram63_right := by decide +kernel

private def box12266_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram63_left.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_13_gram64_run0 : Option (Grid 12) := box12266_13_gram64_run0Rows.map Grid.ofRows
private theorem box12266_13_gram64_run0_eq : (box12266_13_gram63_left.bind (run row12266Orientation.signs 1 0x4031)) = box12266_13_gram64_run0 := by decide +kernel

private theorem box12266_13_gram64_run : box12266_13_gram63_left.bind (run row12266Orientation.signs 1 0x4031) = box12266_13_gram64_run0 :=
  box12266_13_gram64_run0_eq

private def box12266_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram64_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box12266_13_gram64_left : Option (Grid 12) := box12266_13_gram64_leftRows.map Grid.ofRows
private theorem box12266_13_gram64_left_eq : splitChild? row12266Orientation.signs box12266_13_gram64_run0 0 0 4 6 (-140980850685607) false = box12266_13_gram64_left := by decide +kernel

private def box12266_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram64_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box12266_13_gram64_right : Option (Grid 12) := box12266_13_gram64_rightRows.map Grid.ofRows
private theorem box12266_13_gram64_right_eq : splitChild? row12266Orientation.signs box12266_13_gram64_run0 0 0 4 6 (-140980850685607) true = box12266_13_gram64_right := by decide +kernel

private def box12266_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram64_left.bind (run row12266Orientation.signs 11 0x706260327240324074204296704374a692a6a796a964))).map Grid.toRows)
private def box12266_13_gram65_run0 : Option (Grid 12) := box12266_13_gram65_run0Rows.map Grid.ofRows
private theorem box12266_13_gram65_run0_eq : (box12266_13_gram64_left.bind (run row12266Orientation.signs 11 0x706260327240324074204296704374a692a6a796a964)) = box12266_13_gram65_run0 := by decide +kernel

private theorem box12266_13_gram65_run : box12266_13_gram64_left.bind (run row12266Orientation.signs 11 0x706260327240324074204296704374a692a6a796a964) = box12266_13_gram65_run0 :=
  box12266_13_gram65_run0_eq

def box12266_13_gram65 : Tree 12 := .close 11 0x706260327240324074204296704374a692a6a796a964
private theorem box12266_13_gram65_checked : box12266_13_gram65.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram65_run (by decide +kernel)

private def box12266_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram64_right.bind (run row12266Orientation.signs 17 0x327672a3a2737263a7323240429692764276a3947263324074a693a64296a394a964))).map Grid.toRows)
private def box12266_13_gram66_run0 : Option (Grid 12) := box12266_13_gram66_run0Rows.map Grid.ofRows
private theorem box12266_13_gram66_run0_eq : (box12266_13_gram64_right.bind (run row12266Orientation.signs 17 0x327672a3a2737263a7323240429692764276a3947263324074a693a64296a394a964)) = box12266_13_gram66_run0 := by decide +kernel

private theorem box12266_13_gram66_run : box12266_13_gram64_right.bind (run row12266Orientation.signs 17 0x327672a3a2737263a7323240429692764276a3947263324074a693a64296a394a964) = box12266_13_gram66_run0 :=
  box12266_13_gram66_run0_eq

def box12266_13_gram66 : Tree 12 := .close 17 0x327672a3a2737263a7323240429692764276a3947263324074a693a64296a394a964
private theorem box12266_13_gram66_checked : box12266_13_gram66.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram66_run (by decide +kernel)

def box12266_13_gram64 : Tree 12 := .split 1 0x4031 4 6 (-140980850685607) box12266_13_gram65 box12266_13_gram66
private theorem box12266_13_gram64_checked : box12266_13_gram64.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram64_run box12266_13_gram64_left_eq box12266_13_gram64_right_eq box12266_13_gram65_checked box12266_13_gram66_checked

private def box12266_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram63_right.bind (run row12266Orientation.signs 31 0x74324271724032407420431074a6429672639243a732423140313240213042969276726332404310421042969271914393a6a3944031431093a6a3944031))).map Grid.toRows)
private def box12266_13_gram67_run0 : Option (Grid 12) := box12266_13_gram67_run0Rows.map Grid.ofRows
private theorem box12266_13_gram67_run0_eq : (box12266_13_gram63_right.bind (run row12266Orientation.signs 31 0x74324271724032407420431074a6429672639243a732423140313240213042969276726332404310421042969271914393a6a3944031431093a6a3944031)) = box12266_13_gram67_run0 := by decide +kernel

private theorem box12266_13_gram67_run : box12266_13_gram63_right.bind (run row12266Orientation.signs 31 0x74324271724032407420431074a6429672639243a732423140313240213042969276726332404310421042969271914393a6a3944031431093a6a3944031) = box12266_13_gram67_run0 :=
  box12266_13_gram67_run0_eq

def box12266_13_gram67 : Tree 12 := .close 31 0x74324271724032407420431074a6429672639243a732423140313240213042969276726332404310421042969271914393a6a3944031431093a6a3944031
private theorem box12266_13_gram67_checked : box12266_13_gram67.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram67_run (by decide +kernel)

def box12266_13_gram63 : Tree 12 := .split 3 0xa37672637063 3 4 (95661427252294) box12266_13_gram64 box12266_13_gram67
private theorem box12266_13_gram63_checked : box12266_13_gram63.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram63_run box12266_13_gram63_left_eq box12266_13_gram63_right_eq box12266_13_gram64_checked box12266_13_gram67_checked

private def box12266_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram62_right.bind (run row12266Orientation.signs 12 0x432042969271726172606130213032767083608387637063))).map Grid.toRows)
private def box12266_13_gram68_run0 : Option (Grid 12) := box12266_13_gram68_run0Rows.map Grid.ofRows
private theorem box12266_13_gram68_run0_eq : (box12266_13_gram62_right.bind (run row12266Orientation.signs 12 0x432042969271726172606130213032767083608387637063)) = box12266_13_gram68_run0 := by decide +kernel

private theorem box12266_13_gram68_run : box12266_13_gram62_right.bind (run row12266Orientation.signs 12 0x432042969271726172606130213032767083608387637063) = box12266_13_gram68_run0 :=
  box12266_13_gram68_run0_eq

def box12266_13_gram68 : Tree 12 := .close 12 0x432042969271726172606130213032767083608387637063
private theorem box12266_13_gram68_checked : box12266_13_gram68.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram68_run (by decide +kernel)

def box12266_13_gram62 : Tree 12 := .split 2 0x9143a964 3 6 (158974129434860) box12266_13_gram63 box12266_13_gram68
private theorem box12266_13_gram62_checked : box12266_13_gram62.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram62_run box12266_13_gram62_left_eq box12266_13_gram62_right_eq box12266_13_gram63_checked box12266_13_gram68_checked

def box12266_13_gram58 : Tree 12 := .split 1 0x4031 4 6 (-163640562402262) box12266_13_gram59 box12266_13_gram62
private theorem box12266_13_gram58_checked : box12266_13_gram58.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram58_run box12266_13_gram58_left_eq box12266_13_gram58_right_eq box12266_13_gram59_checked box12266_13_gram62_checked

def box12266_13_gram46 : Tree 12 := .split 2 0x93766083 3 4 (73001715535639) box12266_13_gram47 box12266_13_gram58
private theorem box12266_13_gram46_checked : box12266_13_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram46_run box12266_13_gram46_left_eq box12266_13_gram46_right_eq box12266_13_gram47_checked box12266_13_gram58_checked

def box12266_13_gram2 : Tree 12 := .split 0 0x0 3 6 (115210183657349) box12266_13_gram3 box12266_13_gram46
theorem box12266_13_gram2_checked : box12266_13_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram2_run box12266_13_gram2_left_eq box12266_13_gram2_right_eq box12266_13_gram3_checked box12266_13_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
