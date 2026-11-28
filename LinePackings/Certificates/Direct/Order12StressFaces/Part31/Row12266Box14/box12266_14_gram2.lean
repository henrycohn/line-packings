module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14.Bounds

/-! # Gram checks for row 12266 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12266_14_gram2_run : box12266_14_gram1_left.bind (run row12266Orientation.signs 0 0x0) = box12266_14_gram1_left :=
  run_from_zero row12266Orientation.signs 0 box12266_14_gram1_left

private def box12266_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram1_left 0 0 3 6 (115280204358797) false).map Grid.toRows)
private def box12266_14_gram2_left : Option (Grid 12) := box12266_14_gram2_leftRows.map Grid.ofRows
private theorem box12266_14_gram2_left_eq : splitChild? row12266Orientation.signs box12266_14_gram1_left 0 0 3 6 (115280204358797) false = box12266_14_gram2_left := by decide +kernel

private def box12266_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram1_left 0 0 3 6 (115280204358797) true).map Grid.toRows)
private def box12266_14_gram2_right : Option (Grid 12) := box12266_14_gram2_rightRows.map Grid.ofRows
private theorem box12266_14_gram2_right_eq : splitChild? row12266Orientation.signs box12266_14_gram1_left 0 0 3 6 (115280204358797) true = box12266_14_gram2_right := by decide +kernel

private theorem box12266_14_gram3_run : box12266_14_gram2_left.bind (run row12266Orientation.signs 0 0x0) = box12266_14_gram2_left :=
  run_from_zero row12266Orientation.signs 0 box12266_14_gram2_left

private def box12266_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram2_left 0 0 3 4 (73916127129659) false).map Grid.toRows)
private def box12266_14_gram3_left : Option (Grid 12) := box12266_14_gram3_leftRows.map Grid.ofRows
private theorem box12266_14_gram3_left_eq : splitChild? row12266Orientation.signs box12266_14_gram2_left 0 0 3 4 (73916127129659) false = box12266_14_gram3_left := by decide +kernel

private def box12266_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram2_left 0 0 3 4 (73916127129659) true).map Grid.toRows)
private def box12266_14_gram3_right : Option (Grid 12) := box12266_14_gram3_rightRows.map Grid.ofRows
private theorem box12266_14_gram3_right_eq : splitChild? row12266Orientation.signs box12266_14_gram2_left 0 0 3 4 (73916127129659) true = box12266_14_gram3_right := by decide +kernel

private def box12266_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram3_left.bind (run row12266Orientation.signs 2 0x74314031))).map Grid.toRows)
private def box12266_14_gram4_run0 : Option (Grid 12) := box12266_14_gram4_run0Rows.map Grid.ofRows
private theorem box12266_14_gram4_run0_eq : (box12266_14_gram3_left.bind (run row12266Orientation.signs 2 0x74314031)) = box12266_14_gram4_run0 := by decide +kernel

private theorem box12266_14_gram4_run : box12266_14_gram3_left.bind (run row12266Orientation.signs 2 0x74314031) = box12266_14_gram4_run0 :=
  box12266_14_gram4_run0_eq

private def box12266_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram4_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box12266_14_gram4_left : Option (Grid 12) := box12266_14_gram4_leftRows.map Grid.ofRows
private theorem box12266_14_gram4_left_eq : splitChild? row12266Orientation.signs box12266_14_gram4_run0 0 0 4 6 (-164191656871557) false = box12266_14_gram4_left := by decide +kernel

private def box12266_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram4_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box12266_14_gram4_right : Option (Grid 12) := box12266_14_gram4_rightRows.map Grid.ofRows
private theorem box12266_14_gram4_right_eq : splitChild? row12266Orientation.signs box12266_14_gram4_run0 0 0 4 6 (-164191656871557) true = box12266_14_gram4_right := by decide +kernel

private def box12266_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964))).map Grid.toRows)
private def box12266_14_gram5_run0 : Option (Grid 12) := box12266_14_gram5_run0Rows.map Grid.ofRows
private theorem box12266_14_gram5_run0_eq : (box12266_14_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964)) = box12266_14_gram5_run0 := by decide +kernel

private theorem box12266_14_gram5_run : box12266_14_gram4_left.bind (run row12266Orientation.signs 6 0x429674a692a642a6a796a964) = box12266_14_gram5_run0 :=
  box12266_14_gram5_run0_eq

private def box12266_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram5_run0 0 0 3 6 (72029283308753) false).map Grid.toRows)
private def box12266_14_gram5_left : Option (Grid 12) := box12266_14_gram5_leftRows.map Grid.ofRows
private theorem box12266_14_gram5_left_eq : splitChild? row12266Orientation.signs box12266_14_gram5_run0 0 0 3 6 (72029283308753) false = box12266_14_gram5_left := by decide +kernel

private def box12266_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram5_run0 0 0 3 6 (72029283308753) true).map Grid.toRows)
private def box12266_14_gram5_right : Option (Grid 12) := box12266_14_gram5_rightRows.map Grid.ofRows
private theorem box12266_14_gram5_right_eq : splitChild? row12266Orientation.signs box12266_14_gram5_run0 0 0 3 6 (72029283308753) true = box12266_14_gram5_right := by decide +kernel

private def box12266_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram5_left.bind (run row12266Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12266_14_gram6_run0 : Option (Grid 12) := box12266_14_gram6_run0Rows.map Grid.ofRows
private theorem box12266_14_gram6_run0_eq : (box12266_14_gram5_left.bind (run row12266Orientation.signs 1 0xa376)) = box12266_14_gram6_run0 := by decide +kernel

private theorem box12266_14_gram6_run : box12266_14_gram5_left.bind (run row12266Orientation.signs 1 0xa376) = box12266_14_gram6_run0 :=
  box12266_14_gram6_run0_eq

private def box12266_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram6_run0 0 0 3 4 (51347244694184) false).map Grid.toRows)
private def box12266_14_gram6_left : Option (Grid 12) := box12266_14_gram6_leftRows.map Grid.ofRows
private theorem box12266_14_gram6_left_eq : splitChild? row12266Orientation.signs box12266_14_gram6_run0 0 0 3 4 (51347244694184) false = box12266_14_gram6_left := by decide +kernel

private def box12266_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram6_run0 0 0 3 4 (51347244694184) true).map Grid.toRows)
private def box12266_14_gram6_right : Option (Grid 12) := box12266_14_gram6_rightRows.map Grid.ofRows
private theorem box12266_14_gram6_right_eq : splitChild? row12266Orientation.signs box12266_14_gram6_run0 0 0 3 4 (51347244694184) true = box12266_14_gram6_right := by decide +kernel

private def box12266_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram6_left.bind (run row12266Orientation.signs 1 0xa394))).map Grid.toRows)
private def box12266_14_gram7_run0 : Option (Grid 12) := box12266_14_gram7_run0Rows.map Grid.ofRows
private theorem box12266_14_gram7_run0_eq : (box12266_14_gram6_left.bind (run row12266Orientation.signs 1 0xa394)) = box12266_14_gram7_run0 := by decide +kernel

private theorem box12266_14_gram7_run : box12266_14_gram6_left.bind (run row12266Orientation.signs 1 0xa394) = box12266_14_gram7_run0 :=
  box12266_14_gram7_run0_eq

private def box12266_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram7_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box12266_14_gram7_left : Option (Grid 12) := box12266_14_gram7_leftRows.map Grid.ofRows
private theorem box12266_14_gram7_left_eq : splitChild? row12266Orientation.signs box12266_14_gram7_run0 0 0 4 6 (-186760539307032) false = box12266_14_gram7_left := by decide +kernel

private def box12266_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram7_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box12266_14_gram7_right : Option (Grid 12) := box12266_14_gram7_rightRows.map Grid.ofRows
private theorem box12266_14_gram7_right_eq : splitChild? row12266Orientation.signs box12266_14_gram7_run0 0 0 4 6 (-186760539307032) true = box12266_14_gram7_right := by decide +kernel

private def box12266_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram7_left.bind (run row12266Orientation.signs 3 0xa37663a4a364))).map Grid.toRows)
private def box12266_14_gram8_run0 : Option (Grid 12) := box12266_14_gram8_run0Rows.map Grid.ofRows
private theorem box12266_14_gram8_run0_eq : (box12266_14_gram7_left.bind (run row12266Orientation.signs 3 0xa37663a4a364)) = box12266_14_gram8_run0 := by decide +kernel

private theorem box12266_14_gram8_run : box12266_14_gram7_left.bind (run row12266Orientation.signs 3 0xa37663a4a364) = box12266_14_gram8_run0 :=
  box12266_14_gram8_run0_eq

def box12266_14_gram8 : Tree 12 := .close 3 0xa37663a4a364
private theorem box12266_14_gram8_checked : box12266_14_gram8.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram8_run (by decide +kernel)

private def box12266_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364))).map Grid.toRows)
private def box12266_14_gram9_run0 : Option (Grid 12) := box12266_14_gram9_run0Rows.map Grid.ofRows
private theorem box12266_14_gram9_run0_eq : (box12266_14_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364)) = box12266_14_gram9_run0 := by decide +kernel

private theorem box12266_14_gram9_run : box12266_14_gram7_right.bind (run row12266Orientation.signs 4 0x43a6a37663a4a364) = box12266_14_gram9_run0 :=
  box12266_14_gram9_run0_eq

def box12266_14_gram9 : Tree 12 := .close 4 0x43a6a37663a4a364
private theorem box12266_14_gram9_checked : box12266_14_gram9.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram9_run (by decide +kernel)

def box12266_14_gram7 : Tree 12 := .split 1 0xa394 4 6 (-186760539307032) box12266_14_gram8 box12266_14_gram9
private theorem box12266_14_gram7_checked : box12266_14_gram7.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram7_run box12266_14_gram7_left_eq box12266_14_gram7_right_eq box12266_14_gram8_checked box12266_14_gram9_checked

private def box12266_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram6_right.bind (run row12266Orientation.signs 4 0x7430706360434031))).map Grid.toRows)
private def box12266_14_gram10_run0 : Option (Grid 12) := box12266_14_gram10_run0Rows.map Grid.ofRows
private theorem box12266_14_gram10_run0_eq : (box12266_14_gram6_right.bind (run row12266Orientation.signs 4 0x7430706360434031)) = box12266_14_gram10_run0 := by decide +kernel

private theorem box12266_14_gram10_run : box12266_14_gram6_right.bind (run row12266Orientation.signs 4 0x7430706360434031) = box12266_14_gram10_run0 :=
  box12266_14_gram10_run0_eq

private def box12266_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram10_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box12266_14_gram10_left : Option (Grid 12) := box12266_14_gram10_leftRows.map Grid.ofRows
private theorem box12266_14_gram10_left_eq : splitChild? row12266Orientation.signs box12266_14_gram10_run0 0 0 4 6 (-186760539307032) false = box12266_14_gram10_left := by decide +kernel

private def box12266_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram10_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box12266_14_gram10_right : Option (Grid 12) := box12266_14_gram10_rightRows.map Grid.ofRows
private theorem box12266_14_gram10_right_eq : splitChild? row12266Orientation.signs box12266_14_gram10_run0 0 0 4 6 (-186760539307032) true = box12266_14_gram10_right := by decide +kernel

private def box12266_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram10_left.bind (run row12266Orientation.signs 4 0x704374a6a796a964))).map Grid.toRows)
private def box12266_14_gram11_run0 : Option (Grid 12) := box12266_14_gram11_run0Rows.map Grid.ofRows
private theorem box12266_14_gram11_run0_eq : (box12266_14_gram10_left.bind (run row12266Orientation.signs 4 0x704374a6a796a964)) = box12266_14_gram11_run0 := by decide +kernel

private theorem box12266_14_gram11_run : box12266_14_gram10_left.bind (run row12266Orientation.signs 4 0x704374a6a796a964) = box12266_14_gram11_run0 :=
  box12266_14_gram11_run0_eq

def box12266_14_gram11 : Tree 12 := .close 4 0x704374a6a796a964
private theorem box12266_14_gram11_checked : box12266_14_gram11.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram11_run (by decide +kernel)

private def box12266_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram10_right.bind (run row12266Orientation.signs 6 0x743074a6a794a96470636043))).map Grid.toRows)
private def box12266_14_gram12_run0 : Option (Grid 12) := box12266_14_gram12_run0Rows.map Grid.ofRows
private theorem box12266_14_gram12_run0_eq : (box12266_14_gram10_right.bind (run row12266Orientation.signs 6 0x743074a6a794a96470636043)) = box12266_14_gram12_run0 := by decide +kernel

private theorem box12266_14_gram12_run : box12266_14_gram10_right.bind (run row12266Orientation.signs 6 0x743074a6a794a96470636043) = box12266_14_gram12_run0 :=
  box12266_14_gram12_run0_eq

def box12266_14_gram12 : Tree 12 := .close 6 0x743074a6a794a96470636043
private theorem box12266_14_gram12_checked : box12266_14_gram12.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram12_run (by decide +kernel)

def box12266_14_gram10 : Tree 12 := .split 4 0x7430706360434031 4 6 (-186760539307032) box12266_14_gram11 box12266_14_gram12
private theorem box12266_14_gram10_checked : box12266_14_gram10.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram10_run box12266_14_gram10_left_eq box12266_14_gram10_right_eq box12266_14_gram11_checked box12266_14_gram12_checked

def box12266_14_gram6 : Tree 12 := .split 1 0xa376 3 4 (51347244694184) box12266_14_gram7 box12266_14_gram10
private theorem box12266_14_gram6_checked : box12266_14_gram6.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram6_run box12266_14_gram6_left_eq box12266_14_gram6_right_eq box12266_14_gram7_checked box12266_14_gram10_checked

private def box12266_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_14_gram13_run0 : Option (Grid 12) := box12266_14_gram13_run0Rows.map Grid.ofRows
private theorem box12266_14_gram13_run0_eq : (box12266_14_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_14_gram13_run0 := by decide +kernel

private theorem box12266_14_gram13_run : box12266_14_gram5_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_14_gram13_run0 :=
  box12266_14_gram13_run0_eq

private def box12266_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram13_run0 0 0 3 4 (51347244694184) false).map Grid.toRows)
private def box12266_14_gram13_left : Option (Grid 12) := box12266_14_gram13_leftRows.map Grid.ofRows
private theorem box12266_14_gram13_left_eq : splitChild? row12266Orientation.signs box12266_14_gram13_run0 0 0 3 4 (51347244694184) false = box12266_14_gram13_left := by decide +kernel

private def box12266_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram13_run0 0 0 3 4 (51347244694184) true).map Grid.toRows)
private def box12266_14_gram13_right : Option (Grid 12) := box12266_14_gram13_rightRows.map Grid.ofRows
private theorem box12266_14_gram13_right_eq : splitChild? row12266Orientation.signs box12266_14_gram13_run0 0 0 3 4 (51347244694184) true = box12266_14_gram13_right := by decide +kernel

private def box12266_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram13_left.bind (run row12266Orientation.signs 17 0x326464a342a3a3423210a37663a432a442a3a34242302130a37663a432a4a3944031))).map Grid.toRows)
private def box12266_14_gram14_run0 : Option (Grid 12) := box12266_14_gram14_run0Rows.map Grid.ofRows
private theorem box12266_14_gram14_run0_eq : (box12266_14_gram13_left.bind (run row12266Orientation.signs 17 0x326464a342a3a3423210a37663a432a442a3a34242302130a37663a432a4a3944031)) = box12266_14_gram14_run0 := by decide +kernel

private theorem box12266_14_gram14_run : box12266_14_gram13_left.bind (run row12266Orientation.signs 17 0x326464a342a3a3423210a37663a432a442a3a34242302130a37663a432a4a3944031) = box12266_14_gram14_run0 :=
  box12266_14_gram14_run0_eq

def box12266_14_gram14 : Tree 12 := .close 17 0x326464a342a3a3423210a37663a432a442a3a34242302130a37663a432a4a3944031
private theorem box12266_14_gram14_checked : box12266_14_gram14.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram14_run (by decide +kernel)

private def box12266_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram13_right.bind (run row12266Orientation.signs 15 0xa376a732324042767263a3423240427672633240427672633240a3944031))).map Grid.toRows)
private def box12266_14_gram15_run0 : Option (Grid 12) := box12266_14_gram15_run0Rows.map Grid.ofRows
private theorem box12266_14_gram15_run0_eq : (box12266_14_gram13_right.bind (run row12266Orientation.signs 15 0xa376a732324042767263a3423240427672633240427672633240a3944031)) = box12266_14_gram15_run0 := by decide +kernel

private theorem box12266_14_gram15_run : box12266_14_gram13_right.bind (run row12266Orientation.signs 15 0xa376a732324042767263a3423240427672633240427672633240a3944031) = box12266_14_gram15_run0 :=
  box12266_14_gram15_run0_eq

private def box12266_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram15_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box12266_14_gram15_left : Option (Grid 12) := box12266_14_gram15_leftRows.map Grid.ofRows
private theorem box12266_14_gram15_left_eq : splitChild? row12266Orientation.signs box12266_14_gram15_run0 0 0 4 6 (-186760539307032) false = box12266_14_gram15_left := by decide +kernel

private def box12266_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram15_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box12266_14_gram15_right : Option (Grid 12) := box12266_14_gram15_rightRows.map Grid.ofRows
private theorem box12266_14_gram15_right_eq : splitChild? row12266Orientation.signs box12266_14_gram15_run0 0 0 4 6 (-186760539307032) true = box12266_14_gram15_right := by decide +kernel

private def box12266_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram15_left.bind (run row12266Orientation.signs 13 0x207372437043324072a974a6a796429692a4a96442a34263a342))).map Grid.toRows)
private def box12266_14_gram16_run0 : Option (Grid 12) := box12266_14_gram16_run0Rows.map Grid.ofRows
private theorem box12266_14_gram16_run0_eq : (box12266_14_gram15_left.bind (run row12266Orientation.signs 13 0x207372437043324072a974a6a796429692a4a96442a34263a342)) = box12266_14_gram16_run0 := by decide +kernel

private theorem box12266_14_gram16_run : box12266_14_gram15_left.bind (run row12266Orientation.signs 13 0x207372437043324072a974a6a796429692a4a96442a34263a342) = box12266_14_gram16_run0 :=
  box12266_14_gram16_run0_eq

def box12266_14_gram16 : Tree 12 := .close 13 0x207372437043324072a974a6a796429692a4a96442a34263a342
private theorem box12266_14_gram16_checked : box12266_14_gram16.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram16_run (by decide +kernel)

private def box12266_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram15_right.bind (run row12266Orientation.signs 3 0x43a663a4a364))).map Grid.toRows)
private def box12266_14_gram17_run0 : Option (Grid 12) := box12266_14_gram17_run0Rows.map Grid.ofRows
private theorem box12266_14_gram17_run0_eq : (box12266_14_gram15_right.bind (run row12266Orientation.signs 3 0x43a663a4a364)) = box12266_14_gram17_run0 := by decide +kernel

private theorem box12266_14_gram17_run : box12266_14_gram15_right.bind (run row12266Orientation.signs 3 0x43a663a4a364) = box12266_14_gram17_run0 :=
  box12266_14_gram17_run0_eq

def box12266_14_gram17 : Tree 12 := .close 3 0x43a663a4a364
private theorem box12266_14_gram17_checked : box12266_14_gram17.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram17_run (by decide +kernel)

def box12266_14_gram15 : Tree 12 := .split 15 0xa376a732324042767263a3423240427672633240427672633240a3944031 4 6 (-186760539307032) box12266_14_gram16 box12266_14_gram17
private theorem box12266_14_gram15_checked : box12266_14_gram15.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram15_run box12266_14_gram15_left_eq box12266_14_gram15_right_eq box12266_14_gram16_checked box12266_14_gram17_checked

def box12266_14_gram13 : Tree 12 := .split 2 0x93a6a376 3 4 (51347244694184) box12266_14_gram14 box12266_14_gram15
private theorem box12266_14_gram13_checked : box12266_14_gram13.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram13_run box12266_14_gram13_left_eq box12266_14_gram13_right_eq box12266_14_gram14_checked box12266_14_gram15_checked

def box12266_14_gram5 : Tree 12 := .split 6 0x429674a692a642a6a796a964 3 6 (72029283308753) box12266_14_gram6 box12266_14_gram13
private theorem box12266_14_gram5_checked : box12266_14_gram5.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram5_run box12266_14_gram5_left_eq box12266_14_gram5_right_eq box12266_14_gram6_checked box12266_14_gram13_checked

private def box12266_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram4_right.bind (run row12266Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12266_14_gram18_run0 : Option (Grid 12) := box12266_14_gram18_run0Rows.map Grid.ofRows
private theorem box12266_14_gram18_run0_eq : (box12266_14_gram4_right.bind (run row12266Orientation.signs 1 0xa964)) = box12266_14_gram18_run0 := by decide +kernel

private theorem box12266_14_gram18_run : box12266_14_gram4_right.bind (run row12266Orientation.signs 1 0xa964) = box12266_14_gram18_run0 :=
  box12266_14_gram18_run0_eq

private def box12266_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram18_run0 0 0 3 6 (72029283308753) false).map Grid.toRows)
private def box12266_14_gram18_left : Option (Grid 12) := box12266_14_gram18_leftRows.map Grid.ofRows
private theorem box12266_14_gram18_left_eq : splitChild? row12266Orientation.signs box12266_14_gram18_run0 0 0 3 6 (72029283308753) false = box12266_14_gram18_left := by decide +kernel

private def box12266_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram18_run0 0 0 3 6 (72029283308753) true).map Grid.toRows)
private def box12266_14_gram18_right : Option (Grid 12) := box12266_14_gram18_rightRows.map Grid.ofRows
private theorem box12266_14_gram18_right_eq : splitChild? row12266Orientation.signs box12266_14_gram18_run0 0 0 3 6 (72029283308753) true = box12266_14_gram18_right := by decide +kernel

private def box12266_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram18_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a7b27430726370636043))).map Grid.toRows)
private def box12266_14_gram19_run0 : Option (Grid 12) := box12266_14_gram19_run0Rows.map Grid.ofRows
private theorem box12266_14_gram19_run0_eq : (box12266_14_gram18_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a7b27430726370636043)) = box12266_14_gram19_run0 := by decide +kernel

private theorem box12266_14_gram19_run : box12266_14_gram18_left.bind (run row12266Orientation.signs 8 0x74a6a79474a6a7b27430726370636043) = box12266_14_gram19_run0 :=
  box12266_14_gram19_run0_eq

private def box12266_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram19_run0 0 0 3 4 (51347244694184) false).map Grid.toRows)
private def box12266_14_gram19_left : Option (Grid 12) := box12266_14_gram19_leftRows.map Grid.ofRows
private theorem box12266_14_gram19_left_eq : splitChild? row12266Orientation.signs box12266_14_gram19_run0 0 0 3 4 (51347244694184) false = box12266_14_gram19_left := by decide +kernel

private def box12266_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram19_run0 0 0 3 4 (51347244694184) true).map Grid.toRows)
private def box12266_14_gram19_right : Option (Grid 12) := box12266_14_gram19_rightRows.map Grid.ofRows
private theorem box12266_14_gram19_right_eq : splitChild? row12266Orientation.signs box12266_14_gram19_run0 0 0 3 4 (51347244694184) true = box12266_14_gram19_right := by decide +kernel

private def box12266_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram19_left.bind (run row12266Orientation.signs 6 0x4073704374a6a79474314031))).map Grid.toRows)
private def box12266_14_gram20_run0 : Option (Grid 12) := box12266_14_gram20_run0Rows.map Grid.ofRows
private theorem box12266_14_gram20_run0_eq : (box12266_14_gram19_left.bind (run row12266Orientation.signs 6 0x4073704374a6a79474314031)) = box12266_14_gram20_run0 := by decide +kernel

private theorem box12266_14_gram20_run : box12266_14_gram19_left.bind (run row12266Orientation.signs 6 0x4073704374a6a79474314031) = box12266_14_gram20_run0 :=
  box12266_14_gram20_run0_eq

def box12266_14_gram20 : Tree 12 := .close 6 0x4073704374a6a79474314031
private theorem box12266_14_gram20_checked : box12266_14_gram20.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram20_run (by decide +kernel)

private def box12266_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram19_right.bind (run row12266Orientation.signs 9 0x7430431074a6a79440737063604340317430))).map Grid.toRows)
private def box12266_14_gram21_run0 : Option (Grid 12) := box12266_14_gram21_run0Rows.map Grid.ofRows
private theorem box12266_14_gram21_run0_eq : (box12266_14_gram19_right.bind (run row12266Orientation.signs 9 0x7430431074a6a79440737063604340317430)) = box12266_14_gram21_run0 := by decide +kernel

private theorem box12266_14_gram21_run : box12266_14_gram19_right.bind (run row12266Orientation.signs 9 0x7430431074a6a79440737063604340317430) = box12266_14_gram21_run0 :=
  box12266_14_gram21_run0_eq

def box12266_14_gram21 : Tree 12 := .close 9 0x7430431074a6a79440737063604340317430
private theorem box12266_14_gram21_checked : box12266_14_gram21.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram21_run (by decide +kernel)

def box12266_14_gram19 : Tree 12 := .split 8 0x74a6a79474a6a7b27430726370636043 3 4 (51347244694184) box12266_14_gram20 box12266_14_gram21
private theorem box12266_14_gram19_checked : box12266_14_gram19.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram19_run box12266_14_gram19_left_eq box12266_14_gram19_right_eq box12266_14_gram20_checked box12266_14_gram21_checked

private def box12266_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram18_right.bind (run row12266Orientation.signs 13 0xa36464a343a6a37663a4a36443a6a39493a6a39493a6a376a394))).map Grid.toRows)
private def box12266_14_gram22_run0 : Option (Grid 12) := box12266_14_gram22_run0Rows.map Grid.ofRows
private theorem box12266_14_gram22_run0_eq : (box12266_14_gram18_right.bind (run row12266Orientation.signs 13 0xa36464a343a6a37663a4a36443a6a39493a6a39493a6a376a394)) = box12266_14_gram22_run0 := by decide +kernel

private theorem box12266_14_gram22_run : box12266_14_gram18_right.bind (run row12266Orientation.signs 13 0xa36464a343a6a37663a4a36443a6a39493a6a39493a6a376a394) = box12266_14_gram22_run0 :=
  box12266_14_gram22_run0_eq

def box12266_14_gram22 : Tree 12 := .close 13 0xa36464a343a6a37663a4a36443a6a39493a6a39493a6a376a394
private theorem box12266_14_gram22_checked : box12266_14_gram22.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram22_run (by decide +kernel)

def box12266_14_gram18 : Tree 12 := .split 1 0xa964 3 6 (72029283308753) box12266_14_gram19 box12266_14_gram22
private theorem box12266_14_gram18_checked : box12266_14_gram18.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram18_run box12266_14_gram18_left_eq box12266_14_gram18_right_eq box12266_14_gram19_checked box12266_14_gram22_checked

def box12266_14_gram4 : Tree 12 := .split 2 0x74314031 4 6 (-164191656871557) box12266_14_gram5 box12266_14_gram18
private theorem box12266_14_gram4_checked : box12266_14_gram4.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram4_run box12266_14_gram4_left_eq box12266_14_gram4_right_eq box12266_14_gram5_checked box12266_14_gram18_checked

private def box12266_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram3_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_14_gram23_run0 : Option (Grid 12) := box12266_14_gram23_run0Rows.map Grid.ofRows
private theorem box12266_14_gram23_run0_eq : (box12266_14_gram3_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_14_gram23_run0 := by decide +kernel

private theorem box12266_14_gram23_run : box12266_14_gram3_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_14_gram23_run0 :=
  box12266_14_gram23_run0_eq

private def box12266_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram23_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box12266_14_gram23_left : Option (Grid 12) := box12266_14_gram23_leftRows.map Grid.ofRows
private theorem box12266_14_gram23_left_eq : splitChild? row12266Orientation.signs box12266_14_gram23_run0 0 0 4 6 (-164191656871557) false = box12266_14_gram23_left := by decide +kernel

private def box12266_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram23_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box12266_14_gram23_right : Option (Grid 12) := box12266_14_gram23_rightRows.map Grid.ofRows
private theorem box12266_14_gram23_right_eq : splitChild? row12266Orientation.signs box12266_14_gram23_run0 0 0 4 6 (-164191656871557) true = box12266_14_gram23_right := by decide +kernel

private def box12266_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram23_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964))).map Grid.toRows)
private def box12266_14_gram24_run0 : Option (Grid 12) := box12266_14_gram24_run0Rows.map Grid.ofRows
private theorem box12266_14_gram24_run0_eq : (box12266_14_gram23_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964)) = box12266_14_gram24_run0 := by decide +kernel

private theorem box12266_14_gram24_run : box12266_14_gram23_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964) = box12266_14_gram24_run0 :=
  box12266_14_gram24_run0_eq

private def box12266_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram24_run0 0 0 3 6 (72029283308753) false).map Grid.toRows)
private def box12266_14_gram24_left : Option (Grid 12) := box12266_14_gram24_leftRows.map Grid.ofRows
private theorem box12266_14_gram24_left_eq : splitChild? row12266Orientation.signs box12266_14_gram24_run0 0 0 3 6 (72029283308753) false = box12266_14_gram24_left := by decide +kernel

private def box12266_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram24_run0 0 0 3 6 (72029283308753) true).map Grid.toRows)
private def box12266_14_gram24_right : Option (Grid 12) := box12266_14_gram24_rightRows.map Grid.ofRows
private theorem box12266_14_gram24_right_eq : splitChild? row12266Orientation.signs box12266_14_gram24_run0 0 0 3 6 (72029283308753) true = box12266_14_gram24_right := by decide +kernel

private theorem box12266_14_gram25_run : box12266_14_gram24_left.bind (run row12266Orientation.signs 0 0x0) = box12266_14_gram24_left :=
  run_from_zero row12266Orientation.signs 0 box12266_14_gram24_left

private def box12266_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram24_left 0 0 3 4 (96485009565133) false).map Grid.toRows)
private def box12266_14_gram25_left : Option (Grid 12) := box12266_14_gram25_leftRows.map Grid.ofRows
private theorem box12266_14_gram25_left_eq : splitChild? row12266Orientation.signs box12266_14_gram24_left 0 0 3 4 (96485009565133) false = box12266_14_gram25_left := by decide +kernel

private def box12266_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram24_left 0 0 3 4 (96485009565133) true).map Grid.toRows)
private def box12266_14_gram25_right : Option (Grid 12) := box12266_14_gram25_rightRows.map Grid.ofRows
private theorem box12266_14_gram25_right_eq : splitChild? row12266Orientation.signs box12266_14_gram24_left 0 0 3 4 (96485009565133) true = box12266_14_gram25_right := by decide +kernel

private def box12266_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram25_left.bind (run row12266Orientation.signs 5 0x7430a394706360434031))).map Grid.toRows)
private def box12266_14_gram26_run0 : Option (Grid 12) := box12266_14_gram26_run0Rows.map Grid.ofRows
private theorem box12266_14_gram26_run0_eq : (box12266_14_gram25_left.bind (run row12266Orientation.signs 5 0x7430a394706360434031)) = box12266_14_gram26_run0 := by decide +kernel

private theorem box12266_14_gram26_run : box12266_14_gram25_left.bind (run row12266Orientation.signs 5 0x7430a394706360434031) = box12266_14_gram26_run0 :=
  box12266_14_gram26_run0_eq

private def box12266_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram26_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box12266_14_gram26_left : Option (Grid 12) := box12266_14_gram26_leftRows.map Grid.ofRows
private theorem box12266_14_gram26_left_eq : splitChild? row12266Orientation.signs box12266_14_gram26_run0 0 0 4 6 (-186760539307032) false = box12266_14_gram26_left := by decide +kernel

private def box12266_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram26_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box12266_14_gram26_right : Option (Grid 12) := box12266_14_gram26_rightRows.map Grid.ofRows
private theorem box12266_14_gram26_right_eq : splitChild? row12266Orientation.signs box12266_14_gram26_run0 0 0 4 6 (-186760539307032) true = box12266_14_gram26_right := by decide +kernel

private def box12266_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram26_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964))).map Grid.toRows)
private def box12266_14_gram27_run0 : Option (Grid 12) := box12266_14_gram27_run0Rows.map Grid.ofRows
private theorem box12266_14_gram27_run0_eq : (box12266_14_gram26_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964)) = box12266_14_gram27_run0 := by decide +kernel

private theorem box12266_14_gram27_run : box12266_14_gram26_left.bind (run row12266Orientation.signs 5 0x429674a692a6a796a964) = box12266_14_gram27_run0 :=
  box12266_14_gram27_run0_eq

private def box12266_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram27_run0 0 0 3 6 (50403822783731) false).map Grid.toRows)
private def box12266_14_gram27_left : Option (Grid 12) := box12266_14_gram27_leftRows.map Grid.ofRows
private theorem box12266_14_gram27_left_eq : splitChild? row12266Orientation.signs box12266_14_gram27_run0 0 0 3 6 (50403822783731) false = box12266_14_gram27_left := by decide +kernel

private def box12266_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram27_run0 0 0 3 6 (50403822783731) true).map Grid.toRows)
private def box12266_14_gram27_right : Option (Grid 12) := box12266_14_gram27_rightRows.map Grid.ofRows
private theorem box12266_14_gram27_right_eq : splitChild? row12266Orientation.signs box12266_14_gram27_run0 0 0 3 6 (50403822783731) true = box12266_14_gram27_right := by decide +kernel

private def box12266_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram27_left.bind (run row12266Orientation.signs 4 0x4310407370636043))).map Grid.toRows)
private def box12266_14_gram28_run0 : Option (Grid 12) := box12266_14_gram28_run0Rows.map Grid.ofRows
private theorem box12266_14_gram28_run0_eq : (box12266_14_gram27_left.bind (run row12266Orientation.signs 4 0x4310407370636043)) = box12266_14_gram28_run0 := by decide +kernel

private theorem box12266_14_gram28_run : box12266_14_gram27_left.bind (run row12266Orientation.signs 4 0x4310407370636043) = box12266_14_gram28_run0 :=
  box12266_14_gram28_run0_eq

def box12266_14_gram28 : Tree 12 := .close 4 0x4310407370636043
private theorem box12266_14_gram28_checked : box12266_14_gram28.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram28_run (by decide +kernel)

private def box12266_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram27_right.bind (run row12266Orientation.signs 19 0xa043a342a042423140313240213043a64296a376a07692747263426370636043a34260323240))).map Grid.toRows)
private def box12266_14_gram29_run0 : Option (Grid 12) := box12266_14_gram29_run0Rows.map Grid.ofRows
private theorem box12266_14_gram29_run0_eq : (box12266_14_gram27_right.bind (run row12266Orientation.signs 19 0xa043a342a042423140313240213043a64296a376a07692747263426370636043a34260323240)) = box12266_14_gram29_run0 := by decide +kernel

private theorem box12266_14_gram29_run : box12266_14_gram27_right.bind (run row12266Orientation.signs 19 0xa043a342a042423140313240213043a64296a376a07692747263426370636043a34260323240) = box12266_14_gram29_run0 :=
  box12266_14_gram29_run0_eq

def box12266_14_gram29 : Tree 12 := .close 19 0xa043a342a042423140313240213043a64296a376a07692747263426370636043a34260323240
private theorem box12266_14_gram29_checked : box12266_14_gram29.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram29_run (by decide +kernel)

def box12266_14_gram27 : Tree 12 := .split 5 0x429674a692a6a796a964 3 6 (50403822783731) box12266_14_gram28 box12266_14_gram29
private theorem box12266_14_gram27_checked : box12266_14_gram27.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram27_run box12266_14_gram27_left_eq box12266_14_gram27_right_eq box12266_14_gram28_checked box12266_14_gram29_checked

private def box12266_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram26_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043))).map Grid.toRows)
private def box12266_14_gram30_run0 : Option (Grid 12) := box12266_14_gram30_run0Rows.map Grid.ofRows
private theorem box12266_14_gram30_run0_eq : (box12266_14_gram26_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043)) = box12266_14_gram30_run0 := by decide +kernel

private theorem box12266_14_gram30_run : box12266_14_gram26_right.bind (run row12266Orientation.signs 6 0x704374a6a794a96470636043) = box12266_14_gram30_run0 :=
  box12266_14_gram30_run0_eq

def box12266_14_gram30 : Tree 12 := .close 6 0x704374a6a794a96470636043
private theorem box12266_14_gram30_checked : box12266_14_gram30.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram30_run (by decide +kernel)

def box12266_14_gram26 : Tree 12 := .split 5 0x7430a394706360434031 4 6 (-186760539307032) box12266_14_gram27 box12266_14_gram30
private theorem box12266_14_gram26_checked : box12266_14_gram26.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram26_run box12266_14_gram26_left_eq box12266_14_gram26_right_eq box12266_14_gram27_checked box12266_14_gram30_checked

private def box12266_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram25_right.bind (run row12266Orientation.signs 22 0x42637063604360324031324043104231403121304310324042314031324021304310a3944031324043104031))).map Grid.toRows)
private def box12266_14_gram31_run0 : Option (Grid 12) := box12266_14_gram31_run0Rows.map Grid.ofRows
private theorem box12266_14_gram31_run0_eq : (box12266_14_gram25_right.bind (run row12266Orientation.signs 22 0x42637063604360324031324043104231403121304310324042314031324021304310a3944031324043104031)) = box12266_14_gram31_run0 := by decide +kernel

private theorem box12266_14_gram31_run : box12266_14_gram25_right.bind (run row12266Orientation.signs 22 0x42637063604360324031324043104231403121304310324042314031324021304310a3944031324043104031) = box12266_14_gram31_run0 :=
  box12266_14_gram31_run0_eq

private def box12266_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram31_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box12266_14_gram31_left : Option (Grid 12) := box12266_14_gram31_leftRows.map Grid.ofRows
private theorem box12266_14_gram31_left_eq : splitChild? row12266Orientation.signs box12266_14_gram31_run0 0 0 4 6 (-186760539307032) false = box12266_14_gram31_left := by decide +kernel

private def box12266_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram31_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box12266_14_gram31_right : Option (Grid 12) := box12266_14_gram31_rightRows.map Grid.ofRows
private theorem box12266_14_gram31_right_eq : splitChild? row12266Orientation.signs box12266_14_gram31_run0 0 0 4 6 (-186760539307032) true = box12266_14_gram31_right := by decide +kernel

private def box12266_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram31_left.bind (run row12266Orientation.signs 32 0xa073a0437043a372a342a042423172403240213072a974a64296a0767094927472639062a7426032423132407430213074a6429670949274726360439062a7426032423132407430213043104296709472639062603242314031324074302130431074a692a6a7964296a9647063604342314031324021304310))).map Grid.toRows)
private def box12266_14_gram32_run0 : Option (Grid 12) := box12266_14_gram32_run0Rows.map Grid.ofRows
private theorem box12266_14_gram32_run0_eq : (box12266_14_gram31_left.bind (run row12266Orientation.signs 32 0xa073a0437043a372a342a042423172403240213072a974a64296a0767094927472639062a7426032423132407430213074a6429670949274726360439062a7426032423132407430213043104296709472639062603242314031324074302130431074a692a6a7964296a9647063604342314031324021304310)) = box12266_14_gram32_run0 := by decide +kernel

private def box12266_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram32_run0.bind (run row12266Orientation.signs 29 0xa073a0437043a372a342a042423172403240213072a974a64296a0767094927472639062a7426032423132407430213074a64296709492747263))).map Grid.toRows)
private def box12266_14_gram32_run32 : Option (Grid 12) := box12266_14_gram32_run32Rows.map Grid.ofRows
private theorem box12266_14_gram32_run32_eq : (box12266_14_gram32_run0.bind (run row12266Orientation.signs 29 0xa073a0437043a372a342a042423172403240213072a974a64296a0767094927472639062a7426032423132407430213074a64296709492747263)) = box12266_14_gram32_run32 := by decide +kernel

private theorem box12266_14_gram32_run : box12266_14_gram31_left.bind (run row12266Orientation.signs 61 0xa073a0437043a372a342a042423172403240213072a974a64296a0767094927472639062a7426032423132407430213074a6429670949274726360439062a7426032423132407430213043104296709472639062603242314031324074302130431074a692a6a7964296a9647063604342314031324021304310) = box12266_14_gram32_run32 :=
  run_from_eq row12266Orientation.signs 32 29 0xa073a0437043a372a342a042423172403240213072a974a64296a0767094927472639062a7426032423132407430213074a6429670949274726360439062a7426032423132407430213043104296709472639062603242314031324074302130431074a692a6a7964296a9647063604342314031324021304310 box12266_14_gram32_run0_eq (box12266_14_gram32_run32_eq)

def box12266_14_gram32 : Tree 12 := .close 61 0xa073a0437043a372a342a042423172403240213072a974a64296a0767094927472639062a7426032423132407430213074a6429670949274726360439062a7426032423132407430213043104296709472639062603242314031324074302130431074a692a6a7964296a9647063604342314031324021304310
private theorem box12266_14_gram32_checked : box12266_14_gram32.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram32_run (by decide +kernel)

private def box12266_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram31_right.bind (run row12266Orientation.signs 7 0x704374a6a794a964706360437430))).map Grid.toRows)
private def box12266_14_gram33_run0 : Option (Grid 12) := box12266_14_gram33_run0Rows.map Grid.ofRows
private theorem box12266_14_gram33_run0_eq : (box12266_14_gram31_right.bind (run row12266Orientation.signs 7 0x704374a6a794a964706360437430)) = box12266_14_gram33_run0 := by decide +kernel

private theorem box12266_14_gram33_run : box12266_14_gram31_right.bind (run row12266Orientation.signs 7 0x704374a6a794a964706360437430) = box12266_14_gram33_run0 :=
  box12266_14_gram33_run0_eq

def box12266_14_gram33 : Tree 12 := .close 7 0x704374a6a794a964706360437430
private theorem box12266_14_gram33_checked : box12266_14_gram33.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram33_run (by decide +kernel)

def box12266_14_gram31 : Tree 12 := .split 22 0x42637063604360324031324043104231403121304310324042314031324021304310a3944031324043104031 4 6 (-186760539307032) box12266_14_gram32 box12266_14_gram33
private theorem box12266_14_gram31_checked : box12266_14_gram31.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram31_run box12266_14_gram31_left_eq box12266_14_gram31_right_eq box12266_14_gram32_checked box12266_14_gram33_checked

def box12266_14_gram25 : Tree 12 := .split 0 0x0 3 4 (96485009565133) box12266_14_gram26 box12266_14_gram31
private theorem box12266_14_gram25_checked : box12266_14_gram25.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram25_run box12266_14_gram25_left_eq box12266_14_gram25_right_eq box12266_14_gram26_checked box12266_14_gram31_checked

private def box12266_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram24_right.bind (run row12266Orientation.signs 2 0x93a6a376))).map Grid.toRows)
private def box12266_14_gram34_run0 : Option (Grid 12) := box12266_14_gram34_run0Rows.map Grid.ofRows
private theorem box12266_14_gram34_run0_eq : (box12266_14_gram24_right.bind (run row12266Orientation.signs 2 0x93a6a376)) = box12266_14_gram34_run0 := by decide +kernel

private theorem box12266_14_gram34_run : box12266_14_gram24_right.bind (run row12266Orientation.signs 2 0x93a6a376) = box12266_14_gram34_run0 :=
  box12266_14_gram34_run0_eq

private def box12266_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram34_run0 0 0 3 4 (96485009565133) false).map Grid.toRows)
private def box12266_14_gram34_left : Option (Grid 12) := box12266_14_gram34_leftRows.map Grid.ofRows
private theorem box12266_14_gram34_left_eq : splitChild? row12266Orientation.signs box12266_14_gram34_run0 0 0 3 4 (96485009565133) false = box12266_14_gram34_left := by decide +kernel

private def box12266_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram34_run0 0 0 3 4 (96485009565133) true).map Grid.toRows)
private def box12266_14_gram34_right : Option (Grid 12) := box12266_14_gram34_rightRows.map Grid.ofRows
private theorem box12266_14_gram34_right_eq : splitChild? row12266Orientation.signs box12266_14_gram34_run0 0 0 3 4 (96485009565133) true = box12266_14_gram34_right := by decide +kernel

private def box12266_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram34_left.bind (run row12266Orientation.signs 27 0xa3767263a342a732423132402130a3767263a342a7324231324021307263a3424231324021304231324021304276a394726340313240))).map Grid.toRows)
private def box12266_14_gram35_run0 : Option (Grid 12) := box12266_14_gram35_run0Rows.map Grid.ofRows
private theorem box12266_14_gram35_run0_eq : (box12266_14_gram34_left.bind (run row12266Orientation.signs 27 0xa3767263a342a732423132402130a3767263a342a7324231324021307263a3424231324021304231324021304276a394726340313240)) = box12266_14_gram35_run0 := by decide +kernel

private theorem box12266_14_gram35_run : box12266_14_gram34_left.bind (run row12266Orientation.signs 27 0xa3767263a342a732423132402130a3767263a342a7324231324021307263a3424231324021304231324021304276a394726340313240) = box12266_14_gram35_run0 :=
  box12266_14_gram35_run0_eq

private def box12266_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram35_run0 0 0 4 6 (-186760539307032) false).map Grid.toRows)
private def box12266_14_gram35_left : Option (Grid 12) := box12266_14_gram35_leftRows.map Grid.ofRows
private theorem box12266_14_gram35_left_eq : splitChild? row12266Orientation.signs box12266_14_gram35_run0 0 0 4 6 (-186760539307032) false = box12266_14_gram35_left := by decide +kernel

private def box12266_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram35_run0 0 0 4 6 (-186760539307032) true).map Grid.toRows)
private def box12266_14_gram35_right : Option (Grid 12) := box12266_14_gram35_rightRows.map Grid.ofRows
private theorem box12266_14_gram35_right_eq : splitChild? row12266Orientation.signs box12266_14_gram35_run0 0 0 4 6 (-186760539307032) true = box12266_14_gram35_right := by decide +kernel

private def box12266_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram35_left.bind (run row12266Orientation.signs 21 0xa34232404296a37642a39243a342a732324072a993a692a64296a376a96442a372634263a342a7323240))).map Grid.toRows)
private def box12266_14_gram36_run0 : Option (Grid 12) := box12266_14_gram36_run0Rows.map Grid.ofRows
private theorem box12266_14_gram36_run0_eq : (box12266_14_gram35_left.bind (run row12266Orientation.signs 21 0xa34232404296a37642a39243a342a732324072a993a692a64296a376a96442a372634263a342a7323240)) = box12266_14_gram36_run0 := by decide +kernel

private theorem box12266_14_gram36_run : box12266_14_gram35_left.bind (run row12266Orientation.signs 21 0xa34232404296a37642a39243a342a732324072a993a692a64296a376a96442a372634263a342a7323240) = box12266_14_gram36_run0 :=
  box12266_14_gram36_run0_eq

def box12266_14_gram36 : Tree 12 := .close 21 0xa34232404296a37642a39243a342a732324072a993a692a64296a376a96442a372634263a342a7323240
private theorem box12266_14_gram36_checked : box12266_14_gram36.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram36_run (by decide +kernel)

private def box12266_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram35_right.bind (run row12266Orientation.signs 13 0x742074a642967043a732743272a974a692a64296a964a364a732))).map Grid.toRows)
private def box12266_14_gram37_run0 : Option (Grid 12) := box12266_14_gram37_run0Rows.map Grid.ofRows
private theorem box12266_14_gram37_run0_eq : (box12266_14_gram35_right.bind (run row12266Orientation.signs 13 0x742074a642967043a732743272a974a692a64296a964a364a732)) = box12266_14_gram37_run0 := by decide +kernel

private theorem box12266_14_gram37_run : box12266_14_gram35_right.bind (run row12266Orientation.signs 13 0x742074a642967043a732743272a974a692a64296a964a364a732) = box12266_14_gram37_run0 :=
  box12266_14_gram37_run0_eq

def box12266_14_gram37 : Tree 12 := .close 13 0x742074a642967043a732743272a974a692a64296a964a364a732
private theorem box12266_14_gram37_checked : box12266_14_gram37.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram37_run (by decide +kernel)

def box12266_14_gram35 : Tree 12 := .split 27 0xa3767263a342a732423132402130a3767263a342a7324231324021307263a3424231324021304231324021304276a394726340313240 4 6 (-186760539307032) box12266_14_gram36 box12266_14_gram37
private theorem box12266_14_gram35_checked : box12266_14_gram35.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram35_run box12266_14_gram35_left_eq box12266_14_gram35_right_eq box12266_14_gram36_checked box12266_14_gram37_checked

private def box12266_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram34_right.bind (run row12266Orientation.signs 32 0x3276729442a3a243a34274323240431074a64296a376927442a3a7327432324074a64296a37672639243a342a732423140313240213043107263a34242314031324021304310a39442314031324043104031))).map Grid.toRows)
private def box12266_14_gram38_run0 : Option (Grid 12) := box12266_14_gram38_run0Rows.map Grid.ofRows
private theorem box12266_14_gram38_run0_eq : (box12266_14_gram34_right.bind (run row12266Orientation.signs 32 0x3276729442a3a243a34274323240431074a64296a376927442a3a7327432324074a64296a37672639243a342a732423140313240213043107263a34242314031324021304310a39442314031324043104031)) = box12266_14_gram38_run0 := by decide +kernel

private def box12266_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram38_run0.bind (run row12266Orientation.signs 9 0x3276729442a3a243a34274323240431074a6))).map Grid.toRows)
private def box12266_14_gram38_run32 : Option (Grid 12) := box12266_14_gram38_run32Rows.map Grid.ofRows
private theorem box12266_14_gram38_run32_eq : (box12266_14_gram38_run0.bind (run row12266Orientation.signs 9 0x3276729442a3a243a34274323240431074a6)) = box12266_14_gram38_run32 := by decide +kernel

private theorem box12266_14_gram38_run : box12266_14_gram34_right.bind (run row12266Orientation.signs 41 0x3276729442a3a243a34274323240431074a64296a376927442a3a7327432324074a64296a37672639243a342a732423140313240213043107263a34242314031324021304310a39442314031324043104031) = box12266_14_gram38_run32 :=
  run_from_eq row12266Orientation.signs 32 9 0x3276729442a3a243a34274323240431074a64296a376927442a3a7327432324074a64296a37672639243a342a732423140313240213043107263a34242314031324021304310a39442314031324043104031 box12266_14_gram38_run0_eq (box12266_14_gram38_run32_eq)

def box12266_14_gram38 : Tree 12 := .close 41 0x3276729442a3a243a34274323240431074a64296a376927442a3a7327432324074a64296a37672639243a342a732423140313240213043107263a34242314031324021304310a39442314031324043104031
private theorem box12266_14_gram38_checked : box12266_14_gram38.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram38_run (by decide +kernel)

def box12266_14_gram34 : Tree 12 := .split 2 0x93a6a376 3 4 (96485009565133) box12266_14_gram35 box12266_14_gram38
private theorem box12266_14_gram34_checked : box12266_14_gram34.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram34_run box12266_14_gram34_left_eq box12266_14_gram34_right_eq box12266_14_gram35_checked box12266_14_gram38_checked

def box12266_14_gram24 : Tree 12 := .split 5 0x429674a692a6a796a964 3 6 (72029283308753) box12266_14_gram25 box12266_14_gram34
private theorem box12266_14_gram24_checked : box12266_14_gram24.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram24_run box12266_14_gram24_left_eq box12266_14_gram24_right_eq box12266_14_gram25_checked box12266_14_gram34_checked

private def box12266_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram23_right.bind (run row12266Orientation.signs 2 0x74a6a964))).map Grid.toRows)
private def box12266_14_gram39_run0 : Option (Grid 12) := box12266_14_gram39_run0Rows.map Grid.ofRows
private theorem box12266_14_gram39_run0_eq : (box12266_14_gram23_right.bind (run row12266Orientation.signs 2 0x74a6a964)) = box12266_14_gram39_run0 := by decide +kernel

private theorem box12266_14_gram39_run : box12266_14_gram23_right.bind (run row12266Orientation.signs 2 0x74a6a964) = box12266_14_gram39_run0 :=
  box12266_14_gram39_run0_eq

private def box12266_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram39_run0 0 0 3 6 (72029283308753) false).map Grid.toRows)
private def box12266_14_gram39_left : Option (Grid 12) := box12266_14_gram39_leftRows.map Grid.ofRows
private theorem box12266_14_gram39_left_eq : splitChild? row12266Orientation.signs box12266_14_gram39_run0 0 0 3 6 (72029283308753) false = box12266_14_gram39_left := by decide +kernel

private def box12266_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram39_run0 0 0 3 6 (72029283308753) true).map Grid.toRows)
private def box12266_14_gram39_right : Option (Grid 12) := box12266_14_gram39_rightRows.map Grid.ofRows
private theorem box12266_14_gram39_right_eq : splitChild? row12266Orientation.signs box12266_14_gram39_run0 0 0 3 6 (72029283308753) true = box12266_14_gram39_right := by decide +kernel

private def box12266_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram39_left.bind (run row12266Orientation.signs 7 0x74a6a79474a6a794743070636043))).map Grid.toRows)
private def box12266_14_gram40_run0 : Option (Grid 12) := box12266_14_gram40_run0Rows.map Grid.ofRows
private theorem box12266_14_gram40_run0_eq : (box12266_14_gram39_left.bind (run row12266Orientation.signs 7 0x74a6a79474a6a794743070636043)) = box12266_14_gram40_run0 := by decide +kernel

private theorem box12266_14_gram40_run : box12266_14_gram39_left.bind (run row12266Orientation.signs 7 0x74a6a79474a6a794743070636043) = box12266_14_gram40_run0 :=
  box12266_14_gram40_run0_eq

private def box12266_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram40_run0 0 0 3 4 (96485009565133) false).map Grid.toRows)
private def box12266_14_gram40_left : Option (Grid 12) := box12266_14_gram40_leftRows.map Grid.ofRows
private theorem box12266_14_gram40_left_eq : splitChild? row12266Orientation.signs box12266_14_gram40_run0 0 0 3 4 (96485009565133) false = box12266_14_gram40_left := by decide +kernel

private def box12266_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram40_run0 0 0 3 4 (96485009565133) true).map Grid.toRows)
private def box12266_14_gram40_right : Option (Grid 12) := box12266_14_gram40_rightRows.map Grid.ofRows
private theorem box12266_14_gram40_right_eq : splitChild? row12266Orientation.signs box12266_14_gram40_run0 0 0 3 4 (96485009565133) true = box12266_14_gram40_right := by decide +kernel

private def box12266_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram40_left.bind (run row12266Orientation.signs 1 0x7043))).map Grid.toRows)
private def box12266_14_gram41_run0 : Option (Grid 12) := box12266_14_gram41_run0Rows.map Grid.ofRows
private theorem box12266_14_gram41_run0_eq : (box12266_14_gram40_left.bind (run row12266Orientation.signs 1 0x7043)) = box12266_14_gram41_run0 := by decide +kernel

private theorem box12266_14_gram41_run : box12266_14_gram40_left.bind (run row12266Orientation.signs 1 0x7043) = box12266_14_gram41_run0 :=
  box12266_14_gram41_run0_eq

def box12266_14_gram41 : Tree 12 := .close 1 0x7043
private theorem box12266_14_gram41_checked : box12266_14_gram41.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram41_run (by decide +kernel)

private def box12266_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram40_right.bind (run row12266Orientation.signs 4 0x7064607370434031))).map Grid.toRows)
private def box12266_14_gram42_run0 : Option (Grid 12) := box12266_14_gram42_run0Rows.map Grid.ofRows
private theorem box12266_14_gram42_run0_eq : (box12266_14_gram40_right.bind (run row12266Orientation.signs 4 0x7064607370434031)) = box12266_14_gram42_run0 := by decide +kernel

private theorem box12266_14_gram42_run : box12266_14_gram40_right.bind (run row12266Orientation.signs 4 0x7064607370434031) = box12266_14_gram42_run0 :=
  box12266_14_gram42_run0_eq

def box12266_14_gram42 : Tree 12 := .close 4 0x7064607370434031
private theorem box12266_14_gram42_checked : box12266_14_gram42.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram42_run (by decide +kernel)

def box12266_14_gram40 : Tree 12 := .split 7 0x74a6a79474a6a794743070636043 3 4 (96485009565133) box12266_14_gram41 box12266_14_gram42
private theorem box12266_14_gram40_checked : box12266_14_gram40.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram40_run box12266_14_gram40_left_eq box12266_14_gram40_right_eq box12266_14_gram41_checked box12266_14_gram42_checked

private theorem box12266_14_gram43_run : box12266_14_gram39_right.bind (run row12266Orientation.signs 0 0x0) = box12266_14_gram39_right :=
  run_from_zero row12266Orientation.signs 0 box12266_14_gram39_right

private def box12266_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram39_right 0 0 3 4 (96485009565133) false).map Grid.toRows)
private def box12266_14_gram43_left : Option (Grid 12) := box12266_14_gram43_leftRows.map Grid.ofRows
private theorem box12266_14_gram43_left_eq : splitChild? row12266Orientation.signs box12266_14_gram39_right 0 0 3 4 (96485009565133) false = box12266_14_gram43_left := by decide +kernel

private def box12266_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram39_right 0 0 3 4 (96485009565133) true).map Grid.toRows)
private def box12266_14_gram43_right : Option (Grid 12) := box12266_14_gram43_rightRows.map Grid.ofRows
private theorem box12266_14_gram43_right_eq : splitChild? row12266Orientation.signs box12266_14_gram39_right 0 0 3 4 (96485009565133) true = box12266_14_gram43_right := by decide +kernel

private def box12266_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram43_left.bind (run row12266Orientation.signs 2 0xa3944031))).map Grid.toRows)
private def box12266_14_gram44_run0 : Option (Grid 12) := box12266_14_gram44_run0Rows.map Grid.ofRows
private theorem box12266_14_gram44_run0_eq : (box12266_14_gram43_left.bind (run row12266Orientation.signs 2 0xa3944031)) = box12266_14_gram44_run0 := by decide +kernel

private theorem box12266_14_gram44_run : box12266_14_gram43_left.bind (run row12266Orientation.signs 2 0xa3944031) = box12266_14_gram44_run0 :=
  box12266_14_gram44_run0_eq

private def box12266_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram44_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box12266_14_gram44_left : Option (Grid 12) := box12266_14_gram44_leftRows.map Grid.ofRows
private theorem box12266_14_gram44_left_eq : splitChild? row12266Orientation.signs box12266_14_gram44_run0 0 0 4 6 (-141622774436083) false = box12266_14_gram44_left := by decide +kernel

private def box12266_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram44_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box12266_14_gram44_right : Option (Grid 12) := box12266_14_gram44_rightRows.map Grid.ofRows
private theorem box12266_14_gram44_right_eq : splitChild? row12266Orientation.signs box12266_14_gram44_run0 0 0 4 6 (-141622774436083) true = box12266_14_gram44_right := by decide +kernel

private def box12266_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram44_left.bind (run row12266Orientation.signs 32 0x207660a47294a0949074a964a06464a342a3607370436043a342a04270424231403132407430213043a6a376427663a472634263706360436032904132404296a37674a692a6a796a964a364))).map Grid.toRows)
private def box12266_14_gram45_run0 : Option (Grid 12) := box12266_14_gram45_run0Rows.map Grid.ofRows
private theorem box12266_14_gram45_run0_eq : (box12266_14_gram44_left.bind (run row12266Orientation.signs 32 0x207660a47294a0949074a964a06464a342a3607370436043a342a04270424231403132407430213043a6a376427663a472634263706360436032904132404296a37674a692a6a796a964a364)) = box12266_14_gram45_run0 := by decide +kernel

private def box12266_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram45_run0.bind (run row12266Orientation.signs 6 0x207660a47294a0949074a964))).map Grid.toRows)
private def box12266_14_gram45_run32 : Option (Grid 12) := box12266_14_gram45_run32Rows.map Grid.ofRows
private theorem box12266_14_gram45_run32_eq : (box12266_14_gram45_run0.bind (run row12266Orientation.signs 6 0x207660a47294a0949074a964)) = box12266_14_gram45_run32 := by decide +kernel

private theorem box12266_14_gram45_run : box12266_14_gram44_left.bind (run row12266Orientation.signs 38 0x207660a47294a0949074a964a06464a342a3607370436043a342a04270424231403132407430213043a6a376427663a472634263706360436032904132404296a37674a692a6a796a964a364) = box12266_14_gram45_run32 :=
  run_from_eq row12266Orientation.signs 32 6 0x207660a47294a0949074a964a06464a342a3607370436043a342a04270424231403132407430213043a6a376427663a472634263706360436032904132404296a37674a692a6a796a964a364 box12266_14_gram45_run0_eq (box12266_14_gram45_run32_eq)

def box12266_14_gram45 : Tree 12 := .close 38 0x207660a47294a0949074a964a06464a342a3607370436043a342a04270424231403132407430213043a6a376427663a472634263706360436032904132404296a37674a692a6a796a964a364
private theorem box12266_14_gram45_checked : box12266_14_gram45.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram45_run (by decide +kernel)

private def box12266_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram44_right.bind (run row12266Orientation.signs 18 0xa342427142a03240213074a6a3764276a076a794726342633260743074a6429670636043))).map Grid.toRows)
private def box12266_14_gram46_run0 : Option (Grid 12) := box12266_14_gram46_run0Rows.map Grid.ofRows
private theorem box12266_14_gram46_run0_eq : (box12266_14_gram44_right.bind (run row12266Orientation.signs 18 0xa342427142a03240213074a6a3764276a076a794726342633260743074a6429670636043)) = box12266_14_gram46_run0 := by decide +kernel

private theorem box12266_14_gram46_run : box12266_14_gram44_right.bind (run row12266Orientation.signs 18 0xa342427142a03240213074a6a3764276a076a794726342633260743074a6429670636043) = box12266_14_gram46_run0 :=
  box12266_14_gram46_run0_eq

def box12266_14_gram46 : Tree 12 := .close 18 0xa342427142a03240213074a6a3764276a076a794726342633260743074a6429670636043
private theorem box12266_14_gram46_checked : box12266_14_gram46.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram46_run (by decide +kernel)

def box12266_14_gram44 : Tree 12 := .split 2 0xa3944031 4 6 (-141622774436083) box12266_14_gram45 box12266_14_gram46
private theorem box12266_14_gram44_checked : box12266_14_gram44.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram44_run box12266_14_gram44_left_eq box12266_14_gram44_right_eq box12266_14_gram45_checked box12266_14_gram46_checked

private def box12266_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram43_right.bind (run row12266Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box12266_14_gram47_run0 : Option (Grid 12) := box12266_14_gram47_run0Rows.map Grid.ofRows
private theorem box12266_14_gram47_run0_eq : (box12266_14_gram43_right.bind (run row12266Orientation.signs 3 0x403143104031)) = box12266_14_gram47_run0 := by decide +kernel

private theorem box12266_14_gram47_run : box12266_14_gram43_right.bind (run row12266Orientation.signs 3 0x403143104031) = box12266_14_gram47_run0 :=
  box12266_14_gram47_run0_eq

private def box12266_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram47_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box12266_14_gram47_left : Option (Grid 12) := box12266_14_gram47_leftRows.map Grid.ofRows
private theorem box12266_14_gram47_left_eq : splitChild? row12266Orientation.signs box12266_14_gram47_run0 0 0 4 6 (-141622774436083) false = box12266_14_gram47_left := by decide +kernel

private def box12266_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram47_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box12266_14_gram47_right : Option (Grid 12) := box12266_14_gram47_rightRows.map Grid.ofRows
private theorem box12266_14_gram47_right_eq : splitChild? row12266Orientation.signs box12266_14_gram47_run0 0 0 4 6 (-141622774436083) true = box12266_14_gram47_right := by decide +kernel

private def box12266_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram47_left.bind (run row12266Orientation.signs 25 0x74327240324074a6429672639243a7324231a7213240a1402130a3949364726370636043a042603242313240429692a6a964))).map Grid.toRows)
private def box12266_14_gram48_run0 : Option (Grid 12) := box12266_14_gram48_run0Rows.map Grid.ofRows
private theorem box12266_14_gram48_run0_eq : (box12266_14_gram47_left.bind (run row12266Orientation.signs 25 0x74327240324074a6429672639243a7324231a7213240a1402130a3949364726370636043a042603242313240429692a6a964)) = box12266_14_gram48_run0 := by decide +kernel

private theorem box12266_14_gram48_run : box12266_14_gram47_left.bind (run row12266Orientation.signs 25 0x74327240324074a6429672639243a7324231a7213240a1402130a3949364726370636043a042603242313240429692a6a964) = box12266_14_gram48_run0 :=
  box12266_14_gram48_run0_eq

def box12266_14_gram48 : Tree 12 := .close 25 0x74327240324074a6429672639243a7324231a7213240a1402130a3949364726370636043a042603242313240429692a6a964
private theorem box12266_14_gram48_checked : box12266_14_gram48.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram48_run (by decide +kernel)

private def box12266_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram47_right.bind (run row12266Orientation.signs 6 0x304143606340604340314310))).map Grid.toRows)
private def box12266_14_gram49_run0 : Option (Grid 12) := box12266_14_gram49_run0Rows.map Grid.ofRows
private theorem box12266_14_gram49_run0_eq : (box12266_14_gram47_right.bind (run row12266Orientation.signs 6 0x304143606340604340314310)) = box12266_14_gram49_run0 := by decide +kernel

private theorem box12266_14_gram49_run : box12266_14_gram47_right.bind (run row12266Orientation.signs 6 0x304143606340604340314310) = box12266_14_gram49_run0 :=
  box12266_14_gram49_run0_eq

def box12266_14_gram49 : Tree 12 := .close 6 0x304143606340604340314310
private theorem box12266_14_gram49_checked : box12266_14_gram49.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram49_run (by decide +kernel)

def box12266_14_gram47 : Tree 12 := .split 3 0x403143104031 4 6 (-141622774436083) box12266_14_gram48 box12266_14_gram49
private theorem box12266_14_gram47_checked : box12266_14_gram47.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram47_run box12266_14_gram47_left_eq box12266_14_gram47_right_eq box12266_14_gram48_checked box12266_14_gram49_checked

def box12266_14_gram43 : Tree 12 := .split 0 0x0 3 4 (96485009565133) box12266_14_gram44 box12266_14_gram47
private theorem box12266_14_gram43_checked : box12266_14_gram43.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram43_run box12266_14_gram43_left_eq box12266_14_gram43_right_eq box12266_14_gram44_checked box12266_14_gram47_checked

def box12266_14_gram39 : Tree 12 := .split 2 0x74a6a964 3 6 (72029283308753) box12266_14_gram40 box12266_14_gram43
private theorem box12266_14_gram39_checked : box12266_14_gram39.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram39_run box12266_14_gram39_left_eq box12266_14_gram39_right_eq box12266_14_gram40_checked box12266_14_gram43_checked

def box12266_14_gram23 : Tree 12 := .split 1 0x4031 4 6 (-164191656871557) box12266_14_gram24 box12266_14_gram39
private theorem box12266_14_gram23_checked : box12266_14_gram23.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram23_run box12266_14_gram23_left_eq box12266_14_gram23_right_eq box12266_14_gram24_checked box12266_14_gram39_checked

def box12266_14_gram3 : Tree 12 := .split 0 0x0 3 4 (73916127129659) box12266_14_gram4 box12266_14_gram23
private theorem box12266_14_gram3_checked : box12266_14_gram3.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram3_run box12266_14_gram3_left_eq box12266_14_gram3_right_eq box12266_14_gram4_checked box12266_14_gram23_checked

private def box12266_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram2_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_14_gram50_run0 : Option (Grid 12) := box12266_14_gram50_run0Rows.map Grid.ofRows
private theorem box12266_14_gram50_run0_eq : (box12266_14_gram2_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_14_gram50_run0 := by decide +kernel

private theorem box12266_14_gram50_run : box12266_14_gram2_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_14_gram50_run0 :=
  box12266_14_gram50_run0_eq

private def box12266_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram50_run0 0 0 3 4 (73916127129659) false).map Grid.toRows)
private def box12266_14_gram50_left : Option (Grid 12) := box12266_14_gram50_leftRows.map Grid.ofRows
private theorem box12266_14_gram50_left_eq : splitChild? row12266Orientation.signs box12266_14_gram50_run0 0 0 3 4 (73916127129659) false = box12266_14_gram50_left := by decide +kernel

private def box12266_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram50_run0 0 0 3 4 (73916127129659) true).map Grid.toRows)
private def box12266_14_gram50_right : Option (Grid 12) := box12266_14_gram50_rightRows.map Grid.ofRows
private theorem box12266_14_gram50_right_eq : splitChild? row12266Orientation.signs box12266_14_gram50_run0 0 0 3 4 (73916127129659) true = box12266_14_gram50_right := by decide +kernel

private def box12266_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram50_left.bind (run row12266Orientation.signs 4 0xa376639474314031))).map Grid.toRows)
private def box12266_14_gram51_run0 : Option (Grid 12) := box12266_14_gram51_run0Rows.map Grid.ofRows
private theorem box12266_14_gram51_run0_eq : (box12266_14_gram50_left.bind (run row12266Orientation.signs 4 0xa376639474314031)) = box12266_14_gram51_run0 := by decide +kernel

private theorem box12266_14_gram51_run : box12266_14_gram50_left.bind (run row12266Orientation.signs 4 0xa376639474314031) = box12266_14_gram51_run0 :=
  box12266_14_gram51_run0_eq

private def box12266_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram51_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box12266_14_gram51_left : Option (Grid 12) := box12266_14_gram51_leftRows.map Grid.ofRows
private theorem box12266_14_gram51_left_eq : splitChild? row12266Orientation.signs box12266_14_gram51_run0 0 0 4 6 (-164191656871557) false = box12266_14_gram51_left := by decide +kernel

private def box12266_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram51_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box12266_14_gram51_right : Option (Grid 12) := box12266_14_gram51_rightRows.map Grid.ofRows
private theorem box12266_14_gram51_right_eq : splitChild? row12266Orientation.signs box12266_14_gram51_run0 0 0 4 6 (-164191656871557) true = box12266_14_gram51_right := by decide +kernel

private def box12266_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram51_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964))).map Grid.toRows)
private def box12266_14_gram52_run0 : Option (Grid 12) := box12266_14_gram52_run0Rows.map Grid.ofRows
private theorem box12266_14_gram52_run0_eq : (box12266_14_gram51_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964)) = box12266_14_gram52_run0 := by decide +kernel

private theorem box12266_14_gram52_run : box12266_14_gram51_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964) = box12266_14_gram52_run0 :=
  box12266_14_gram52_run0_eq

private def box12266_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram52_run0 0 0 3 6 (152341970560608) false).map Grid.toRows)
private def box12266_14_gram52_left : Option (Grid 12) := box12266_14_gram52_leftRows.map Grid.ofRows
private theorem box12266_14_gram52_left_eq : splitChild? row12266Orientation.signs box12266_14_gram52_run0 0 0 3 6 (152341970560608) false = box12266_14_gram52_left := by decide +kernel

private def box12266_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram52_run0 0 0 3 6 (152341970560608) true).map Grid.toRows)
private def box12266_14_gram52_right : Option (Grid 12) := box12266_14_gram52_rightRows.map Grid.ofRows
private theorem box12266_14_gram52_right_eq : splitChild? row12266Orientation.signs box12266_14_gram52_run0 0 0 3 6 (152341970560608) true = box12266_14_gram52_right := by decide +kernel

private def box12266_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram52_left.bind (run row12266Orientation.signs 30 0x714242717241742142302130321072a932a974a693a64296a37692a3a793a9637263a943213032a993a6a396a37692a3a943a796a396a94393a6a376))).map Grid.toRows)
private def box12266_14_gram53_run0 : Option (Grid 12) := box12266_14_gram53_run0Rows.map Grid.ofRows
private theorem box12266_14_gram53_run0_eq : (box12266_14_gram52_left.bind (run row12266Orientation.signs 30 0x714242717241742142302130321072a932a974a693a64296a37692a3a793a9637263a943213032a993a6a396a37692a3a943a796a396a94393a6a376)) = box12266_14_gram53_run0 := by decide +kernel

private theorem box12266_14_gram53_run : box12266_14_gram52_left.bind (run row12266Orientation.signs 30 0x714242717241742142302130321072a932a974a693a64296a37692a3a793a9637263a943213032a993a6a396a37692a3a943a796a396a94393a6a376) = box12266_14_gram53_run0 :=
  box12266_14_gram53_run0_eq

def box12266_14_gram53 : Tree 12 := .close 30 0x714242717241742142302130321072a932a974a693a64296a37692a3a793a9637263a943213032a993a6a396a37692a3a943a796a396a94393a6a376
private theorem box12266_14_gram53_checked : box12266_14_gram53.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram53_run (by decide +kernel)

private def box12266_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram52_right.bind (run row12266Orientation.signs 7 0xa376a394a793a96393a6a396a376))).map Grid.toRows)
private def box12266_14_gram54_run0 : Option (Grid 12) := box12266_14_gram54_run0Rows.map Grid.ofRows
private theorem box12266_14_gram54_run0_eq : (box12266_14_gram52_right.bind (run row12266Orientation.signs 7 0xa376a394a793a96393a6a396a376)) = box12266_14_gram54_run0 := by decide +kernel

private theorem box12266_14_gram54_run : box12266_14_gram52_right.bind (run row12266Orientation.signs 7 0xa376a394a793a96393a6a396a376) = box12266_14_gram54_run0 :=
  box12266_14_gram54_run0_eq

def box12266_14_gram54 : Tree 12 := .close 7 0xa376a394a793a96393a6a396a376
private theorem box12266_14_gram54_checked : box12266_14_gram54.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram54_run (by decide +kernel)

def box12266_14_gram52 : Tree 12 := .split 4 0xa796a3966394a964 3 6 (152341970560608) box12266_14_gram53 box12266_14_gram54
private theorem box12266_14_gram52_checked : box12266_14_gram52.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram52_run box12266_14_gram52_left_eq box12266_14_gram52_right_eq box12266_14_gram53_checked box12266_14_gram54_checked

private def box12266_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram51_right.bind (run row12266Orientation.signs 5 0xa39474a693a6a394a964))).map Grid.toRows)
private def box12266_14_gram55_run0 : Option (Grid 12) := box12266_14_gram55_run0Rows.map Grid.ofRows
private theorem box12266_14_gram55_run0_eq : (box12266_14_gram51_right.bind (run row12266Orientation.signs 5 0xa39474a693a6a394a964)) = box12266_14_gram55_run0 := by decide +kernel

private theorem box12266_14_gram55_run : box12266_14_gram51_right.bind (run row12266Orientation.signs 5 0xa39474a693a6a394a964) = box12266_14_gram55_run0 :=
  box12266_14_gram55_run0_eq

private def box12266_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram55_run0 0 0 3 6 (158352069831199) false).map Grid.toRows)
private def box12266_14_gram55_left : Option (Grid 12) := box12266_14_gram55_leftRows.map Grid.ofRows
private theorem box12266_14_gram55_left_eq : splitChild? row12266Orientation.signs box12266_14_gram55_run0 0 0 3 6 (158352069831199) false = box12266_14_gram55_left := by decide +kernel

private def box12266_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram55_run0 0 0 3 6 (158352069831199) true).map Grid.toRows)
private def box12266_14_gram55_right : Option (Grid 12) := box12266_14_gram55_rightRows.map Grid.ofRows
private theorem box12266_14_gram55_right_eq : splitChild? row12266Orientation.signs box12266_14_gram55_run0 0 0 3 6 (158352069831199) true = box12266_14_gram55_right := by decide +kernel

private def box12266_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram55_left.bind (run row12266Orientation.signs 4 0x93a6a39493a6a376))).map Grid.toRows)
private def box12266_14_gram56_run0 : Option (Grid 12) := box12266_14_gram56_run0Rows.map Grid.ofRows
private theorem box12266_14_gram56_run0_eq : (box12266_14_gram55_left.bind (run row12266Orientation.signs 4 0x93a6a39493a6a376)) = box12266_14_gram56_run0 := by decide +kernel

private theorem box12266_14_gram56_run : box12266_14_gram55_left.bind (run row12266Orientation.signs 4 0x93a6a39493a6a376) = box12266_14_gram56_run0 :=
  box12266_14_gram56_run0_eq

private def box12266_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram56_run0 0 0 3 4 (51347244694184) false).map Grid.toRows)
private def box12266_14_gram56_left : Option (Grid 12) := box12266_14_gram56_leftRows.map Grid.ofRows
private theorem box12266_14_gram56_left_eq : splitChild? row12266Orientation.signs box12266_14_gram56_run0 0 0 3 4 (51347244694184) false = box12266_14_gram56_left := by decide +kernel

private def box12266_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram56_run0 0 0 3 4 (51347244694184) true).map Grid.toRows)
private def box12266_14_gram56_right : Option (Grid 12) := box12266_14_gram56_rightRows.map Grid.ofRows
private theorem box12266_14_gram56_right_eq : splitChild? row12266Orientation.signs box12266_14_gram56_run0 0 0 3 4 (51347244694184) true = box12266_14_gram56_right := by decide +kernel

private def box12266_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram56_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3))).map Grid.toRows)
private def box12266_14_gram57_run0 : Option (Grid 12) := box12266_14_gram57_run0Rows.map Grid.ofRows
private theorem box12266_14_gram57_run0_eq : (box12266_14_gram56_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3)) = box12266_14_gram57_run0 := by decide +kernel

private theorem box12266_14_gram57_run : box12266_14_gram56_left.bind (run row12266Orientation.signs 4 0x63a4a394a96464a3) = box12266_14_gram57_run0 :=
  box12266_14_gram57_run0_eq

def box12266_14_gram57 : Tree 12 := .close 4 0x63a4a394a96464a3
private theorem box12266_14_gram57_checked : box12266_14_gram57.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram57_run (by decide +kernel)

private def box12266_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram56_right.bind (run row12266Orientation.signs 2 0x93a6a394))).map Grid.toRows)
private def box12266_14_gram58_run0 : Option (Grid 12) := box12266_14_gram58_run0Rows.map Grid.ofRows
private theorem box12266_14_gram58_run0_eq : (box12266_14_gram56_right.bind (run row12266Orientation.signs 2 0x93a6a394)) = box12266_14_gram58_run0 := by decide +kernel

private theorem box12266_14_gram58_run : box12266_14_gram56_right.bind (run row12266Orientation.signs 2 0x93a6a394) = box12266_14_gram58_run0 :=
  box12266_14_gram58_run0_eq

private def box12266_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram58_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box12266_14_gram58_left : Option (Grid 12) := box12266_14_gram58_leftRows.map Grid.ofRows
private theorem box12266_14_gram58_left_eq : splitChild? row12266Orientation.signs box12266_14_gram58_run0 0 0 4 6 (-141622774436083) false = box12266_14_gram58_left := by decide +kernel

private def box12266_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram58_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box12266_14_gram58_right : Option (Grid 12) := box12266_14_gram58_rightRows.map Grid.ofRows
private theorem box12266_14_gram58_right_eq : splitChild? row12266Orientation.signs box12266_14_gram58_run0 0 0 4 6 (-141622774436083) true = box12266_14_gram58_right := by decide +kernel

private def box12266_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram58_left.bind (run row12266Orientation.signs 8 0x76a3a793a943a37693a4a794a394a964))).map Grid.toRows)
private def box12266_14_gram59_run0 : Option (Grid 12) := box12266_14_gram59_run0Rows.map Grid.ofRows
private theorem box12266_14_gram59_run0_eq : (box12266_14_gram58_left.bind (run row12266Orientation.signs 8 0x76a3a793a943a37693a4a794a394a964)) = box12266_14_gram59_run0 := by decide +kernel

private theorem box12266_14_gram59_run : box12266_14_gram58_left.bind (run row12266Orientation.signs 8 0x76a3a793a943a37693a4a794a394a964) = box12266_14_gram59_run0 :=
  box12266_14_gram59_run0_eq

def box12266_14_gram59 : Tree 12 := .close 8 0x76a3a793a943a37693a4a794a394a964
private theorem box12266_14_gram59_checked : box12266_14_gram59.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram59_run (by decide +kernel)

private def box12266_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram58_right.bind (run row12266Orientation.signs 4 0xa37663a4a394a964))).map Grid.toRows)
private def box12266_14_gram60_run0 : Option (Grid 12) := box12266_14_gram60_run0Rows.map Grid.ofRows
private theorem box12266_14_gram60_run0_eq : (box12266_14_gram58_right.bind (run row12266Orientation.signs 4 0xa37663a4a394a964)) = box12266_14_gram60_run0 := by decide +kernel

private theorem box12266_14_gram60_run : box12266_14_gram58_right.bind (run row12266Orientation.signs 4 0xa37663a4a394a964) = box12266_14_gram60_run0 :=
  box12266_14_gram60_run0_eq

def box12266_14_gram60 : Tree 12 := .close 4 0xa37663a4a394a964
private theorem box12266_14_gram60_checked : box12266_14_gram60.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram60_run (by decide +kernel)

def box12266_14_gram58 : Tree 12 := .split 2 0x93a6a394 4 6 (-141622774436083) box12266_14_gram59 box12266_14_gram60
private theorem box12266_14_gram58_checked : box12266_14_gram58.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram58_run box12266_14_gram58_left_eq box12266_14_gram58_right_eq box12266_14_gram59_checked box12266_14_gram60_checked

def box12266_14_gram56 : Tree 12 := .split 4 0x93a6a39493a6a376 3 4 (51347244694184) box12266_14_gram57 box12266_14_gram58
private theorem box12266_14_gram56_checked : box12266_14_gram56.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram56_run box12266_14_gram56_left_eq box12266_14_gram56_right_eq box12266_14_gram57_checked box12266_14_gram58_checked

private def box12266_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram55_right.bind (run row12266Orientation.signs 27 0x7432427172614261724174212130321032a774a6429692764276a394a7327261726032606130213093a6a37632767083608387637063))).map Grid.toRows)
private def box12266_14_gram61_run0 : Option (Grid 12) := box12266_14_gram61_run0Rows.map Grid.ofRows
private theorem box12266_14_gram61_run0_eq : (box12266_14_gram55_right.bind (run row12266Orientation.signs 27 0x7432427172614261724174212130321032a774a6429692764276a394a7327261726032606130213093a6a37632767083608387637063)) = box12266_14_gram61_run0 := by decide +kernel

private theorem box12266_14_gram61_run : box12266_14_gram55_right.bind (run row12266Orientation.signs 27 0x7432427172614261724174212130321032a774a6429692764276a394a7327261726032606130213093a6a37632767083608387637063) = box12266_14_gram61_run0 :=
  box12266_14_gram61_run0_eq

def box12266_14_gram61 : Tree 12 := .close 27 0x7432427172614261724174212130321032a774a6429692764276a394a7327261726032606130213093a6a37632767083608387637063
private theorem box12266_14_gram61_checked : box12266_14_gram61.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram61_run (by decide +kernel)

def box12266_14_gram55 : Tree 12 := .split 5 0xa39474a693a6a394a964 3 6 (158352069831199) box12266_14_gram56 box12266_14_gram61
private theorem box12266_14_gram55_checked : box12266_14_gram55.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram55_run box12266_14_gram55_left_eq box12266_14_gram55_right_eq box12266_14_gram56_checked box12266_14_gram61_checked

def box12266_14_gram51 : Tree 12 := .split 4 0xa376639474314031 4 6 (-164191656871557) box12266_14_gram52 box12266_14_gram55
private theorem box12266_14_gram51_checked : box12266_14_gram51.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram51_run box12266_14_gram51_left_eq box12266_14_gram51_right_eq box12266_14_gram52_checked box12266_14_gram55_checked

private def box12266_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram50_right.bind (run row12266Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12266_14_gram62_run0 : Option (Grid 12) := box12266_14_gram62_run0Rows.map Grid.ofRows
private theorem box12266_14_gram62_run0_eq : (box12266_14_gram50_right.bind (run row12266Orientation.signs 1 0x4031)) = box12266_14_gram62_run0 := by decide +kernel

private theorem box12266_14_gram62_run : box12266_14_gram50_right.bind (run row12266Orientation.signs 1 0x4031) = box12266_14_gram62_run0 :=
  box12266_14_gram62_run0_eq

private def box12266_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram62_run0 0 0 4 6 (-164191656871557) false).map Grid.toRows)
private def box12266_14_gram62_left : Option (Grid 12) := box12266_14_gram62_leftRows.map Grid.ofRows
private theorem box12266_14_gram62_left_eq : splitChild? row12266Orientation.signs box12266_14_gram62_run0 0 0 4 6 (-164191656871557) false = box12266_14_gram62_left := by decide +kernel

private def box12266_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram62_run0 0 0 4 6 (-164191656871557) true).map Grid.toRows)
private def box12266_14_gram62_right : Option (Grid 12) := box12266_14_gram62_rightRows.map Grid.ofRows
private theorem box12266_14_gram62_right_eq : splitChild? row12266Orientation.signs box12266_14_gram62_run0 0 0 4 6 (-164191656871557) true = box12266_14_gram62_right := by decide +kernel

private def box12266_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram62_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964))).map Grid.toRows)
private def box12266_14_gram63_run0 : Option (Grid 12) := box12266_14_gram63_run0Rows.map Grid.ofRows
private theorem box12266_14_gram63_run0_eq : (box12266_14_gram62_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964)) = box12266_14_gram63_run0 := by decide +kernel

private theorem box12266_14_gram63_run : box12266_14_gram62_left.bind (run row12266Orientation.signs 4 0xa796a3966394a964) = box12266_14_gram63_run0 :=
  box12266_14_gram63_run0_eq

private def box12266_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram63_run0 0 0 3 6 (148021922110938) false).map Grid.toRows)
private def box12266_14_gram63_left : Option (Grid 12) := box12266_14_gram63_leftRows.map Grid.ofRows
private theorem box12266_14_gram63_left_eq : splitChild? row12266Orientation.signs box12266_14_gram63_run0 0 0 3 6 (148021922110938) false = box12266_14_gram63_left := by decide +kernel

private def box12266_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram63_run0 0 0 3 6 (148021922110938) true).map Grid.toRows)
private def box12266_14_gram63_right : Option (Grid 12) := box12266_14_gram63_rightRows.map Grid.ofRows
private theorem box12266_14_gram63_right_eq : splitChild? row12266Orientation.signs box12266_14_gram63_run0 0 0 3 6 (148021922110938) true = box12266_14_gram63_right := by decide +kernel

private def box12266_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram63_left.bind (run row12266Orientation.signs 4 0x429692a393a6a376))).map Grid.toRows)
private def box12266_14_gram64_run0 : Option (Grid 12) := box12266_14_gram64_run0Rows.map Grid.ofRows
private theorem box12266_14_gram64_run0_eq : (box12266_14_gram63_left.bind (run row12266Orientation.signs 4 0x429692a393a6a376)) = box12266_14_gram64_run0 := by decide +kernel

private theorem box12266_14_gram64_run : box12266_14_gram63_left.bind (run row12266Orientation.signs 4 0x429692a393a6a376) = box12266_14_gram64_run0 :=
  box12266_14_gram64_run0_eq

private def box12266_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram64_run0 0 0 3 4 (96485009565133) false).map Grid.toRows)
private def box12266_14_gram64_left : Option (Grid 12) := box12266_14_gram64_leftRows.map Grid.ofRows
private theorem box12266_14_gram64_left_eq : splitChild? row12266Orientation.signs box12266_14_gram64_run0 0 0 3 4 (96485009565133) false = box12266_14_gram64_left := by decide +kernel

private def box12266_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram64_run0 0 0 3 4 (96485009565133) true).map Grid.toRows)
private def box12266_14_gram64_right : Option (Grid 12) := box12266_14_gram64_rightRows.map Grid.ofRows
private theorem box12266_14_gram64_right_eq : splitChild? row12266Orientation.signs box12266_14_gram64_run0 0 0 3 4 (96485009565133) true = box12266_14_gram64_right := by decide +kernel

private def box12266_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram64_left.bind (run row12266Orientation.signs 15 0xa342a37642a3a7934263a943a342a7323240429692a37263426340313240))).map Grid.toRows)
private def box12266_14_gram65_run0 : Option (Grid 12) := box12266_14_gram65_run0Rows.map Grid.ofRows
private theorem box12266_14_gram65_run0_eq : (box12266_14_gram64_left.bind (run row12266Orientation.signs 15 0xa342a37642a3a7934263a943a342a7323240429692a37263426340313240)) = box12266_14_gram65_run0 := by decide +kernel

private theorem box12266_14_gram65_run : box12266_14_gram64_left.bind (run row12266Orientation.signs 15 0xa342a37642a3a7934263a943a342a7323240429692a37263426340313240) = box12266_14_gram65_run0 :=
  box12266_14_gram65_run0_eq

def box12266_14_gram65 : Tree 12 := .close 15 0xa342a37642a3a7934263a943a342a7323240429692a37263426340313240
private theorem box12266_14_gram65_checked : box12266_14_gram65.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram65_run (by decide +kernel)

private def box12266_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram64_right.bind (run row12266Orientation.signs 27 0xa04343a2a342a04232404310a376a094426390439062a74274326032403132404310429692a372634263403132407430431042634031))).map Grid.toRows)
private def box12266_14_gram66_run0 : Option (Grid 12) := box12266_14_gram66_run0Rows.map Grid.ofRows
private theorem box12266_14_gram66_run0_eq : (box12266_14_gram64_right.bind (run row12266Orientation.signs 27 0xa04343a2a342a04232404310a376a094426390439062a74274326032403132404310429692a372634263403132407430431042634031)) = box12266_14_gram66_run0 := by decide +kernel

private theorem box12266_14_gram66_run : box12266_14_gram64_right.bind (run row12266Orientation.signs 27 0xa04343a2a342a04232404310a376a094426390439062a74274326032403132404310429692a372634263403132407430431042634031) = box12266_14_gram66_run0 :=
  box12266_14_gram66_run0_eq

def box12266_14_gram66 : Tree 12 := .close 27 0xa04343a2a342a04232404310a376a094426390439062a74274326032403132404310429692a372634263403132407430431042634031
private theorem box12266_14_gram66_checked : box12266_14_gram66.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram66_run (by decide +kernel)

def box12266_14_gram64 : Tree 12 := .split 4 0x429692a393a6a376 3 4 (96485009565133) box12266_14_gram65 box12266_14_gram66
private theorem box12266_14_gram64_checked : box12266_14_gram64.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram64_run box12266_14_gram64_left_eq box12266_14_gram64_right_eq box12266_14_gram65_checked box12266_14_gram66_checked

private def box12266_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram63_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376))).map Grid.toRows)
private def box12266_14_gram67_run0 : Option (Grid 12) := box12266_14_gram67_run0Rows.map Grid.ofRows
private theorem box12266_14_gram67_run0_eq : (box12266_14_gram63_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376)) = box12266_14_gram67_run0 := by decide +kernel

private theorem box12266_14_gram67_run : box12266_14_gram63_right.bind (run row12266Orientation.signs 10 0x432032a94296a376a96492a3a793649393a6a376) = box12266_14_gram67_run0 :=
  box12266_14_gram67_run0_eq

def box12266_14_gram67 : Tree 12 := .close 10 0x432032a94296a376a96492a3a793649393a6a376
private theorem box12266_14_gram67_checked : box12266_14_gram67.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram67_run (by decide +kernel)

def box12266_14_gram63 : Tree 12 := .split 4 0xa796a3966394a964 3 6 (148021922110938) box12266_14_gram64 box12266_14_gram67
private theorem box12266_14_gram63_checked : box12266_14_gram63.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram63_run box12266_14_gram63_left_eq box12266_14_gram63_right_eq box12266_14_gram64_checked box12266_14_gram67_checked

private def box12266_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram62_right.bind (run row12266Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12266_14_gram68_run0 : Option (Grid 12) := box12266_14_gram68_run0Rows.map Grid.ofRows
private theorem box12266_14_gram68_run0_eq : (box12266_14_gram62_right.bind (run row12266Orientation.signs 1 0xa964)) = box12266_14_gram68_run0 := by decide +kernel

private theorem box12266_14_gram68_run : box12266_14_gram62_right.bind (run row12266Orientation.signs 1 0xa964) = box12266_14_gram68_run0 :=
  box12266_14_gram68_run0_eq

private def box12266_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram68_run0 0 0 3 6 (158531125408841) false).map Grid.toRows)
private def box12266_14_gram68_left : Option (Grid 12) := box12266_14_gram68_leftRows.map Grid.ofRows
private theorem box12266_14_gram68_left_eq : splitChild? row12266Orientation.signs box12266_14_gram68_run0 0 0 3 6 (158531125408841) false = box12266_14_gram68_left := by decide +kernel

private def box12266_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram68_run0 0 0 3 6 (158531125408841) true).map Grid.toRows)
private def box12266_14_gram68_right : Option (Grid 12) := box12266_14_gram68_rightRows.map Grid.ofRows
private theorem box12266_14_gram68_right_eq : splitChild? row12266Orientation.signs box12266_14_gram68_run0 0 0 3 6 (158531125408841) true = box12266_14_gram68_right := by decide +kernel

private def box12266_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram68_left.bind (run row12266Orientation.signs 3 0xa37672637063))).map Grid.toRows)
private def box12266_14_gram69_run0 : Option (Grid 12) := box12266_14_gram69_run0Rows.map Grid.ofRows
private theorem box12266_14_gram69_run0_eq : (box12266_14_gram68_left.bind (run row12266Orientation.signs 3 0xa37672637063)) = box12266_14_gram69_run0 := by decide +kernel

private theorem box12266_14_gram69_run : box12266_14_gram68_left.bind (run row12266Orientation.signs 3 0xa37672637063) = box12266_14_gram69_run0 :=
  box12266_14_gram69_run0_eq

private def box12266_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram69_run0 0 0 3 4 (96485009565133) false).map Grid.toRows)
private def box12266_14_gram69_left : Option (Grid 12) := box12266_14_gram69_leftRows.map Grid.ofRows
private theorem box12266_14_gram69_left_eq : splitChild? row12266Orientation.signs box12266_14_gram69_run0 0 0 3 4 (96485009565133) false = box12266_14_gram69_left := by decide +kernel

private def box12266_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram69_run0 0 0 3 4 (96485009565133) true).map Grid.toRows)
private def box12266_14_gram69_right : Option (Grid 12) := box12266_14_gram69_rightRows.map Grid.ofRows
private theorem box12266_14_gram69_right_eq : splitChild? row12266Orientation.signs box12266_14_gram69_run0 0 0 3 4 (96485009565133) true = box12266_14_gram69_right := by decide +kernel

private def box12266_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram69_left.bind (run row12266Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box12266_14_gram70_run0 : Option (Grid 12) := box12266_14_gram70_run0Rows.map Grid.ofRows
private theorem box12266_14_gram70_run0_eq : (box12266_14_gram69_left.bind (run row12266Orientation.signs 2 0x42104031)) = box12266_14_gram70_run0 := by decide +kernel

private theorem box12266_14_gram70_run : box12266_14_gram69_left.bind (run row12266Orientation.signs 2 0x42104031) = box12266_14_gram70_run0 :=
  box12266_14_gram70_run0_eq

private def box12266_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram70_run0 0 0 4 6 (-141622774436083) false).map Grid.toRows)
private def box12266_14_gram70_left : Option (Grid 12) := box12266_14_gram70_leftRows.map Grid.ofRows
private theorem box12266_14_gram70_left_eq : splitChild? row12266Orientation.signs box12266_14_gram70_run0 0 0 4 6 (-141622774436083) false = box12266_14_gram70_left := by decide +kernel

private def box12266_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram70_run0 0 0 4 6 (-141622774436083) true).map Grid.toRows)
private def box12266_14_gram70_right : Option (Grid 12) := box12266_14_gram70_rightRows.map Grid.ofRows
private theorem box12266_14_gram70_right_eq : splitChild? row12266Orientation.signs box12266_14_gram70_run0 0 0 4 6 (-141622774436083) true = box12266_14_gram70_right := by decide +kernel

private def box12266_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram70_left.bind (run row12266Orientation.signs 12 0x7062603232707240324074204296704374a692a6a796a964))).map Grid.toRows)
private def box12266_14_gram71_run0 : Option (Grid 12) := box12266_14_gram71_run0Rows.map Grid.ofRows
private theorem box12266_14_gram71_run0_eq : (box12266_14_gram70_left.bind (run row12266Orientation.signs 12 0x7062603232707240324074204296704374a692a6a796a964)) = box12266_14_gram71_run0 := by decide +kernel

private theorem box12266_14_gram71_run : box12266_14_gram70_left.bind (run row12266Orientation.signs 12 0x7062603232707240324074204296704374a692a6a796a964) = box12266_14_gram71_run0 :=
  box12266_14_gram71_run0_eq

def box12266_14_gram71 : Tree 12 := .close 12 0x7062603232707240324074204296704374a692a6a796a964
private theorem box12266_14_gram71_checked : box12266_14_gram71.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram71_run (by decide +kernel)

private def box12266_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram70_right.bind (run row12266Orientation.signs 11 0x327672a332404296a39492a3324093a64296a394a964))).map Grid.toRows)
private def box12266_14_gram72_run0 : Option (Grid 12) := box12266_14_gram72_run0Rows.map Grid.ofRows
private theorem box12266_14_gram72_run0_eq : (box12266_14_gram70_right.bind (run row12266Orientation.signs 11 0x327672a332404296a39492a3324093a64296a394a964)) = box12266_14_gram72_run0 := by decide +kernel

private theorem box12266_14_gram72_run : box12266_14_gram70_right.bind (run row12266Orientation.signs 11 0x327672a332404296a39492a3324093a64296a394a964) = box12266_14_gram72_run0 :=
  box12266_14_gram72_run0_eq

def box12266_14_gram72 : Tree 12 := .close 11 0x327672a332404296a39492a3324093a64296a394a964
private theorem box12266_14_gram72_checked : box12266_14_gram72.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram72_run (by decide +kernel)

def box12266_14_gram70 : Tree 12 := .split 2 0x42104031 4 6 (-141622774436083) box12266_14_gram71 box12266_14_gram72
private theorem box12266_14_gram70_checked : box12266_14_gram70.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram70_run box12266_14_gram70_left_eq box12266_14_gram70_right_eq box12266_14_gram71_checked box12266_14_gram72_checked

private def box12266_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram69_right.bind (run row12266Orientation.signs 32 0x74324271724032402130742074a6429672639243a7324231324021304310429692767263403132404296927191434310421093a6a3944031431093a6a394403143104031))).map Grid.toRows)
private def box12266_14_gram73_run0 : Option (Grid 12) := box12266_14_gram73_run0Rows.map Grid.ofRows
private theorem box12266_14_gram73_run0_eq : (box12266_14_gram69_right.bind (run row12266Orientation.signs 32 0x74324271724032402130742074a6429672639243a7324231324021304310429692767263403132404296927191434310421093a6a3944031431093a6a394403143104031)) = box12266_14_gram73_run0 := by decide +kernel

private def box12266_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram73_run0.bind (run row12266Orientation.signs 2 0x74324271))).map Grid.toRows)
private def box12266_14_gram73_run32 : Option (Grid 12) := box12266_14_gram73_run32Rows.map Grid.ofRows
private theorem box12266_14_gram73_run32_eq : (box12266_14_gram73_run0.bind (run row12266Orientation.signs 2 0x74324271)) = box12266_14_gram73_run32 := by decide +kernel

private theorem box12266_14_gram73_run : box12266_14_gram69_right.bind (run row12266Orientation.signs 34 0x74324271724032402130742074a6429672639243a7324231324021304310429692767263403132404296927191434310421093a6a3944031431093a6a394403143104031) = box12266_14_gram73_run32 :=
  run_from_eq row12266Orientation.signs 32 2 0x74324271724032402130742074a6429672639243a7324231324021304310429692767263403132404296927191434310421093a6a3944031431093a6a394403143104031 box12266_14_gram73_run0_eq (box12266_14_gram73_run32_eq)

def box12266_14_gram73 : Tree 12 := .close 34 0x74324271724032402130742074a6429672639243a7324231324021304310429692767263403132404296927191434310421093a6a3944031431093a6a394403143104031
private theorem box12266_14_gram73_checked : box12266_14_gram73.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram73_run (by decide +kernel)

def box12266_14_gram69 : Tree 12 := .split 3 0xa37672637063 3 4 (96485009565133) box12266_14_gram70 box12266_14_gram73
private theorem box12266_14_gram69_checked : box12266_14_gram69.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram69_run box12266_14_gram69_left_eq box12266_14_gram69_right_eq box12266_14_gram70_checked box12266_14_gram73_checked

private def box12266_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram68_right.bind (run row12266Orientation.signs 12 0x432042969276726172606130213032767083608387637063))).map Grid.toRows)
private def box12266_14_gram74_run0 : Option (Grid 12) := box12266_14_gram74_run0Rows.map Grid.ofRows
private theorem box12266_14_gram74_run0_eq : (box12266_14_gram68_right.bind (run row12266Orientation.signs 12 0x432042969276726172606130213032767083608387637063)) = box12266_14_gram74_run0 := by decide +kernel

private theorem box12266_14_gram74_run : box12266_14_gram68_right.bind (run row12266Orientation.signs 12 0x432042969276726172606130213032767083608387637063) = box12266_14_gram74_run0 :=
  box12266_14_gram74_run0_eq

def box12266_14_gram74 : Tree 12 := .close 12 0x432042969276726172606130213032767083608387637063
private theorem box12266_14_gram74_checked : box12266_14_gram74.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram74_run (by decide +kernel)

def box12266_14_gram68 : Tree 12 := .split 1 0xa964 3 6 (158531125408841) box12266_14_gram69 box12266_14_gram74
private theorem box12266_14_gram68_checked : box12266_14_gram68.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram68_run box12266_14_gram68_left_eq box12266_14_gram68_right_eq box12266_14_gram69_checked box12266_14_gram74_checked

def box12266_14_gram62 : Tree 12 := .split 1 0x4031 4 6 (-164191656871557) box12266_14_gram63 box12266_14_gram68
private theorem box12266_14_gram62_checked : box12266_14_gram62.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram62_run box12266_14_gram62_left_eq box12266_14_gram62_right_eq box12266_14_gram63_checked box12266_14_gram68_checked

def box12266_14_gram50 : Tree 12 := .split 1 0x9376 3 4 (73916127129659) box12266_14_gram51 box12266_14_gram62
private theorem box12266_14_gram50_checked : box12266_14_gram50.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram50_run box12266_14_gram50_left_eq box12266_14_gram50_right_eq box12266_14_gram51_checked box12266_14_gram62_checked

def box12266_14_gram2 : Tree 12 := .split 0 0x0 3 6 (115280204358797) box12266_14_gram3 box12266_14_gram50
theorem box12266_14_gram2_checked : box12266_14_gram2.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram2_run box12266_14_gram2_left_eq box12266_14_gram2_right_eq box12266_14_gram3_checked box12266_14_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
