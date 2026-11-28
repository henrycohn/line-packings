module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box01.Bounds

/-! # Gram checks for row 12134 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram88_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_1_gram89_run0 : Option (Grid 12) := box12134_1_gram89_run0Rows.map Grid.ofRows
private theorem box12134_1_gram89_run0_eq : (box12134_1_gram88_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_1_gram89_run0 := by decide +kernel

private theorem box12134_1_gram89_run : box12134_1_gram88_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_1_gram89_run0 :=
  box12134_1_gram89_run0_eq

private def box12134_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram89_run0 0 0 9 10 (109603744591009) false).map Grid.toRows)
private def box12134_1_gram89_left : Option (Grid 12) := box12134_1_gram89_leftRows.map Grid.ofRows
private theorem box12134_1_gram89_left_eq : splitChild? row12134Orientation.signs box12134_1_gram89_run0 0 0 9 10 (109603744591009) false = box12134_1_gram89_left := by decide +kernel

private def box12134_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram89_run0 0 0 9 10 (109603744591009) true).map Grid.toRows)
private def box12134_1_gram89_right : Option (Grid 12) := box12134_1_gram89_rightRows.map Grid.ofRows
private theorem box12134_1_gram89_right_eq : splitChild? row12134Orientation.signs box12134_1_gram89_run0 0 0 9 10 (109603744591009) true = box12134_1_gram89_right := by decide +kernel

private def box12134_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram89_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_1_gram90_run0 : Option (Grid 12) := box12134_1_gram90_run0Rows.map Grid.ofRows
private theorem box12134_1_gram90_run0_eq : (box12134_1_gram89_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_1_gram90_run0 := by decide +kernel

private theorem box12134_1_gram90_run : box12134_1_gram89_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_1_gram90_run0 :=
  box12134_1_gram90_run0_eq

private def box12134_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram90_run0 0 0 3 9 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram90_left : Option (Grid 12) := box12134_1_gram90_leftRows.map Grid.ofRows
private theorem box12134_1_gram90_left_eq : splitChild? row12134Orientation.signs box12134_1_gram90_run0 0 0 3 9 (157065249771694) false = box12134_1_gram90_left := by decide +kernel

private def box12134_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram90_run0 0 0 3 9 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram90_right : Option (Grid 12) := box12134_1_gram90_rightRows.map Grid.ofRows
private theorem box12134_1_gram90_right_eq : splitChild? row12134Orientation.signs box12134_1_gram90_run0 0 0 3 9 (157065249771694) true = box12134_1_gram90_right := by decide +kernel

private def box12134_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram90_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_1_gram91_run0 : Option (Grid 12) := box12134_1_gram91_run0Rows.map Grid.ofRows
private theorem box12134_1_gram91_run0_eq : (box12134_1_gram90_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_1_gram91_run0 := by decide +kernel

private theorem box12134_1_gram91_run : box12134_1_gram90_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_1_gram91_run0 :=
  box12134_1_gram91_run0_eq

private def box12134_1_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram91_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box12134_1_gram91_left : Option (Grid 12) := box12134_1_gram91_leftRows.map Grid.ofRows
private theorem box12134_1_gram91_left_eq : splitChild? row12134Orientation.signs box12134_1_gram91_run0 0 0 3 10 (-157065249771695) false = box12134_1_gram91_left := by decide +kernel

private def box12134_1_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram91_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box12134_1_gram91_right : Option (Grid 12) := box12134_1_gram91_rightRows.map Grid.ofRows
private theorem box12134_1_gram91_right_eq : splitChild? row12134Orientation.signs box12134_1_gram91_run0 0 0 3 10 (-157065249771695) true = box12134_1_gram91_right := by decide +kernel

private def box12134_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram91_left.bind (run row12134Orientation.signs 10 0x917497839183817387438741849343a787a3a873))).map Grid.toRows)
private def box12134_1_gram92_run0 : Option (Grid 12) := box12134_1_gram92_run0Rows.map Grid.ofRows
private theorem box12134_1_gram92_run0_eq : (box12134_1_gram91_left.bind (run row12134Orientation.signs 10 0x917497839183817387438741849343a787a3a873)) = box12134_1_gram92_run0 := by decide +kernel

private theorem box12134_1_gram92_run : box12134_1_gram91_left.bind (run row12134Orientation.signs 10 0x917497839183817387438741849343a787a3a873) = box12134_1_gram92_run0 :=
  box12134_1_gram92_run0_eq

def box12134_1_gram92 : Tree 12 := .close 10 0x917497839183817387438741849343a787a3a873
private theorem box12134_1_gram92_checked : box12134_1_gram92.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram91_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram92_run (by decide +kernel)

private def box12134_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram91_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_1_gram93_run0 : Option (Grid 12) := box12134_1_gram93_run0Rows.map Grid.ofRows
private theorem box12134_1_gram93_run0_eq : (box12134_1_gram91_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_1_gram93_run0 := by decide +kernel

private theorem box12134_1_gram93_run : box12134_1_gram91_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_1_gram93_run0 :=
  box12134_1_gram93_run0_eq

private def box12134_1_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram93_run0 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram93_left : Option (Grid 12) := box12134_1_gram93_leftRows.map Grid.ofRows
private theorem box12134_1_gram93_left_eq : splitChild? row12134Orientation.signs box12134_1_gram93_run0 0 0 9 10 (62142239410324) false = box12134_1_gram93_left := by decide +kernel

private def box12134_1_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram93_run0 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram93_right : Option (Grid 12) := box12134_1_gram93_rightRows.map Grid.ofRows
private theorem box12134_1_gram93_right_eq : splitChild? row12134Orientation.signs box12134_1_gram93_run0 0 0 9 10 (62142239410324) true = box12134_1_gram93_right := by decide +kernel

private def box12134_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram93_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a943a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_1_gram94_run0 : Option (Grid 12) := box12134_1_gram94_run0Rows.map Grid.ofRows
private theorem box12134_1_gram94_run0_eq : (box12134_1_gram93_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a943a9a9b4b4a9a9b4b4a997a4)) = box12134_1_gram94_run0 := by decide +kernel

private theorem box12134_1_gram94_run : box12134_1_gram93_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a943a9a9b4b4a9a9b4b4a997a4) = box12134_1_gram94_run0 :=
  box12134_1_gram94_run0_eq

private def box12134_1_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram94_run0 0 0 3 9 (133334497181351) false).map Grid.toRows)
private def box12134_1_gram94_left : Option (Grid 12) := box12134_1_gram94_leftRows.map Grid.ofRows
private theorem box12134_1_gram94_left_eq : splitChild? row12134Orientation.signs box12134_1_gram94_run0 0 0 3 9 (133334497181351) false = box12134_1_gram94_left := by decide +kernel

private def box12134_1_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram94_run0 0 0 3 9 (133334497181351) true).map Grid.toRows)
private def box12134_1_gram94_right : Option (Grid 12) := box12134_1_gram94_rightRows.map Grid.ofRows
private theorem box12134_1_gram94_right_eq : splitChild? row12134Orientation.signs box12134_1_gram94_run0 0 0 3 9 (133334497181351) true = box12134_1_gram94_right := by decide +kernel

private def box12134_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram94_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7a397b794b3949783))).map Grid.toRows)
private def box12134_1_gram95_run0 : Option (Grid 12) := box12134_1_gram95_run0Rows.map Grid.ofRows
private theorem box12134_1_gram95_run0_eq : (box12134_1_gram94_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7a397b794b3949783)) = box12134_1_gram95_run0 := by decide +kernel

private theorem box12134_1_gram95_run : box12134_1_gram94_left.bind (run row12134Orientation.signs 7 0xa3b9b3a9b3a7a397b794b3949783) = box12134_1_gram95_run0 :=
  box12134_1_gram95_run0_eq

def box12134_1_gram95 : Tree 12 := .close 7 0xa3b9b3a9b3a7a397b794b3949783
private theorem box12134_1_gram95_checked : box12134_1_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram94_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram95_run (by decide +kernel)

private def box12134_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram94_right.bind (run row12134Orientation.signs 8 0x3194917497a39783874143a984938193))).map Grid.toRows)
private def box12134_1_gram96_run0 : Option (Grid 12) := box12134_1_gram96_run0Rows.map Grid.ofRows
private theorem box12134_1_gram96_run0_eq : (box12134_1_gram94_right.bind (run row12134Orientation.signs 8 0x3194917497a39783874143a984938193)) = box12134_1_gram96_run0 := by decide +kernel

private theorem box12134_1_gram96_run : box12134_1_gram94_right.bind (run row12134Orientation.signs 8 0x3194917497a39783874143a984938193) = box12134_1_gram96_run0 :=
  box12134_1_gram96_run0_eq

def box12134_1_gram96 : Tree 12 := .close 8 0x3194917497a39783874143a984938193
private theorem box12134_1_gram96_checked : box12134_1_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram94_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram96_run (by decide +kernel)

def box12134_1_gram94 : Tree 12 := .split 9 0xb4a9a9b4b4a943a9a9b4b4a9a9b4b4a997a4 3 9 (133334497181351) box12134_1_gram95 box12134_1_gram96
private theorem box12134_1_gram94_checked : box12134_1_gram94.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram93_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram94_run box12134_1_gram94_left_eq box12134_1_gram94_right_eq box12134_1_gram95_checked box12134_1_gram96_checked

private def box12134_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_1_gram97_run0 : Option (Grid 12) := box12134_1_gram97_run0Rows.map Grid.ofRows
private theorem box12134_1_gram97_run0_eq : (box12134_1_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_1_gram97_run0 := by decide +kernel

private theorem box12134_1_gram97_run : box12134_1_gram93_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_1_gram97_run0 :=
  box12134_1_gram97_run0_eq

private def box12134_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram97_run0 0 0 3 9 (133334497181351) false).map Grid.toRows)
private def box12134_1_gram97_left : Option (Grid 12) := box12134_1_gram97_leftRows.map Grid.ofRows
private theorem box12134_1_gram97_left_eq : splitChild? row12134Orientation.signs box12134_1_gram97_run0 0 0 3 9 (133334497181351) false = box12134_1_gram97_left := by decide +kernel

private def box12134_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram97_run0 0 0 3 9 (133334497181351) true).map Grid.toRows)
private def box12134_1_gram97_right : Option (Grid 12) := box12134_1_gram97_rightRows.map Grid.ofRows
private theorem box12134_1_gram97_right_eq : splitChild? row12134Orientation.signs box12134_1_gram97_run0 0 0 3 9 (133334497181351) true = box12134_1_gram97_right := by decide +kernel

private def box12134_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram97_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_1_gram98_run0 : Option (Grid 12) := box12134_1_gram98_run0Rows.map Grid.ofRows
private theorem box12134_1_gram98_run0_eq : (box12134_1_gram97_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_1_gram98_run0 := by decide +kernel

private theorem box12134_1_gram98_run : box12134_1_gram97_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_1_gram98_run0 :=
  box12134_1_gram98_run0_eq

private def box12134_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram98_run0 0 0 3 10 (-133334497181353) false).map Grid.toRows)
private def box12134_1_gram98_left : Option (Grid 12) := box12134_1_gram98_leftRows.map Grid.ofRows
private theorem box12134_1_gram98_left_eq : splitChild? row12134Orientation.signs box12134_1_gram98_run0 0 0 3 10 (-133334497181353) false = box12134_1_gram98_left := by decide +kernel

private def box12134_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram98_run0 0 0 3 10 (-133334497181353) true).map Grid.toRows)
private def box12134_1_gram98_right : Option (Grid 12) := box12134_1_gram98_rightRows.map Grid.ofRows
private theorem box12134_1_gram98_right_eq : splitChild? row12134Orientation.signs box12134_1_gram98_run0 0 0 3 10 (-133334497181353) true = box12134_1_gram98_right := by decide +kernel

private def box12134_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram98_left.bind (run row12134Orientation.signs 7 0x917497839183817387a3a893a873))).map Grid.toRows)
private def box12134_1_gram99_run0 : Option (Grid 12) := box12134_1_gram99_run0Rows.map Grid.ofRows
private theorem box12134_1_gram99_run0_eq : (box12134_1_gram98_left.bind (run row12134Orientation.signs 7 0x917497839183817387a3a893a873)) = box12134_1_gram99_run0 := by decide +kernel

private theorem box12134_1_gram99_run : box12134_1_gram98_left.bind (run row12134Orientation.signs 7 0x917497839183817387a3a893a873) = box12134_1_gram99_run0 :=
  box12134_1_gram99_run0_eq

def box12134_1_gram99 : Tree 12 := .close 7 0x917497839183817387a3a893a873
private theorem box12134_1_gram99_checked : box12134_1_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram98_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram99_run (by decide +kernel)

private def box12134_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram98_right.bind (run row12134Orientation.signs 11 0x97839741874197bab794849397839183817387a3a893))).map Grid.toRows)
private def box12134_1_gram100_run0 : Option (Grid 12) := box12134_1_gram100_run0Rows.map Grid.ofRows
private theorem box12134_1_gram100_run0_eq : (box12134_1_gram98_right.bind (run row12134Orientation.signs 11 0x97839741874197bab794849397839183817387a3a893)) = box12134_1_gram100_run0 := by decide +kernel

private theorem box12134_1_gram100_run : box12134_1_gram98_right.bind (run row12134Orientation.signs 11 0x97839741874197bab794849397839183817387a3a893) = box12134_1_gram100_run0 :=
  box12134_1_gram100_run0_eq

def box12134_1_gram100 : Tree 12 := .close 11 0x97839741874197bab794849397839183817387a3a893
private theorem box12134_1_gram100_checked : box12134_1_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram98_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram100_run (by decide +kernel)

def box12134_1_gram98 : Tree 12 := .split 1 0x8193 3 10 (-133334497181353) box12134_1_gram99 box12134_1_gram100
private theorem box12134_1_gram98_checked : box12134_1_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram97_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram98_run box12134_1_gram98_left_eq box12134_1_gram98_right_eq box12134_1_gram99_checked box12134_1_gram100_checked

private def box12134_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram97_right.bind (run row12134Orientation.signs 14 0x87438471874043107084849381939143403143988471874184938193))).map Grid.toRows)
private def box12134_1_gram101_run0 : Option (Grid 12) := box12134_1_gram101_run0Rows.map Grid.ofRows
private theorem box12134_1_gram101_run0_eq : (box12134_1_gram97_right.bind (run row12134Orientation.signs 14 0x87438471874043107084849381939143403143988471874184938193)) = box12134_1_gram101_run0 := by decide +kernel

private theorem box12134_1_gram101_run : box12134_1_gram97_right.bind (run row12134Orientation.signs 14 0x87438471874043107084849381939143403143988471874184938193) = box12134_1_gram101_run0 :=
  box12134_1_gram101_run0_eq

def box12134_1_gram101 : Tree 12 := .close 14 0x87438471874043107084849381939143403143988471874184938193
private theorem box12134_1_gram101_checked : box12134_1_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram97_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram101_run (by decide +kernel)

def box12134_1_gram97 : Tree 12 := .split 1 0xb4a9 3 9 (133334497181351) box12134_1_gram98 box12134_1_gram101
private theorem box12134_1_gram97_checked : box12134_1_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram93_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram97_run box12134_1_gram97_left_eq box12134_1_gram97_right_eq box12134_1_gram98_checked box12134_1_gram101_checked

def box12134_1_gram93 : Tree 12 := .split 1 0x87a3 9 10 (62142239410324) box12134_1_gram94 box12134_1_gram97
private theorem box12134_1_gram93_checked : box12134_1_gram93.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram91_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram93_run box12134_1_gram93_left_eq box12134_1_gram93_right_eq box12134_1_gram94_checked box12134_1_gram97_checked

def box12134_1_gram91 : Tree 12 := .split 1 0x8193 3 10 (-157065249771695) box12134_1_gram92 box12134_1_gram93
private theorem box12134_1_gram91_checked : box12134_1_gram91.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram90_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram91_run box12134_1_gram91_left_eq box12134_1_gram91_right_eq box12134_1_gram92_checked box12134_1_gram93_checked

private def box12134_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram90_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_1_gram102_run0 : Option (Grid 12) := box12134_1_gram102_run0Rows.map Grid.ofRows
private theorem box12134_1_gram102_run0_eq : (box12134_1_gram90_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_1_gram102_run0 := by decide +kernel

private theorem box12134_1_gram102_run : box12134_1_gram90_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_1_gram102_run0 :=
  box12134_1_gram102_run0_eq

private def box12134_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram102_run0 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box12134_1_gram102_left : Option (Grid 12) := box12134_1_gram102_leftRows.map Grid.ofRows
private theorem box12134_1_gram102_left_eq : splitChild? row12134Orientation.signs box12134_1_gram102_run0 0 0 3 10 (-157065249771695) false = box12134_1_gram102_left := by decide +kernel

private def box12134_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram102_run0 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box12134_1_gram102_right : Option (Grid 12) := box12134_1_gram102_rightRows.map Grid.ofRows
private theorem box12134_1_gram102_right_eq : splitChild? row12134Orientation.signs box12134_1_gram102_run0 0 0 3 10 (-157065249771695) true = box12134_1_gram102_right := by decide +kernel

private def box12134_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram102_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873))).map Grid.toRows)
private def box12134_1_gram103_run0 : Option (Grid 12) := box12134_1_gram103_run0Rows.map Grid.ofRows
private theorem box12134_1_gram103_run0_eq : (box12134_1_gram102_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873)) = box12134_1_gram103_run0 := by decide +kernel

private theorem box12134_1_gram103_run : box12134_1_gram102_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873) = box12134_1_gram103_run0 :=
  box12134_1_gram103_run0_eq

def box12134_1_gram103 : Tree 12 := .close 5 0x4398847143a787a3a873
private theorem box12134_1_gram103_checked : box12134_1_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram102_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram103_run (by decide +kernel)

private def box12134_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram102_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_1_gram104_run0 : Option (Grid 12) := box12134_1_gram104_run0Rows.map Grid.ofRows
private theorem box12134_1_gram104_run0_eq : (box12134_1_gram102_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_1_gram104_run0 := by decide +kernel

private theorem box12134_1_gram104_run : box12134_1_gram102_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_1_gram104_run0 :=
  box12134_1_gram104_run0_eq

private def box12134_1_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram104_run0 0 0 9 10 (62142239410324) false).map Grid.toRows)
private def box12134_1_gram104_left : Option (Grid 12) := box12134_1_gram104_leftRows.map Grid.ofRows
private theorem box12134_1_gram104_left_eq : splitChild? row12134Orientation.signs box12134_1_gram104_run0 0 0 9 10 (62142239410324) false = box12134_1_gram104_left := by decide +kernel

private def box12134_1_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram104_run0 0 0 9 10 (62142239410324) true).map Grid.toRows)
private def box12134_1_gram104_right : Option (Grid 12) := box12134_1_gram104_rightRows.map Grid.ofRows
private theorem box12134_1_gram104_right_eq : splitChild? row12134Orientation.signs box12134_1_gram104_run0 0 0 9 10 (62142239410324) true = box12134_1_gram104_right := by decide +kernel

private def box12134_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram104_left.bind (run row12134Orientation.signs 6 0xb4a943a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_1_gram105_run0 : Option (Grid 12) := box12134_1_gram105_run0Rows.map Grid.ofRows
private theorem box12134_1_gram105_run0_eq : (box12134_1_gram104_left.bind (run row12134Orientation.signs 6 0xb4a943a9a9b4b4a9a9b4b4a9)) = box12134_1_gram105_run0 := by decide +kernel

private theorem box12134_1_gram105_run : box12134_1_gram104_left.bind (run row12134Orientation.signs 6 0xb4a943a9a9b4b4a9a9b4b4a9) = box12134_1_gram105_run0 :=
  box12134_1_gram105_run0_eq

private def box12134_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram105_run0 0 0 3 9 (180796002362036) false).map Grid.toRows)
private def box12134_1_gram105_left : Option (Grid 12) := box12134_1_gram105_leftRows.map Grid.ofRows
private theorem box12134_1_gram105_left_eq : splitChild? row12134Orientation.signs box12134_1_gram105_run0 0 0 3 9 (180796002362036) false = box12134_1_gram105_left := by decide +kernel

private def box12134_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram105_run0 0 0 3 9 (180796002362036) true).map Grid.toRows)
private def box12134_1_gram105_right : Option (Grid 12) := box12134_1_gram105_rightRows.map Grid.ofRows
private theorem box12134_1_gram105_right_eq : splitChild? row12134Orientation.signs box12134_1_gram105_run0 0 0 3 9 (180796002362036) true = box12134_1_gram105_right := by decide +kernel

private def box12134_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram105_left.bind (run row12134Orientation.signs 9 0x439884938471874143a94398a9b484938193))).map Grid.toRows)
private def box12134_1_gram106_run0 : Option (Grid 12) := box12134_1_gram106_run0Rows.map Grid.ofRows
private theorem box12134_1_gram106_run0_eq : (box12134_1_gram105_left.bind (run row12134Orientation.signs 9 0x439884938471874143a94398a9b484938193)) = box12134_1_gram106_run0 := by decide +kernel

private theorem box12134_1_gram106_run : box12134_1_gram105_left.bind (run row12134Orientation.signs 9 0x439884938471874143a94398a9b484938193) = box12134_1_gram106_run0 :=
  box12134_1_gram106_run0_eq

def box12134_1_gram106 : Tree 12 := .close 9 0x439884938471874143a94398a9b484938193
private theorem box12134_1_gram106_checked : box12134_1_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram105_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram106_run (by decide +kernel)

private def box12134_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram105_right.bind (run row12134Orientation.signs 8 0x91a79174978397418731a19481939183))).map Grid.toRows)
private def box12134_1_gram107_run0 : Option (Grid 12) := box12134_1_gram107_run0Rows.map Grid.ofRows
private theorem box12134_1_gram107_run0_eq : (box12134_1_gram105_right.bind (run row12134Orientation.signs 8 0x91a79174978397418731a19481939183)) = box12134_1_gram107_run0 := by decide +kernel

private theorem box12134_1_gram107_run : box12134_1_gram105_right.bind (run row12134Orientation.signs 8 0x91a79174978397418731a19481939183) = box12134_1_gram107_run0 :=
  box12134_1_gram107_run0_eq

def box12134_1_gram107 : Tree 12 := .close 8 0x91a79174978397418731a19481939183
private theorem box12134_1_gram107_checked : box12134_1_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram105_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram107_run (by decide +kernel)

def box12134_1_gram105 : Tree 12 := .split 6 0xb4a943a9a9b4b4a9a9b4b4a9 3 9 (180796002362036) box12134_1_gram106 box12134_1_gram107
private theorem box12134_1_gram105_checked : box12134_1_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram104_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram105_run box12134_1_gram105_left_eq box12134_1_gram105_right_eq box12134_1_gram106_checked box12134_1_gram107_checked

private def box12134_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram104_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_1_gram108_run0 : Option (Grid 12) := box12134_1_gram108_run0Rows.map Grid.ofRows
private theorem box12134_1_gram108_run0_eq : (box12134_1_gram104_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_1_gram108_run0 := by decide +kernel

private theorem box12134_1_gram108_run : box12134_1_gram104_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_1_gram108_run0 :=
  box12134_1_gram108_run0_eq

private def box12134_1_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram108_run0 0 0 3 9 (180796002362036) false).map Grid.toRows)
private def box12134_1_gram108_left : Option (Grid 12) := box12134_1_gram108_leftRows.map Grid.ofRows
private theorem box12134_1_gram108_left_eq : splitChild? row12134Orientation.signs box12134_1_gram108_run0 0 0 3 9 (180796002362036) false = box12134_1_gram108_left := by decide +kernel

private def box12134_1_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram108_run0 0 0 3 9 (180796002362036) true).map Grid.toRows)
private def box12134_1_gram108_right : Option (Grid 12) := box12134_1_gram108_rightRows.map Grid.ofRows
private theorem box12134_1_gram108_right_eq : splitChild? row12134Orientation.signs box12134_1_gram108_run0 0 0 3 9 (180796002362036) true = box12134_1_gram108_right := by decide +kernel

private def box12134_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram108_left.bind (run row12134Orientation.signs 4 0x3041439884718193))).map Grid.toRows)
private def box12134_1_gram109_run0 : Option (Grid 12) := box12134_1_gram109_run0Rows.map Grid.ofRows
private theorem box12134_1_gram109_run0_eq : (box12134_1_gram108_left.bind (run row12134Orientation.signs 4 0x3041439884718193)) = box12134_1_gram109_run0 := by decide +kernel

private theorem box12134_1_gram109_run : box12134_1_gram108_left.bind (run row12134Orientation.signs 4 0x3041439884718193) = box12134_1_gram109_run0 :=
  box12134_1_gram109_run0_eq

def box12134_1_gram109 : Tree 12 := .close 4 0x3041439884718193
private theorem box12134_1_gram109_checked : box12134_1_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram108_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram109_run (by decide +kernel)

private def box12134_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram108_right.bind (run row12134Orientation.signs 14 0x109890a48194917490a39783a0737081847187314031439881939183))).map Grid.toRows)
private def box12134_1_gram110_run0 : Option (Grid 12) := box12134_1_gram110_run0Rows.map Grid.ofRows
private theorem box12134_1_gram110_run0_eq : (box12134_1_gram108_right.bind (run row12134Orientation.signs 14 0x109890a48194917490a39783a0737081847187314031439881939183)) = box12134_1_gram110_run0 := by decide +kernel

private theorem box12134_1_gram110_run : box12134_1_gram108_right.bind (run row12134Orientation.signs 14 0x109890a48194917490a39783a0737081847187314031439881939183) = box12134_1_gram110_run0 :=
  box12134_1_gram110_run0_eq

def box12134_1_gram110 : Tree 12 := .close 14 0x109890a48194917490a39783a0737081847187314031439881939183
private theorem box12134_1_gram110_checked : box12134_1_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram108_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram110_run (by decide +kernel)

def box12134_1_gram108 : Tree 12 := .split 2 0x84b9b4a9 3 9 (180796002362036) box12134_1_gram109 box12134_1_gram110
private theorem box12134_1_gram108_checked : box12134_1_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram104_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram108_run box12134_1_gram108_left_eq box12134_1_gram108_right_eq box12134_1_gram109_checked box12134_1_gram110_checked

def box12134_1_gram104 : Tree 12 := .split 1 0x87a3 9 10 (62142239410324) box12134_1_gram105 box12134_1_gram108
private theorem box12134_1_gram104_checked : box12134_1_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram102_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram104_run box12134_1_gram104_left_eq box12134_1_gram104_right_eq box12134_1_gram105_checked box12134_1_gram108_checked

def box12134_1_gram102 : Tree 12 := .split 2 0x81939183 3 10 (-157065249771695) box12134_1_gram103 box12134_1_gram104
private theorem box12134_1_gram102_checked : box12134_1_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram90_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram102_run box12134_1_gram102_left_eq box12134_1_gram102_right_eq box12134_1_gram103_checked box12134_1_gram104_checked

def box12134_1_gram90 : Tree 12 := .split 1 0x97a4 3 9 (157065249771694) box12134_1_gram91 box12134_1_gram102
private theorem box12134_1_gram90_checked : box12134_1_gram90.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram89_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram90_run box12134_1_gram90_left_eq box12134_1_gram90_right_eq box12134_1_gram91_checked box12134_1_gram102_checked

private def box12134_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_1_gram111_run0 : Option (Grid 12) := box12134_1_gram111_run0Rows.map Grid.ofRows
private theorem box12134_1_gram111_run0_eq : (box12134_1_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_1_gram111_run0 := by decide +kernel

private theorem box12134_1_gram111_run : box12134_1_gram89_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_1_gram111_run0 :=
  box12134_1_gram111_run0_eq

private def box12134_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram111_run0 0 0 3 9 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram111_left : Option (Grid 12) := box12134_1_gram111_leftRows.map Grid.ofRows
private theorem box12134_1_gram111_left_eq : splitChild? row12134Orientation.signs box12134_1_gram111_run0 0 0 3 9 (157065249771694) false = box12134_1_gram111_left := by decide +kernel

private def box12134_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram111_run0 0 0 3 9 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram111_right : Option (Grid 12) := box12134_1_gram111_rightRows.map Grid.ofRows
private theorem box12134_1_gram111_right_eq : splitChild? row12134Orientation.signs box12134_1_gram111_run0 0 0 3 9 (157065249771694) true = box12134_1_gram111_right := by decide +kernel

private def box12134_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram111_left.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_1_gram112_run0 : Option (Grid 12) := box12134_1_gram112_run0Rows.map Grid.ofRows
private theorem box12134_1_gram112_run0_eq : (box12134_1_gram111_left.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_1_gram112_run0 := by decide +kernel

private theorem box12134_1_gram112_run : box12134_1_gram111_left.bind (run row12134Orientation.signs 2 0x81939031) = box12134_1_gram112_run0 :=
  box12134_1_gram112_run0_eq

private def box12134_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram112_run0 0 0 9 10 (157065249771694) false).map Grid.toRows)
private def box12134_1_gram112_left : Option (Grid 12) := box12134_1_gram112_leftRows.map Grid.ofRows
private theorem box12134_1_gram112_left_eq : splitChild? row12134Orientation.signs box12134_1_gram112_run0 0 0 9 10 (157065249771694) false = box12134_1_gram112_left := by decide +kernel

private def box12134_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram112_run0 0 0 9 10 (157065249771694) true).map Grid.toRows)
private def box12134_1_gram112_right : Option (Grid 12) := box12134_1_gram112_rightRows.map Grid.ofRows
private theorem box12134_1_gram112_right_eq : splitChild? row12134Orientation.signs box12134_1_gram112_run0 0 0 9 10 (157065249771694) true = box12134_1_gram112_right := by decide +kernel

private theorem box12134_1_gram113_run : box12134_1_gram112_left.bind (run row12134Orientation.signs 0 0x0) = box12134_1_gram112_left :=
  run_from_zero row12134Orientation.signs 0 box12134_1_gram112_left

private def box12134_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram112_left 0 0 3 10 (-157065249771695) false).map Grid.toRows)
private def box12134_1_gram113_left : Option (Grid 12) := box12134_1_gram113_leftRows.map Grid.ofRows
private theorem box12134_1_gram113_left_eq : splitChild? row12134Orientation.signs box12134_1_gram112_left 0 0 3 10 (-157065249771695) false = box12134_1_gram113_left := by decide +kernel

private def box12134_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_1_gram112_left 0 0 3 10 (-157065249771695) true).map Grid.toRows)
private def box12134_1_gram113_right : Option (Grid 12) := box12134_1_gram113_rightRows.map Grid.ofRows
private theorem box12134_1_gram113_right_eq : splitChild? row12134Orientation.signs box12134_1_gram112_left 0 0 3 10 (-157065249771695) true = box12134_1_gram113_right := by decide +kernel

private def box12134_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram113_left.bind (run row12134Orientation.signs 11 0x81748493847143a781a771a4a19487a391a3a893a873))).map Grid.toRows)
private def box12134_1_gram114_run0 : Option (Grid 12) := box12134_1_gram114_run0Rows.map Grid.ofRows
private theorem box12134_1_gram114_run0_eq : (box12134_1_gram113_left.bind (run row12134Orientation.signs 11 0x81748493847143a781a771a4a19487a391a3a893a873)) = box12134_1_gram114_run0 := by decide +kernel

private theorem box12134_1_gram114_run : box12134_1_gram113_left.bind (run row12134Orientation.signs 11 0x81748493847143a781a771a4a19487a391a3a893a873) = box12134_1_gram114_run0 :=
  box12134_1_gram114_run0_eq

def box12134_1_gram114 : Tree 12 := .close 11 0x81748493847143a781a771a4a19487a391a3a893a873
private theorem box12134_1_gram114_checked : box12134_1_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram113_left = true :=
  Tree.checkToFrom_close_eq box12134_1_gram114_run (by decide +kernel)

private def box12134_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram113_right.bind (run row12134Orientation.signs 32 0x81748493817387a143a1a87184718741a890a19487a3849391838173a07343a17081a890a19487a390a3a09391838173a0737081a89087a390a3a073a8719031a890a19487a390a3918370838173a0737081a89087a39031a89090a391838173a073708187a3a093))).map Grid.toRows)
private def box12134_1_gram115_run0 : Option (Grid 12) := box12134_1_gram115_run0Rows.map Grid.ofRows
private theorem box12134_1_gram115_run0_eq : (box12134_1_gram113_right.bind (run row12134Orientation.signs 32 0x81748493817387a143a1a87184718741a890a19487a3849391838173a07343a17081a890a19487a390a3a09391838173a0737081a89087a390a3a073a8719031a890a19487a390a3918370838173a0737081a89087a39031a89090a391838173a073708187a3a093)) = box12134_1_gram115_run0 := by decide +kernel

private def box12134_1_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram115_run0.bind (run row12134Orientation.signs 20 0x81748493817387a143a1a87184718741a890a19487a3849391838173a07343a17081a890a19487a3))).map Grid.toRows)
private def box12134_1_gram115_run32 : Option (Grid 12) := box12134_1_gram115_run32Rows.map Grid.ofRows
private theorem box12134_1_gram115_run32_eq : (box12134_1_gram115_run0.bind (run row12134Orientation.signs 20 0x81748493817387a143a1a87184718741a890a19487a3849391838173a07343a17081a890a19487a3)) = box12134_1_gram115_run32 := by decide +kernel

private theorem box12134_1_gram115_run : box12134_1_gram113_right.bind (run row12134Orientation.signs 52 0x81748493817387a143a1a87184718741a890a19487a3849391838173a07343a17081a890a19487a390a3a09391838173a0737081a89087a390a3a073a8719031a890a19487a390a3918370838173a0737081a89087a39031a89090a391838173a073708187a3a093) = box12134_1_gram115_run32 :=
  run_from_eq row12134Orientation.signs 32 20 0x81748493817387a143a1a87184718741a890a19487a3849391838173a07343a17081a890a19487a390a3a09391838173a0737081a89087a390a3a073a8719031a890a19487a390a3918370838173a0737081a89087a39031a89090a391838173a073708187a3a093 box12134_1_gram115_run0_eq (box12134_1_gram115_run32_eq)

def box12134_1_gram115 : Tree 12 := .close 52 0x81748493817387a143a1a87184718741a890a19487a3849391838173a07343a17081a890a19487a390a3a09391838173a0737081a89087a390a3a073a8719031a890a19487a390a3918370838173a0737081a89087a39031a89090a391838173a073708187a3a093
private theorem box12134_1_gram115_checked : box12134_1_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram113_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram115_run (by decide +kernel)

def box12134_1_gram113 : Tree 12 := .split 0 0x0 3 10 (-157065249771695) box12134_1_gram114 box12134_1_gram115
private theorem box12134_1_gram113_checked : box12134_1_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram112_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram113_run box12134_1_gram113_left_eq box12134_1_gram113_right_eq box12134_1_gram114_checked box12134_1_gram115_checked

private def box12134_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram112_right.bind (run row12134Orientation.signs 11 0x319881a7a895a19487a395ba91a4a894a394a19491a3))).map Grid.toRows)
private def box12134_1_gram116_run0 : Option (Grid 12) := box12134_1_gram116_run0Rows.map Grid.ofRows
private theorem box12134_1_gram116_run0_eq : (box12134_1_gram112_right.bind (run row12134Orientation.signs 11 0x319881a7a895a19487a395ba91a4a894a394a19491a3)) = box12134_1_gram116_run0 := by decide +kernel

private theorem box12134_1_gram116_run : box12134_1_gram112_right.bind (run row12134Orientation.signs 11 0x319881a7a895a19487a395ba91a4a894a394a19491a3) = box12134_1_gram116_run0 :=
  box12134_1_gram116_run0_eq

def box12134_1_gram116 : Tree 12 := .close 11 0x319881a7a895a19487a395ba91a4a894a394a19491a3
private theorem box12134_1_gram116_checked : box12134_1_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram112_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram116_run (by decide +kernel)

def box12134_1_gram112 : Tree 12 := .split 2 0x81939031 9 10 (157065249771694) box12134_1_gram113 box12134_1_gram116
private theorem box12134_1_gram112_checked : box12134_1_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram111_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram112_run box12134_1_gram112_left_eq box12134_1_gram112_right_eq box12134_1_gram113_checked box12134_1_gram116_checked

private def box12134_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_1_gram111_right.bind (run row12134Orientation.signs 14 0x91749183817397538753539853a79783873175a981939741973191a3))).map Grid.toRows)
private def box12134_1_gram117_run0 : Option (Grid 12) := box12134_1_gram117_run0Rows.map Grid.ofRows
private theorem box12134_1_gram117_run0_eq : (box12134_1_gram111_right.bind (run row12134Orientation.signs 14 0x91749183817397538753539853a79783873175a981939741973191a3)) = box12134_1_gram117_run0 := by decide +kernel

private theorem box12134_1_gram117_run : box12134_1_gram111_right.bind (run row12134Orientation.signs 14 0x91749183817397538753539853a79783873175a981939741973191a3) = box12134_1_gram117_run0 :=
  box12134_1_gram117_run0_eq

def box12134_1_gram117 : Tree 12 := .close 14 0x91749183817397538753539853a79783873175a981939741973191a3
private theorem box12134_1_gram117_checked : box12134_1_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram111_right = true :=
  Tree.checkToFrom_close_eq box12134_1_gram117_run (by decide +kernel)

def box12134_1_gram111 : Tree 12 := .split 2 0x91a4a894 3 9 (157065249771694) box12134_1_gram112 box12134_1_gram117
private theorem box12134_1_gram111_checked : box12134_1_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram89_right = true :=
  Tree.checkToFrom_split_eq box12134_1_gram111_run box12134_1_gram111_left_eq box12134_1_gram111_right_eq box12134_1_gram112_checked box12134_1_gram117_checked

def box12134_1_gram89 : Tree 12 := .split 1 0x43a7 9 10 (109603744591009) box12134_1_gram90 box12134_1_gram111
theorem box12134_1_gram89_checked : box12134_1_gram89.checkToFrom row12134Orientation.signs (fun _ => false) box12134_1_gram88_left = true :=
  Tree.checkToFrom_split_eq box12134_1_gram89_run box12134_1_gram89_left_eq box12134_1_gram89_right_eq box12134_1_gram90_checked box12134_1_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
