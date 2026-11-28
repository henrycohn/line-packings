module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box05.Bounds

/-! # Gram checks for row 12134 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram106_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_5_gram107_run0 : Option (Grid 12) := box12134_5_gram107_run0Rows.map Grid.ofRows
private theorem box12134_5_gram107_run0_eq : (box12134_5_gram106_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_5_gram107_run0 := by decide +kernel

private theorem box12134_5_gram107_run : box12134_5_gram106_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_5_gram107_run0 :=
  box12134_5_gram107_run0_eq

private def box12134_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram107_run0 0 0 9 10 (112494026408898) false).map Grid.toRows)
private def box12134_5_gram107_left : Option (Grid 12) := box12134_5_gram107_leftRows.map Grid.ofRows
private theorem box12134_5_gram107_left_eq : splitChild? row12134Orientation.signs box12134_5_gram107_run0 0 0 9 10 (112494026408898) false = box12134_5_gram107_left := by decide +kernel

private def box12134_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram107_run0 0 0 9 10 (112494026408898) true).map Grid.toRows)
private def box12134_5_gram107_right : Option (Grid 12) := box12134_5_gram107_rightRows.map Grid.ofRows
private theorem box12134_5_gram107_right_eq : splitChild? row12134Orientation.signs box12134_5_gram107_run0 0 0 9 10 (112494026408898) true = box12134_5_gram107_right := by decide +kernel

private def box12134_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram107_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_5_gram108_run0 : Option (Grid 12) := box12134_5_gram108_run0Rows.map Grid.ofRows
private theorem box12134_5_gram108_run0_eq : (box12134_5_gram107_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_5_gram108_run0 := by decide +kernel

private theorem box12134_5_gram108_run : box12134_5_gram107_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_5_gram108_run0 :=
  box12134_5_gram108_run0_eq

private def box12134_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram108_run0 0 0 3 9 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram108_left : Option (Grid 12) := box12134_5_gram108_leftRows.map Grid.ofRows
private theorem box12134_5_gram108_left_eq : splitChild? row12134Orientation.signs box12134_5_gram108_run0 0 0 3 9 (159249262494504) false = box12134_5_gram108_left := by decide +kernel

private def box12134_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram108_run0 0 0 3 9 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram108_right : Option (Grid 12) := box12134_5_gram108_rightRows.map Grid.ofRows
private theorem box12134_5_gram108_right_eq : splitChild? row12134Orientation.signs box12134_5_gram108_run0 0 0 3 9 (159249262494504) true = box12134_5_gram108_right := by decide +kernel

private theorem box12134_5_gram109_run : box12134_5_gram108_left.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram108_left :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram108_left

private def box12134_5_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram108_left 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box12134_5_gram109_left : Option (Grid 12) := box12134_5_gram109_leftRows.map Grid.ofRows
private theorem box12134_5_gram109_left_eq : splitChild? row12134Orientation.signs box12134_5_gram108_left 0 0 3 10 (-159249262494504) false = box12134_5_gram109_left := by decide +kernel

private def box12134_5_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram108_left 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box12134_5_gram109_right : Option (Grid 12) := box12134_5_gram109_rightRows.map Grid.ofRows
private theorem box12134_5_gram109_right_eq : splitChild? row12134Orientation.signs box12134_5_gram108_left 0 0 3 10 (-159249262494504) true = box12134_5_gram109_right := by decide +kernel

private def box12134_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram109_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873))).map Grid.toRows)
private def box12134_5_gram110_run0 : Option (Grid 12) := box12134_5_gram110_run0Rows.map Grid.ofRows
private theorem box12134_5_gram110_run0_eq : (box12134_5_gram109_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873)) = box12134_5_gram110_run0 := by decide +kernel

private theorem box12134_5_gram110_run : box12134_5_gram109_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873) = box12134_5_gram110_run0 :=
  box12134_5_gram110_run0_eq

def box12134_5_gram110 : Tree 12 := .close 10 0x974171949783918381738743849343a787a3a873
private theorem box12134_5_gram110_checked : box12134_5_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram109_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram110_run (by decide +kernel)

private theorem box12134_5_gram111_run : box12134_5_gram109_right.bind (run row12134Orientation.signs 0 0x0) = box12134_5_gram109_right :=
  run_from_zero row12134Orientation.signs 0 box12134_5_gram109_right

private def box12134_5_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram109_right 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram111_left : Option (Grid 12) := box12134_5_gram111_leftRows.map Grid.ofRows
private theorem box12134_5_gram111_left_eq : splitChild? row12134Orientation.signs box12134_5_gram109_right 0 0 9 10 (65738790323292) false = box12134_5_gram111_left := by decide +kernel

private def box12134_5_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram109_right 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram111_right : Option (Grid 12) := box12134_5_gram111_rightRows.map Grid.ofRows
private theorem box12134_5_gram111_right_eq : splitChild? row12134Orientation.signs box12134_5_gram109_right 0 0 9 10 (65738790323292) true = box12134_5_gram111_right := by decide +kernel

private def box12134_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram111_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a943a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_5_gram112_run0 : Option (Grid 12) := box12134_5_gram112_run0Rows.map Grid.ofRows
private theorem box12134_5_gram112_run0_eq : (box12134_5_gram111_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a943a9a9b4b4a9a9b4b4a997a4)) = box12134_5_gram112_run0 := by decide +kernel

private theorem box12134_5_gram112_run : box12134_5_gram111_left.bind (run row12134Orientation.signs 9 0xb4a9a9b4b4a943a9a9b4b4a9a9b4b4a997a4) = box12134_5_gram112_run0 :=
  box12134_5_gram112_run0_eq

private def box12134_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram112_run0 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram112_left : Option (Grid 12) := box12134_5_gram112_leftRows.map Grid.ofRows
private theorem box12134_5_gram112_left_eq : splitChild? row12134Orientation.signs box12134_5_gram112_run0 0 0 3 9 (135871644451701) false = box12134_5_gram112_left := by decide +kernel

private def box12134_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram112_run0 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram112_right : Option (Grid 12) := box12134_5_gram112_rightRows.map Grid.ofRows
private theorem box12134_5_gram112_right_eq : splitChild? row12134Orientation.signs box12134_5_gram112_run0 0 0 3 9 (135871644451701) true = box12134_5_gram112_right := by decide +kernel

private def box12134_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram112_left.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a987a3a89384938193))).map Grid.toRows)
private def box12134_5_gram113_run0 : Option (Grid 12) := box12134_5_gram113_run0Rows.map Grid.ofRows
private theorem box12134_5_gram113_run0_eq : (box12134_5_gram112_left.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a987a3a89384938193)) = box12134_5_gram113_run0 := by decide +kernel

private theorem box12134_5_gram113_run : box12134_5_gram112_left.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a987a3a89384938193) = box12134_5_gram113_run0 :=
  box12134_5_gram113_run0_eq

def box12134_5_gram113 : Tree 12 := .close 10 0x3194917497a39783874143a987a3a89384938193
private theorem box12134_5_gram113_checked : box12134_5_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram112_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram113_run (by decide +kernel)

private def box12134_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram112_right.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a9a9b487a384938193))).map Grid.toRows)
private def box12134_5_gram114_run0 : Option (Grid 12) := box12134_5_gram114_run0Rows.map Grid.ofRows
private theorem box12134_5_gram114_run0_eq : (box12134_5_gram112_right.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a9a9b487a384938193)) = box12134_5_gram114_run0 := by decide +kernel

private theorem box12134_5_gram114_run : box12134_5_gram112_right.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a9a9b487a384938193) = box12134_5_gram114_run0 :=
  box12134_5_gram114_run0_eq

def box12134_5_gram114 : Tree 12 := .close 10 0x3194917497a39783874143a9a9b487a384938193
private theorem box12134_5_gram114_checked : box12134_5_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram112_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram114_run (by decide +kernel)

def box12134_5_gram112 : Tree 12 := .split 9 0xb4a9a9b4b4a943a9a9b4b4a9a9b4b4a997a4 3 9 (135871644451701) box12134_5_gram113 box12134_5_gram114
private theorem box12134_5_gram112_checked : box12134_5_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram111_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram112_run box12134_5_gram112_left_eq box12134_5_gram112_right_eq box12134_5_gram113_checked box12134_5_gram114_checked

private def box12134_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_5_gram115_run0 : Option (Grid 12) := box12134_5_gram115_run0Rows.map Grid.ofRows
private theorem box12134_5_gram115_run0_eq : (box12134_5_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_5_gram115_run0 := by decide +kernel

private theorem box12134_5_gram115_run : box12134_5_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_5_gram115_run0 :=
  box12134_5_gram115_run0_eq

private def box12134_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram115_run0 0 0 3 9 (135871644451701) false).map Grid.toRows)
private def box12134_5_gram115_left : Option (Grid 12) := box12134_5_gram115_leftRows.map Grid.ofRows
private theorem box12134_5_gram115_left_eq : splitChild? row12134Orientation.signs box12134_5_gram115_run0 0 0 3 9 (135871644451701) false = box12134_5_gram115_left := by decide +kernel

private def box12134_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram115_run0 0 0 3 9 (135871644451701) true).map Grid.toRows)
private def box12134_5_gram115_right : Option (Grid 12) := box12134_5_gram115_rightRows.map Grid.ofRows
private theorem box12134_5_gram115_right_eq : splitChild? row12134Orientation.signs box12134_5_gram115_run0 0 0 3 9 (135871644451701) true = box12134_5_gram115_right := by decide +kernel

private def box12134_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram115_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_5_gram116_run0 : Option (Grid 12) := box12134_5_gram116_run0Rows.map Grid.ofRows
private theorem box12134_5_gram116_run0_eq : (box12134_5_gram115_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_5_gram116_run0 := by decide +kernel

private theorem box12134_5_gram116_run : box12134_5_gram115_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_5_gram116_run0 :=
  box12134_5_gram116_run0_eq

private def box12134_5_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram116_run0 0 0 3 10 (-135871644451701) false).map Grid.toRows)
private def box12134_5_gram116_left : Option (Grid 12) := box12134_5_gram116_leftRows.map Grid.ofRows
private theorem box12134_5_gram116_left_eq : splitChild? row12134Orientation.signs box12134_5_gram116_run0 0 0 3 10 (-135871644451701) false = box12134_5_gram116_left := by decide +kernel

private def box12134_5_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram116_run0 0 0 3 10 (-135871644451701) true).map Grid.toRows)
private def box12134_5_gram116_right : Option (Grid 12) := box12134_5_gram116_rightRows.map Grid.ofRows
private theorem box12134_5_gram116_right_eq : splitChild? row12134Orientation.signs box12134_5_gram116_run0 0 0 3 10 (-135871644451701) true = box12134_5_gram116_right := by decide +kernel

private def box12134_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram116_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893))).map Grid.toRows)
private def box12134_5_gram117_run0 : Option (Grid 12) := box12134_5_gram117_run0Rows.map Grid.ofRows
private theorem box12134_5_gram117_run0_eq : (box12134_5_gram116_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893)) = box12134_5_gram117_run0 := by decide +kernel

private theorem box12134_5_gram117_run : box12134_5_gram116_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893) = box12134_5_gram117_run0 :=
  box12134_5_gram117_run0_eq

def box12134_5_gram117 : Tree 12 := .close 10 0x874171948174849397839183817343a787a3a893
private theorem box12134_5_gram117_checked : box12134_5_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram116_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram117_run (by decide +kernel)

private def box12134_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram116_right.bind (run row12134Orientation.signs 12 0x97a397839741874197bab794849397839183817387a3a893))).map Grid.toRows)
private def box12134_5_gram118_run0 : Option (Grid 12) := box12134_5_gram118_run0Rows.map Grid.ofRows
private theorem box12134_5_gram118_run0_eq : (box12134_5_gram116_right.bind (run row12134Orientation.signs 12 0x97a397839741874197bab794849397839183817387a3a893)) = box12134_5_gram118_run0 := by decide +kernel

private theorem box12134_5_gram118_run : box12134_5_gram116_right.bind (run row12134Orientation.signs 12 0x97a397839741874197bab794849397839183817387a3a893) = box12134_5_gram118_run0 :=
  box12134_5_gram118_run0_eq

def box12134_5_gram118 : Tree 12 := .close 12 0x97a397839741874197bab794849397839183817387a3a893
private theorem box12134_5_gram118_checked : box12134_5_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram116_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram118_run (by decide +kernel)

def box12134_5_gram116 : Tree 12 := .split 1 0x8193 3 10 (-135871644451701) box12134_5_gram117 box12134_5_gram118
private theorem box12134_5_gram116_checked : box12134_5_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram115_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram116_run box12134_5_gram116_left_eq box12134_5_gram116_right_eq box12134_5_gram117_checked box12134_5_gram118_checked

private def box12134_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram115_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_5_gram119_run0 : Option (Grid 12) := box12134_5_gram119_run0Rows.map Grid.ofRows
private theorem box12134_5_gram119_run0_eq : (box12134_5_gram115_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_5_gram119_run0 := by decide +kernel

private theorem box12134_5_gram119_run : box12134_5_gram115_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_5_gram119_run0 :=
  box12134_5_gram119_run0_eq

private def box12134_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram119_run0 0 0 3 10 (-135871644451701) false).map Grid.toRows)
private def box12134_5_gram119_left : Option (Grid 12) := box12134_5_gram119_leftRows.map Grid.ofRows
private theorem box12134_5_gram119_left_eq : splitChild? row12134Orientation.signs box12134_5_gram119_run0 0 0 3 10 (-135871644451701) false = box12134_5_gram119_left := by decide +kernel

private def box12134_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram119_run0 0 0 3 10 (-135871644451701) true).map Grid.toRows)
private def box12134_5_gram119_right : Option (Grid 12) := box12134_5_gram119_rightRows.map Grid.ofRows
private theorem box12134_5_gram119_right_eq : splitChild? row12134Orientation.signs box12134_5_gram119_run0 0 0 3 10 (-135871644451701) true = box12134_5_gram119_right := by decide +kernel

private def box12134_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram119_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893))).map Grid.toRows)
private def box12134_5_gram120_run0 : Option (Grid 12) := box12134_5_gram120_run0Rows.map Grid.ofRows
private theorem box12134_5_gram120_run0_eq : (box12134_5_gram119_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893)) = box12134_5_gram120_run0 := by decide +kernel

private theorem box12134_5_gram120_run : box12134_5_gram119_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893) = box12134_5_gram120_run0 :=
  box12134_5_gram120_run0_eq

def box12134_5_gram120 : Tree 12 := .close 7 0x817484938173847143a787a3a893
private theorem box12134_5_gram120_checked : box12134_5_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram119_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram120_run (by decide +kernel)

private def box12134_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram119_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_5_gram121_run0 : Option (Grid 12) := box12134_5_gram121_run0Rows.map Grid.ofRows
private theorem box12134_5_gram121_run0_eq : (box12134_5_gram119_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_5_gram121_run0 := by decide +kernel

private theorem box12134_5_gram121_run : box12134_5_gram119_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_5_gram121_run0 :=
  box12134_5_gram121_run0_eq

def box12134_5_gram121 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_5_gram121_checked : box12134_5_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram119_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram121_run (by decide +kernel)

def box12134_5_gram119 : Tree 12 := .split 1 0x8193 3 10 (-135871644451701) box12134_5_gram120 box12134_5_gram121
private theorem box12134_5_gram119_checked : box12134_5_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram115_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram119_run box12134_5_gram119_left_eq box12134_5_gram119_right_eq box12134_5_gram120_checked box12134_5_gram121_checked

def box12134_5_gram115 : Tree 12 := .split 1 0xb4a9 3 9 (135871644451701) box12134_5_gram116 box12134_5_gram119
private theorem box12134_5_gram115_checked : box12134_5_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram111_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram115_run box12134_5_gram115_left_eq box12134_5_gram115_right_eq box12134_5_gram116_checked box12134_5_gram119_checked

def box12134_5_gram111 : Tree 12 := .split 0 0x0 9 10 (65738790323292) box12134_5_gram112 box12134_5_gram115
private theorem box12134_5_gram111_checked : box12134_5_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram109_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram111_run box12134_5_gram111_left_eq box12134_5_gram111_right_eq box12134_5_gram112_checked box12134_5_gram115_checked

def box12134_5_gram109 : Tree 12 := .split 0 0x0 3 10 (-159249262494504) box12134_5_gram110 box12134_5_gram111
private theorem box12134_5_gram109_checked : box12134_5_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram108_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram109_run box12134_5_gram109_left_eq box12134_5_gram109_right_eq box12134_5_gram110_checked box12134_5_gram111_checked

private def box12134_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram108_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_5_gram122_run0 : Option (Grid 12) := box12134_5_gram122_run0Rows.map Grid.ofRows
private theorem box12134_5_gram122_run0_eq : (box12134_5_gram108_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_5_gram122_run0 := by decide +kernel

private theorem box12134_5_gram122_run : box12134_5_gram108_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_5_gram122_run0 :=
  box12134_5_gram122_run0_eq

private def box12134_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram122_run0 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box12134_5_gram122_left : Option (Grid 12) := box12134_5_gram122_leftRows.map Grid.ofRows
private theorem box12134_5_gram122_left_eq : splitChild? row12134Orientation.signs box12134_5_gram122_run0 0 0 3 10 (-159249262494504) false = box12134_5_gram122_left := by decide +kernel

private def box12134_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram122_run0 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box12134_5_gram122_right : Option (Grid 12) := box12134_5_gram122_rightRows.map Grid.ofRows
private theorem box12134_5_gram122_right_eq : splitChild? row12134Orientation.signs box12134_5_gram122_run0 0 0 3 10 (-159249262494504) true = box12134_5_gram122_right := by decide +kernel

private def box12134_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram122_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873))).map Grid.toRows)
private def box12134_5_gram123_run0 : Option (Grid 12) := box12134_5_gram123_run0Rows.map Grid.ofRows
private theorem box12134_5_gram123_run0_eq : (box12134_5_gram122_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873)) = box12134_5_gram123_run0 := by decide +kernel

private theorem box12134_5_gram123_run : box12134_5_gram122_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873) = box12134_5_gram123_run0 :=
  box12134_5_gram123_run0_eq

def box12134_5_gram123 : Tree 12 := .close 5 0x4398847143a787a3a873
private theorem box12134_5_gram123_checked : box12134_5_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram122_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram123_run (by decide +kernel)

private def box12134_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram122_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_5_gram124_run0 : Option (Grid 12) := box12134_5_gram124_run0Rows.map Grid.ofRows
private theorem box12134_5_gram124_run0_eq : (box12134_5_gram122_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_5_gram124_run0 := by decide +kernel

private theorem box12134_5_gram124_run : box12134_5_gram122_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_5_gram124_run0 :=
  box12134_5_gram124_run0_eq

private def box12134_5_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram124_run0 0 0 9 10 (65738790323292) false).map Grid.toRows)
private def box12134_5_gram124_left : Option (Grid 12) := box12134_5_gram124_leftRows.map Grid.ofRows
private theorem box12134_5_gram124_left_eq : splitChild? row12134Orientation.signs box12134_5_gram124_run0 0 0 9 10 (65738790323292) false = box12134_5_gram124_left := by decide +kernel

private def box12134_5_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram124_run0 0 0 9 10 (65738790323292) true).map Grid.toRows)
private def box12134_5_gram124_right : Option (Grid 12) := box12134_5_gram124_rightRows.map Grid.ofRows
private theorem box12134_5_gram124_right_eq : splitChild? row12134Orientation.signs box12134_5_gram124_run0 0 0 9 10 (65738790323292) true = box12134_5_gram124_right := by decide +kernel

private def box12134_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram124_left.bind (run row12134Orientation.signs 4 0xa9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_5_gram125_run0 : Option (Grid 12) := box12134_5_gram125_run0Rows.map Grid.ofRows
private theorem box12134_5_gram125_run0_eq : (box12134_5_gram124_left.bind (run row12134Orientation.signs 4 0xa9b4b4a9a9b4b4a9)) = box12134_5_gram125_run0 := by decide +kernel

private theorem box12134_5_gram125_run : box12134_5_gram124_left.bind (run row12134Orientation.signs 4 0xa9b4b4a9a9b4b4a9) = box12134_5_gram125_run0 :=
  box12134_5_gram125_run0_eq

private def box12134_5_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram125_run0 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box12134_5_gram125_left : Option (Grid 12) := box12134_5_gram125_leftRows.map Grid.ofRows
private theorem box12134_5_gram125_left_eq : splitChild? row12134Orientation.signs box12134_5_gram125_run0 0 0 3 9 (182626880537307) false = box12134_5_gram125_left := by decide +kernel

private def box12134_5_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram125_run0 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box12134_5_gram125_right : Option (Grid 12) := box12134_5_gram125_rightRows.map Grid.ofRows
private theorem box12134_5_gram125_right_eq : splitChild? row12134Orientation.signs box12134_5_gram125_run0 0 0 3 9 (182626880537307) true = box12134_5_gram125_right := by decide +kernel

private def box12134_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram125_left.bind (run row12134Orientation.signs 10 0xa043403143988493a07370818471873143a98193))).map Grid.toRows)
private def box12134_5_gram126_run0 : Option (Grid 12) := box12134_5_gram126_run0Rows.map Grid.ofRows
private theorem box12134_5_gram126_run0_eq : (box12134_5_gram125_left.bind (run row12134Orientation.signs 10 0xa043403143988493a07370818471873143a98193)) = box12134_5_gram126_run0 := by decide +kernel

private theorem box12134_5_gram126_run : box12134_5_gram125_left.bind (run row12134Orientation.signs 10 0xa043403143988493a07370818471873143a98193) = box12134_5_gram126_run0 :=
  box12134_5_gram126_run0_eq

def box12134_5_gram126 : Tree 12 := .close 10 0xa043403143988493a07370818471873143a98193
private theorem box12134_5_gram126_checked : box12134_5_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram125_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram126_run (by decide +kernel)

private def box12134_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram125_right.bind (run row12134Orientation.signs 13 0x91a7a197a9b4a1949174978397418731b4a991a3819397839183))).map Grid.toRows)
private def box12134_5_gram127_run0 : Option (Grid 12) := box12134_5_gram127_run0Rows.map Grid.ofRows
private theorem box12134_5_gram127_run0_eq : (box12134_5_gram125_right.bind (run row12134Orientation.signs 13 0x91a7a197a9b4a1949174978397418731b4a991a3819397839183)) = box12134_5_gram127_run0 := by decide +kernel

private theorem box12134_5_gram127_run : box12134_5_gram125_right.bind (run row12134Orientation.signs 13 0x91a7a197a9b4a1949174978397418731b4a991a3819397839183) = box12134_5_gram127_run0 :=
  box12134_5_gram127_run0_eq

def box12134_5_gram127 : Tree 12 := .close 13 0x91a7a197a9b4a1949174978397418731b4a991a3819397839183
private theorem box12134_5_gram127_checked : box12134_5_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram125_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram127_run (by decide +kernel)

def box12134_5_gram125 : Tree 12 := .split 4 0xa9b4b4a9a9b4b4a9 3 9 (182626880537307) box12134_5_gram126 box12134_5_gram127
private theorem box12134_5_gram125_checked : box12134_5_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram124_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram125_run box12134_5_gram125_left_eq box12134_5_gram125_right_eq box12134_5_gram126_checked box12134_5_gram127_checked

private def box12134_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram124_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_5_gram128_run0 : Option (Grid 12) := box12134_5_gram128_run0Rows.map Grid.ofRows
private theorem box12134_5_gram128_run0_eq : (box12134_5_gram124_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_5_gram128_run0 := by decide +kernel

private theorem box12134_5_gram128_run : box12134_5_gram124_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_5_gram128_run0 :=
  box12134_5_gram128_run0_eq

private def box12134_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram128_run0 0 0 3 9 (182626880537307) false).map Grid.toRows)
private def box12134_5_gram128_left : Option (Grid 12) := box12134_5_gram128_leftRows.map Grid.ofRows
private theorem box12134_5_gram128_left_eq : splitChild? row12134Orientation.signs box12134_5_gram128_run0 0 0 3 9 (182626880537307) false = box12134_5_gram128_left := by decide +kernel

private def box12134_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram128_run0 0 0 3 9 (182626880537307) true).map Grid.toRows)
private def box12134_5_gram128_right : Option (Grid 12) := box12134_5_gram128_rightRows.map Grid.ofRows
private theorem box12134_5_gram128_right_eq : splitChild? row12134Orientation.signs box12134_5_gram128_run0 0 0 3 9 (182626880537307) true = box12134_5_gram128_right := by decide +kernel

private def box12134_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram128_left.bind (run row12134Orientation.signs 10 0x431040a3403143988493a0737081847187318193))).map Grid.toRows)
private def box12134_5_gram129_run0 : Option (Grid 12) := box12134_5_gram129_run0Rows.map Grid.ofRows
private theorem box12134_5_gram129_run0_eq : (box12134_5_gram128_left.bind (run row12134Orientation.signs 10 0x431040a3403143988493a0737081847187318193)) = box12134_5_gram129_run0 := by decide +kernel

private theorem box12134_5_gram129_run : box12134_5_gram128_left.bind (run row12134Orientation.signs 10 0x431040a3403143988493a0737081847187318193) = box12134_5_gram129_run0 :=
  box12134_5_gram129_run0_eq

def box12134_5_gram129 : Tree 12 := .close 10 0x431040a3403143988493a0737081847187318193
private theorem box12134_5_gram129_checked : box12134_5_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram128_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram129_run (by decide +kernel)

private def box12134_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram128_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a38493a0737081847187314031439881939183))).map Grid.toRows)
private def box12134_5_gram130_run0 : Option (Grid 12) := box12134_5_gram130_run0Rows.map Grid.ofRows
private theorem box12134_5_gram130_run0_eq : (box12134_5_gram128_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a38493a0737081847187314031439881939183)) = box12134_5_gram130_run0 := by decide +kernel

private theorem box12134_5_gram130_run : box12134_5_gram128_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a38493a0737081847187314031439881939183) = box12134_5_gram130_run0 :=
  box12134_5_gram130_run0_eq

def box12134_5_gram130 : Tree 12 := .close 14 0x43104398409890a490a38493a0737081847187314031439881939183
private theorem box12134_5_gram130_checked : box12134_5_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram128_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram130_run (by decide +kernel)

def box12134_5_gram128 : Tree 12 := .split 2 0x84b9b4a9 3 9 (182626880537307) box12134_5_gram129 box12134_5_gram130
private theorem box12134_5_gram128_checked : box12134_5_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram124_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram128_run box12134_5_gram128_left_eq box12134_5_gram128_right_eq box12134_5_gram129_checked box12134_5_gram130_checked

def box12134_5_gram124 : Tree 12 := .split 1 0x87a3 9 10 (65738790323292) box12134_5_gram125 box12134_5_gram128
private theorem box12134_5_gram124_checked : box12134_5_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram122_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram124_run box12134_5_gram124_left_eq box12134_5_gram124_right_eq box12134_5_gram125_checked box12134_5_gram128_checked

def box12134_5_gram122 : Tree 12 := .split 2 0x81939183 3 10 (-159249262494504) box12134_5_gram123 box12134_5_gram124
private theorem box12134_5_gram122_checked : box12134_5_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram108_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram122_run box12134_5_gram122_left_eq box12134_5_gram122_right_eq box12134_5_gram123_checked box12134_5_gram124_checked

def box12134_5_gram108 : Tree 12 := .split 1 0x97a4 3 9 (159249262494504) box12134_5_gram109 box12134_5_gram122
private theorem box12134_5_gram108_checked : box12134_5_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram107_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram108_run box12134_5_gram108_left_eq box12134_5_gram108_right_eq box12134_5_gram109_checked box12134_5_gram122_checked

private def box12134_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram107_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_5_gram131_run0 : Option (Grid 12) := box12134_5_gram131_run0Rows.map Grid.ofRows
private theorem box12134_5_gram131_run0_eq : (box12134_5_gram107_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_5_gram131_run0 := by decide +kernel

private theorem box12134_5_gram131_run : box12134_5_gram107_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_5_gram131_run0 :=
  box12134_5_gram131_run0_eq

private def box12134_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram131_run0 0 0 3 9 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram131_left : Option (Grid 12) := box12134_5_gram131_leftRows.map Grid.ofRows
private theorem box12134_5_gram131_left_eq : splitChild? row12134Orientation.signs box12134_5_gram131_run0 0 0 3 9 (159249262494504) false = box12134_5_gram131_left := by decide +kernel

private def box12134_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram131_run0 0 0 3 9 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram131_right : Option (Grid 12) := box12134_5_gram131_rightRows.map Grid.ofRows
private theorem box12134_5_gram131_right_eq : splitChild? row12134Orientation.signs box12134_5_gram131_run0 0 0 3 9 (159249262494504) true = box12134_5_gram131_right := by decide +kernel

private def box12134_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram131_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_5_gram132_run0 : Option (Grid 12) := box12134_5_gram132_run0Rows.map Grid.ofRows
private theorem box12134_5_gram132_run0_eq : (box12134_5_gram131_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_5_gram132_run0 := by decide +kernel

private theorem box12134_5_gram132_run : box12134_5_gram131_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_5_gram132_run0 :=
  box12134_5_gram132_run0_eq

private def box12134_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram132_run0 0 0 9 10 (159249262494504) false).map Grid.toRows)
private def box12134_5_gram132_left : Option (Grid 12) := box12134_5_gram132_leftRows.map Grid.ofRows
private theorem box12134_5_gram132_left_eq : splitChild? row12134Orientation.signs box12134_5_gram132_run0 0 0 9 10 (159249262494504) false = box12134_5_gram132_left := by decide +kernel

private def box12134_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram132_run0 0 0 9 10 (159249262494504) true).map Grid.toRows)
private def box12134_5_gram132_right : Option (Grid 12) := box12134_5_gram132_rightRows.map Grid.ofRows
private theorem box12134_5_gram132_right_eq : splitChild? row12134Orientation.signs box12134_5_gram132_run0 0 0 9 10 (159249262494504) true = box12134_5_gram132_right := by decide +kernel

private def box12134_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram132_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_5_gram133_run0 : Option (Grid 12) := box12134_5_gram133_run0Rows.map Grid.ofRows
private theorem box12134_5_gram133_run0_eq : (box12134_5_gram132_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_5_gram133_run0 := by decide +kernel

private theorem box12134_5_gram133_run : box12134_5_gram132_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_5_gram133_run0 :=
  box12134_5_gram133_run0_eq

private def box12134_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram133_run0 0 0 3 10 (-159056530905852) false).map Grid.toRows)
private def box12134_5_gram133_left : Option (Grid 12) := box12134_5_gram133_leftRows.map Grid.ofRows
private theorem box12134_5_gram133_left_eq : splitChild? row12134Orientation.signs box12134_5_gram133_run0 0 0 3 10 (-159056530905852) false = box12134_5_gram133_left := by decide +kernel

private def box12134_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_5_gram133_run0 0 0 3 10 (-159056530905852) true).map Grid.toRows)
private def box12134_5_gram133_right : Option (Grid 12) := box12134_5_gram133_rightRows.map Grid.ofRows
private theorem box12134_5_gram133_right_eq : splitChild? row12134Orientation.signs box12134_5_gram133_run0 0 0 3 10 (-159056530905852) true = box12134_5_gram133_right := by decide +kernel

private def box12134_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram133_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3))).map Grid.toRows)
private def box12134_5_gram134_run0 : Option (Grid 12) := box12134_5_gram134_run0Rows.map Grid.ofRows
private theorem box12134_5_gram134_run0_eq : (box12134_5_gram133_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3)) = box12134_5_gram134_run0 := by decide +kernel

private theorem box12134_5_gram134_run : box12134_5_gram133_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3) = box12134_5_gram134_run0 :=
  box12134_5_gram134_run0_eq

def box12134_5_gram134 : Tree 12 := .close 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3
private theorem box12134_5_gram134_checked : box12134_5_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram133_left = true :=
  Tree.checkToFrom_close_eq box12134_5_gram134_run (by decide +kernel)

private def box12134_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram133_right.bind (run row12134Orientation.signs 32 0x8174817387a18471874181a7a194719487a3849397839183817343a1a871a890a19487a390a391838173a073a8719031a890a19487a390a3918370838173a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3))).map Grid.toRows)
private def box12134_5_gram135_run0 : Option (Grid 12) := box12134_5_gram135_run0Rows.map Grid.ofRows
private theorem box12134_5_gram135_run0_eq : (box12134_5_gram133_right.bind (run row12134Orientation.signs 32 0x8174817387a18471874181a7a194719487a3849397839183817343a1a871a890a19487a390a391838173a073a8719031a890a19487a390a3918370838173a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3)) = box12134_5_gram135_run0 := by decide +kernel

private def box12134_5_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram135_run0.bind (run row12134Orientation.signs 22 0x8174817387a18471874181a7a194719487a3849397839183817343a1a871a890a19487a390a391838173a073))).map Grid.toRows)
private def box12134_5_gram135_run32 : Option (Grid 12) := box12134_5_gram135_run32Rows.map Grid.ofRows
private theorem box12134_5_gram135_run32_eq : (box12134_5_gram135_run0.bind (run row12134Orientation.signs 22 0x8174817387a18471874181a7a194719487a3849397839183817343a1a871a890a19487a390a391838173a073)) = box12134_5_gram135_run32 := by decide +kernel

private theorem box12134_5_gram135_run : box12134_5_gram133_right.bind (run row12134Orientation.signs 54 0x8174817387a18471874181a7a194719487a3849397839183817343a1a871a890a19487a390a391838173a073a8719031a890a19487a390a3918370838173a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3) = box12134_5_gram135_run32 :=
  run_from_eq row12134Orientation.signs 32 22 0x8174817387a18471874181a7a194719487a3849397839183817343a1a871a890a19487a390a391838173a073a8719031a890a19487a390a3918370838173a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3 box12134_5_gram135_run0_eq (box12134_5_gram135_run32_eq)

def box12134_5_gram135 : Tree 12 := .close 54 0x8174817387a18471874181a7a194719487a3849397839183817343a1a871a890a19487a390a391838173a073a8719031a890a19487a390a3918370838173a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3
private theorem box12134_5_gram135_checked : box12134_5_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram133_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram135_run (by decide +kernel)

def box12134_5_gram133 : Tree 12 := .split 2 0x97bab4a9 3 10 (-159056530905852) box12134_5_gram134 box12134_5_gram135
private theorem box12134_5_gram133_checked : box12134_5_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram132_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram133_run box12134_5_gram133_left_eq box12134_5_gram133_right_eq box12134_5_gram134_checked box12134_5_gram135_checked

private def box12134_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram132_right.bind (run row12134Orientation.signs 9 0xa87387919741973197a491a4a894a19491a3))).map Grid.toRows)
private def box12134_5_gram136_run0 : Option (Grid 12) := box12134_5_gram136_run0Rows.map Grid.ofRows
private theorem box12134_5_gram136_run0_eq : (box12134_5_gram132_right.bind (run row12134Orientation.signs 9 0xa87387919741973197a491a4a894a19491a3)) = box12134_5_gram136_run0 := by decide +kernel

private theorem box12134_5_gram136_run : box12134_5_gram132_right.bind (run row12134Orientation.signs 9 0xa87387919741973197a491a4a894a19491a3) = box12134_5_gram136_run0 :=
  box12134_5_gram136_run0_eq

def box12134_5_gram136 : Tree 12 := .close 9 0xa87387919741973197a491a4a894a19491a3
private theorem box12134_5_gram136_checked : box12134_5_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram132_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram136_run (by decide +kernel)

def box12134_5_gram132 : Tree 12 := .split 1 0x8193 9 10 (159249262494504) box12134_5_gram133 box12134_5_gram136
private theorem box12134_5_gram132_checked : box12134_5_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram132_run box12134_5_gram132_left_eq box12134_5_gram132_right_eq box12134_5_gram133_checked box12134_5_gram136_checked

private def box12134_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_5_gram131_right.bind (run row12134Orientation.signs 20 0xa18787a5a87587a375a3a87387a975a9a895a395a194819395839741a931973153a95398a19491a3))).map Grid.toRows)
private def box12134_5_gram137_run0 : Option (Grid 12) := box12134_5_gram137_run0Rows.map Grid.ofRows
private theorem box12134_5_gram137_run0_eq : (box12134_5_gram131_right.bind (run row12134Orientation.signs 20 0xa18787a5a87587a375a3a87387a975a9a895a395a194819395839741a931973153a95398a19491a3)) = box12134_5_gram137_run0 := by decide +kernel

private theorem box12134_5_gram137_run : box12134_5_gram131_right.bind (run row12134Orientation.signs 20 0xa18787a5a87587a375a3a87387a975a9a895a395a194819395839741a931973153a95398a19491a3) = box12134_5_gram137_run0 :=
  box12134_5_gram137_run0_eq

def box12134_5_gram137 : Tree 12 := .close 20 0xa18787a5a87587a375a3a87387a975a9a895a395a194819395839741a931973153a95398a19491a3
private theorem box12134_5_gram137_checked : box12134_5_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram131_right = true :=
  Tree.checkToFrom_close_eq box12134_5_gram137_run (by decide +kernel)

def box12134_5_gram131 : Tree 12 := .split 2 0x91a4a894 3 9 (159249262494504) box12134_5_gram132 box12134_5_gram137
private theorem box12134_5_gram131_checked : box12134_5_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram107_right = true :=
  Tree.checkToFrom_split_eq box12134_5_gram131_run box12134_5_gram131_left_eq box12134_5_gram131_right_eq box12134_5_gram132_checked box12134_5_gram137_checked

def box12134_5_gram107 : Tree 12 := .split 1 0x43a7 9 10 (112494026408898) box12134_5_gram108 box12134_5_gram131
theorem box12134_5_gram107_checked : box12134_5_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_5_gram106_left = true :=
  Tree.checkToFrom_split_eq box12134_5_gram107_run box12134_5_gram107_left_eq box12134_5_gram107_right_eq box12134_5_gram108_checked box12134_5_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
