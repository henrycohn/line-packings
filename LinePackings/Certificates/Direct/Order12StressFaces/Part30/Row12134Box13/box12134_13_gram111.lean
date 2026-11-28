module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box13.Bounds

/-! # Gram checks for row 12134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram110_left.bind (run row12134Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12134_13_gram111_run0 : Option (Grid 12) := box12134_13_gram111_run0Rows.map Grid.ofRows
private theorem box12134_13_gram111_run0_eq : (box12134_13_gram110_left.bind (run row12134Orientation.signs 1 0xa173)) = box12134_13_gram111_run0 := by decide +kernel

private theorem box12134_13_gram111_run : box12134_13_gram110_left.bind (run row12134Orientation.signs 1 0xa173) = box12134_13_gram111_run0 :=
  box12134_13_gram111_run0_eq

private def box12134_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram111_run0 0 0 9 10 (118321138968950) false).map Grid.toRows)
private def box12134_13_gram111_left : Option (Grid 12) := box12134_13_gram111_leftRows.map Grid.ofRows
private theorem box12134_13_gram111_left_eq : splitChild? row12134Orientation.signs box12134_13_gram111_run0 0 0 9 10 (118321138968950) false = box12134_13_gram111_left := by decide +kernel

private def box12134_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram111_run0 0 0 9 10 (118321138968950) true).map Grid.toRows)
private def box12134_13_gram111_right : Option (Grid 12) := box12134_13_gram111_rightRows.map Grid.ofRows
private theorem box12134_13_gram111_right_eq : splitChild? row12134Orientation.signs box12134_13_gram111_run0 0 0 9 10 (118321138968950) true = box12134_13_gram111_right := by decide +kernel

private def box12134_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram111_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_13_gram112_run0 : Option (Grid 12) := box12134_13_gram112_run0Rows.map Grid.ofRows
private theorem box12134_13_gram112_run0_eq : (box12134_13_gram111_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_13_gram112_run0 := by decide +kernel

private theorem box12134_13_gram112_run : box12134_13_gram111_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_13_gram112_run0 :=
  box12134_13_gram112_run0_eq

private def box12134_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram112_run0 0 0 3 9 (163640562402261) false).map Grid.toRows)
private def box12134_13_gram112_left : Option (Grid 12) := box12134_13_gram112_leftRows.map Grid.ofRows
private theorem box12134_13_gram112_left_eq : splitChild? row12134Orientation.signs box12134_13_gram112_run0 0 0 3 9 (163640562402261) false = box12134_13_gram112_left := by decide +kernel

private def box12134_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram112_run0 0 0 3 9 (163640562402261) true).map Grid.toRows)
private def box12134_13_gram112_right : Option (Grid 12) := box12134_13_gram112_rightRows.map Grid.ofRows
private theorem box12134_13_gram112_right_eq : splitChild? row12134Orientation.signs box12134_13_gram112_run0 0 0 3 9 (163640562402261) true = box12134_13_gram112_right := by decide +kernel

private theorem box12134_13_gram113_run : box12134_13_gram112_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram112_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram112_left

private def box12134_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram112_left 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12134_13_gram113_left : Option (Grid 12) := box12134_13_gram113_leftRows.map Grid.ofRows
private theorem box12134_13_gram113_left_eq : splitChild? row12134Orientation.signs box12134_13_gram112_left 0 0 3 10 (-163640562402262) false = box12134_13_gram113_left := by decide +kernel

private def box12134_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram112_left 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12134_13_gram113_right : Option (Grid 12) := box12134_13_gram113_rightRows.map Grid.ofRows
private theorem box12134_13_gram113_right_eq : splitChild? row12134Orientation.signs box12134_13_gram112_left 0 0 3 10 (-163640562402262) true = box12134_13_gram113_right := by decide +kernel

private def box12134_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram113_left.bind (run row12134Orientation.signs 20 0x90739741743040877194708491748493978391838173874343a1403143a787a38493a873a17343a1))).map Grid.toRows)
private def box12134_13_gram114_run0 : Option (Grid 12) := box12134_13_gram114_run0Rows.map Grid.ofRows
private theorem box12134_13_gram114_run0_eq : (box12134_13_gram113_left.bind (run row12134Orientation.signs 20 0x90739741743040877194708491748493978391838173874343a1403143a787a38493a873a17343a1)) = box12134_13_gram114_run0 := by decide +kernel

private theorem box12134_13_gram114_run : box12134_13_gram113_left.bind (run row12134Orientation.signs 20 0x90739741743040877194708491748493978391838173874343a1403143a787a38493a873a17343a1) = box12134_13_gram114_run0 :=
  box12134_13_gram114_run0_eq

def box12134_13_gram114 : Tree 12 := .close 20 0x90739741743040877194708491748493978391838173874343a1403143a787a38493a873a17343a1
private theorem box12134_13_gram114_checked : box12134_13_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram114_run (by decide +kernel)

private theorem box12134_13_gram115_run : box12134_13_gram113_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram113_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram113_right

private def box12134_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram113_right 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram115_left : Option (Grid 12) := box12134_13_gram115_leftRows.map Grid.ofRows
private theorem box12134_13_gram115_left_eq : splitChild? row12134Orientation.signs box12134_13_gram113_right 0 0 9 10 (73001715535639) false = box12134_13_gram115_left := by decide +kernel

private def box12134_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram113_right 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram115_right : Option (Grid 12) := box12134_13_gram115_rightRows.map Grid.ofRows
private theorem box12134_13_gram115_right_eq : splitChild? row12134Orientation.signs box12134_13_gram113_right 0 0 9 10 (73001715535639) true = box12134_13_gram115_right := by decide +kernel

private def box12134_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram115_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram116_run0 : Option (Grid 12) := box12134_13_gram116_run0Rows.map Grid.ofRows
private theorem box12134_13_gram116_run0_eq : (box12134_13_gram115_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram116_run0 := by decide +kernel

private theorem box12134_13_gram116_run : box12134_13_gram115_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram116_run0 :=
  box12134_13_gram116_run0_eq

def box12134_13_gram116 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram116_checked : box12134_13_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram116_run (by decide +kernel)

private def box12134_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram115_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_13_gram117_run0 : Option (Grid 12) := box12134_13_gram117_run0Rows.map Grid.ofRows
private theorem box12134_13_gram117_run0_eq : (box12134_13_gram115_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_13_gram117_run0 := by decide +kernel

private theorem box12134_13_gram117_run : box12134_13_gram115_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_13_gram117_run0 :=
  box12134_13_gram117_run0_eq

private def box12134_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram117_run0 0 0 3 9 (140980850685605) false).map Grid.toRows)
private def box12134_13_gram117_left : Option (Grid 12) := box12134_13_gram117_leftRows.map Grid.ofRows
private theorem box12134_13_gram117_left_eq : splitChild? row12134Orientation.signs box12134_13_gram117_run0 0 0 3 9 (140980850685605) false = box12134_13_gram117_left := by decide +kernel

private def box12134_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram117_run0 0 0 3 9 (140980850685605) true).map Grid.toRows)
private def box12134_13_gram117_right : Option (Grid 12) := box12134_13_gram117_rightRows.map Grid.ofRows
private theorem box12134_13_gram117_right_eq : splitChild? row12134Orientation.signs box12134_13_gram117_run0 0 0 3 9 (140980850685605) true = box12134_13_gram117_right := by decide +kernel

private def box12134_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram117_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_13_gram118_run0 : Option (Grid 12) := box12134_13_gram118_run0Rows.map Grid.ofRows
private theorem box12134_13_gram118_run0_eq : (box12134_13_gram117_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_13_gram118_run0 := by decide +kernel

private theorem box12134_13_gram118_run : box12134_13_gram117_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_13_gram118_run0 :=
  box12134_13_gram118_run0_eq

private def box12134_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram118_run0 0 0 3 10 (-140980850685607) false).map Grid.toRows)
private def box12134_13_gram118_left : Option (Grid 12) := box12134_13_gram118_leftRows.map Grid.ofRows
private theorem box12134_13_gram118_left_eq : splitChild? row12134Orientation.signs box12134_13_gram118_run0 0 0 3 10 (-140980850685607) false = box12134_13_gram118_left := by decide +kernel

private def box12134_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram118_run0 0 0 3 10 (-140980850685607) true).map Grid.toRows)
private def box12134_13_gram118_right : Option (Grid 12) := box12134_13_gram118_rightRows.map Grid.ofRows
private theorem box12134_13_gram118_right_eq : splitChild? row12134Orientation.signs box12134_13_gram118_run0 0 0 3 10 (-140980850685607) true = box12134_13_gram118_right := by decide +kernel

private def box12134_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram118_left.bind (run row12134Orientation.signs 11 0x8471874171948174849397839183817343a787a3a893))).map Grid.toRows)
private def box12134_13_gram119_run0 : Option (Grid 12) := box12134_13_gram119_run0Rows.map Grid.ofRows
private theorem box12134_13_gram119_run0_eq : (box12134_13_gram118_left.bind (run row12134Orientation.signs 11 0x8471874171948174849397839183817343a787a3a893)) = box12134_13_gram119_run0 := by decide +kernel

private theorem box12134_13_gram119_run : box12134_13_gram118_left.bind (run row12134Orientation.signs 11 0x8471874171948174849397839183817343a787a3a893) = box12134_13_gram119_run0 :=
  box12134_13_gram119_run0_eq

def box12134_13_gram119 : Tree 12 := .close 11 0x8471874171948174849397839183817343a787a3a893
private theorem box12134_13_gram119_checked : box12134_13_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram119_run (by decide +kernel)

private def box12134_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram118_right.bind (run row12134Orientation.signs 6 0x84939183817343a787a3a893))).map Grid.toRows)
private def box12134_13_gram120_run0 : Option (Grid 12) := box12134_13_gram120_run0Rows.map Grid.ofRows
private theorem box12134_13_gram120_run0_eq : (box12134_13_gram118_right.bind (run row12134Orientation.signs 6 0x84939183817343a787a3a893)) = box12134_13_gram120_run0 := by decide +kernel

private theorem box12134_13_gram120_run : box12134_13_gram118_right.bind (run row12134Orientation.signs 6 0x84939183817343a787a3a893) = box12134_13_gram120_run0 :=
  box12134_13_gram120_run0_eq

private def box12134_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram120_run0 0 0 9 10 (95661427252294) false).map Grid.toRows)
private def box12134_13_gram120_left : Option (Grid 12) := box12134_13_gram120_leftRows.map Grid.ofRows
private theorem box12134_13_gram120_left_eq : splitChild? row12134Orientation.signs box12134_13_gram120_run0 0 0 9 10 (95661427252294) false = box12134_13_gram120_left := by decide +kernel

private def box12134_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram120_run0 0 0 9 10 (95661427252294) true).map Grid.toRows)
private def box12134_13_gram120_right : Option (Grid 12) := box12134_13_gram120_rightRows.map Grid.ofRows
private theorem box12134_13_gram120_right_eq : splitChild? row12134Orientation.signs box12134_13_gram120_run0 0 0 9 10 (95661427252294) true = box12134_13_gram120_right := by decide +kernel

private def box12134_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram120_left.bind (run row12134Orientation.signs 6 0x974197a4719497a397838741))).map Grid.toRows)
private def box12134_13_gram121_run0 : Option (Grid 12) := box12134_13_gram121_run0Rows.map Grid.ofRows
private theorem box12134_13_gram121_run0_eq : (box12134_13_gram120_left.bind (run row12134Orientation.signs 6 0x974197a4719497a397838741)) = box12134_13_gram121_run0 := by decide +kernel

private theorem box12134_13_gram121_run : box12134_13_gram120_left.bind (run row12134Orientation.signs 6 0x974197a4719497a397838741) = box12134_13_gram121_run0 :=
  box12134_13_gram121_run0_eq

def box12134_13_gram121 : Tree 12 := .close 6 0x974197a4719497a397838741
private theorem box12134_13_gram121_checked : box12134_13_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram120_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram121_run (by decide +kernel)

private def box12134_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram120_right.bind (run row12134Orientation.signs 8 0x918791748793974197bab79497838741))).map Grid.toRows)
private def box12134_13_gram122_run0 : Option (Grid 12) := box12134_13_gram122_run0Rows.map Grid.ofRows
private theorem box12134_13_gram122_run0_eq : (box12134_13_gram120_right.bind (run row12134Orientation.signs 8 0x918791748793974197bab79497838741)) = box12134_13_gram122_run0 := by decide +kernel

private theorem box12134_13_gram122_run : box12134_13_gram120_right.bind (run row12134Orientation.signs 8 0x918791748793974197bab79497838741) = box12134_13_gram122_run0 :=
  box12134_13_gram122_run0_eq

def box12134_13_gram122 : Tree 12 := .close 8 0x918791748793974197bab79497838741
private theorem box12134_13_gram122_checked : box12134_13_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram120_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram122_run (by decide +kernel)

def box12134_13_gram120 : Tree 12 := .split 6 0x84939183817343a787a3a893 9 10 (95661427252294) box12134_13_gram121 box12134_13_gram122
private theorem box12134_13_gram120_checked : box12134_13_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram118_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram120_run box12134_13_gram120_left_eq box12134_13_gram120_right_eq box12134_13_gram121_checked box12134_13_gram122_checked

def box12134_13_gram118 : Tree 12 := .split 1 0x8193 3 10 (-140980850685607) box12134_13_gram119 box12134_13_gram120
private theorem box12134_13_gram118_checked : box12134_13_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram117_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram118_run box12134_13_gram118_left_eq box12134_13_gram118_right_eq box12134_13_gram119_checked box12134_13_gram120_checked

private def box12134_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram117_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193))).map Grid.toRows)
private def box12134_13_gram123_run0 : Option (Grid 12) := box12134_13_gram123_run0Rows.map Grid.ofRows
private theorem box12134_13_gram123_run0_eq : (box12134_13_gram117_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193)) = box12134_13_gram123_run0 := by decide +kernel

private theorem box12134_13_gram123_run : box12134_13_gram117_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193) = box12134_13_gram123_run0 :=
  box12134_13_gram123_run0_eq

private def box12134_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram123_run0 0 0 3 10 (-140980850685607) false).map Grid.toRows)
private def box12134_13_gram123_left : Option (Grid 12) := box12134_13_gram123_leftRows.map Grid.ofRows
private theorem box12134_13_gram123_left_eq : splitChild? row12134Orientation.signs box12134_13_gram123_run0 0 0 3 10 (-140980850685607) false = box12134_13_gram123_left := by decide +kernel

private def box12134_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram123_run0 0 0 3 10 (-140980850685607) true).map Grid.toRows)
private def box12134_13_gram123_right : Option (Grid 12) := box12134_13_gram123_rightRows.map Grid.ofRows
private theorem box12134_13_gram123_right_eq : splitChild? row12134Orientation.signs box12134_13_gram123_run0 0 0 3 10 (-140980850685607) true = box12134_13_gram123_right := by decide +kernel

private def box12134_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram123_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893))).map Grid.toRows)
private def box12134_13_gram124_run0 : Option (Grid 12) := box12134_13_gram124_run0Rows.map Grid.ofRows
private theorem box12134_13_gram124_run0_eq : (box12134_13_gram123_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893)) = box12134_13_gram124_run0 := by decide +kernel

private theorem box12134_13_gram124_run : box12134_13_gram123_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893) = box12134_13_gram124_run0 :=
  box12134_13_gram124_run0_eq

def box12134_13_gram124 : Tree 12 := .close 7 0x817484938173847143a787a3a893
private theorem box12134_13_gram124_checked : box12134_13_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram123_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram124_run (by decide +kernel)

private def box12134_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram123_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_13_gram125_run0 : Option (Grid 12) := box12134_13_gram125_run0Rows.map Grid.ofRows
private theorem box12134_13_gram125_run0_eq : (box12134_13_gram123_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_13_gram125_run0 := by decide +kernel

private theorem box12134_13_gram125_run : box12134_13_gram123_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_13_gram125_run0 :=
  box12134_13_gram125_run0_eq

def box12134_13_gram125 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_13_gram125_checked : box12134_13_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram123_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram125_run (by decide +kernel)

def box12134_13_gram123 : Tree 12 := .split 4 0x817387a3a8938193 3 10 (-140980850685607) box12134_13_gram124 box12134_13_gram125
private theorem box12134_13_gram123_checked : box12134_13_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram117_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram123_run box12134_13_gram123_left_eq box12134_13_gram123_right_eq box12134_13_gram124_checked box12134_13_gram125_checked

def box12134_13_gram117 : Tree 12 := .split 1 0xb4a9 3 9 (140980850685605) box12134_13_gram118 box12134_13_gram123
private theorem box12134_13_gram117_checked : box12134_13_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram115_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram117_run box12134_13_gram117_left_eq box12134_13_gram117_right_eq box12134_13_gram118_checked box12134_13_gram123_checked

def box12134_13_gram115 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram116 box12134_13_gram117
private theorem box12134_13_gram115_checked : box12134_13_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram113_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram115_run box12134_13_gram115_left_eq box12134_13_gram115_right_eq box12134_13_gram116_checked box12134_13_gram117_checked

def box12134_13_gram113 : Tree 12 := .split 0 0x0 3 10 (-163640562402262) box12134_13_gram114 box12134_13_gram115
private theorem box12134_13_gram113_checked : box12134_13_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram113_run box12134_13_gram113_left_eq box12134_13_gram113_right_eq box12134_13_gram114_checked box12134_13_gram115_checked

private theorem box12134_13_gram126_run : box12134_13_gram112_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram112_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram112_right

private def box12134_13_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram112_right 0 0 3 10 (-163640562402262) false).map Grid.toRows)
private def box12134_13_gram126_left : Option (Grid 12) := box12134_13_gram126_leftRows.map Grid.ofRows
private theorem box12134_13_gram126_left_eq : splitChild? row12134Orientation.signs box12134_13_gram112_right 0 0 3 10 (-163640562402262) false = box12134_13_gram126_left := by decide +kernel

private def box12134_13_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram112_right 0 0 3 10 (-163640562402262) true).map Grid.toRows)
private def box12134_13_gram126_right : Option (Grid 12) := box12134_13_gram126_rightRows.map Grid.ofRows
private theorem box12134_13_gram126_right_eq : splitChild? row12134Orientation.signs box12134_13_gram112_right 0 0 3 10 (-163640562402262) true = box12134_13_gram126_right := by decide +kernel

private def box12134_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram126_left.bind (run row12134Orientation.signs 14 0x874184908173874384319031403143a787a391a38193a873914343a1))).map Grid.toRows)
private def box12134_13_gram127_run0 : Option (Grid 12) := box12134_13_gram127_run0Rows.map Grid.ofRows
private theorem box12134_13_gram127_run0_eq : (box12134_13_gram126_left.bind (run row12134Orientation.signs 14 0x874184908173874384319031403143a787a391a38193a873914343a1)) = box12134_13_gram127_run0 := by decide +kernel

private theorem box12134_13_gram127_run : box12134_13_gram126_left.bind (run row12134Orientation.signs 14 0x874184908173874384319031403143a787a391a38193a873914343a1) = box12134_13_gram127_run0 :=
  box12134_13_gram127_run0_eq

def box12134_13_gram127 : Tree 12 := .close 14 0x874184908173874384319031403143a787a391a38193a873914343a1
private theorem box12134_13_gram127_checked : box12134_13_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram126_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram127_run (by decide +kernel)

private theorem box12134_13_gram128_run : box12134_13_gram126_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram126_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram126_right

private def box12134_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram126_right 0 0 9 10 (73001715535639) false).map Grid.toRows)
private def box12134_13_gram128_left : Option (Grid 12) := box12134_13_gram128_leftRows.map Grid.ofRows
private theorem box12134_13_gram128_left_eq : splitChild? row12134Orientation.signs box12134_13_gram126_right 0 0 9 10 (73001715535639) false = box12134_13_gram128_left := by decide +kernel

private def box12134_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram126_right 0 0 9 10 (73001715535639) true).map Grid.toRows)
private def box12134_13_gram128_right : Option (Grid 12) := box12134_13_gram128_rightRows.map Grid.ofRows
private theorem box12134_13_gram128_right_eq : splitChild? row12134Orientation.signs box12134_13_gram126_right 0 0 9 10 (73001715535639) true = box12134_13_gram128_right := by decide +kernel

private def box12134_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram128_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_13_gram129_run0 : Option (Grid 12) := box12134_13_gram129_run0Rows.map Grid.ofRows
private theorem box12134_13_gram129_run0_eq : (box12134_13_gram128_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_13_gram129_run0 := by decide +kernel

private theorem box12134_13_gram129_run : box12134_13_gram128_left.bind (run row12134Orientation.signs 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_13_gram129_run0 :=
  box12134_13_gram129_run0_eq

def box12134_13_gram129 : Tree 12 := .close 11 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_13_gram129_checked : box12134_13_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram128_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram129_run (by decide +kernel)

private def box12134_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram128_right.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_13_gram130_run0 : Option (Grid 12) := box12134_13_gram130_run0Rows.map Grid.ofRows
private theorem box12134_13_gram130_run0_eq : (box12134_13_gram128_right.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_13_gram130_run0 := by decide +kernel

private theorem box12134_13_gram130_run : box12134_13_gram128_right.bind (run row12134Orientation.signs 1 0x91a3) = box12134_13_gram130_run0 :=
  box12134_13_gram130_run0_eq

private def box12134_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram130_run0 0 0 3 9 (186300274118917) false).map Grid.toRows)
private def box12134_13_gram130_left : Option (Grid 12) := box12134_13_gram130_leftRows.map Grid.ofRows
private theorem box12134_13_gram130_left_eq : splitChild? row12134Orientation.signs box12134_13_gram130_run0 0 0 3 9 (186300274118917) false = box12134_13_gram130_left := by decide +kernel

private def box12134_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram130_run0 0 0 3 9 (186300274118917) true).map Grid.toRows)
private def box12134_13_gram130_right : Option (Grid 12) := box12134_13_gram130_rightRows.map Grid.ofRows
private theorem box12134_13_gram130_right_eq : splitChild? row12134Orientation.signs box12134_13_gram130_run0 0 0 3 9 (186300274118917) true = box12134_13_gram130_right := by decide +kernel

private def box12134_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram130_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193))).map Grid.toRows)
private def box12134_13_gram131_run0 : Option (Grid 12) := box12134_13_gram131_run0Rows.map Grid.ofRows
private theorem box12134_13_gram131_run0_eq : (box12134_13_gram130_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193)) = box12134_13_gram131_run0 := by decide +kernel

private theorem box12134_13_gram131_run : box12134_13_gram130_left.bind (run row12134Orientation.signs 7 0xa04343988471817387a3a8938193) = box12134_13_gram131_run0 :=
  box12134_13_gram131_run0_eq

def box12134_13_gram131 : Tree 12 := .close 7 0xa04343988471817387a3a8938193
private theorem box12134_13_gram131_checked : box12134_13_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram130_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram131_run (by decide +kernel)

private def box12134_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram130_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783))).map Grid.toRows)
private def box12134_13_gram132_run0 : Option (Grid 12) := box12134_13_gram132_run0Rows.map Grid.ofRows
private theorem box12134_13_gram132_run0_eq : (box12134_13_gram130_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783)) = box12134_13_gram132_run0 := by decide +kernel

private theorem box12134_13_gram132_run : box12134_13_gram130_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783) = box12134_13_gram132_run0 :=
  box12134_13_gram132_run0_eq

def box12134_13_gram132 : Tree 12 := .close 12 0x819781949174978384719741873187a391a3a89381939783
private theorem box12134_13_gram132_checked : box12134_13_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram130_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram132_run (by decide +kernel)

def box12134_13_gram130 : Tree 12 := .split 1 0x91a3 3 9 (186300274118917) box12134_13_gram131 box12134_13_gram132
private theorem box12134_13_gram130_checked : box12134_13_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram128_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram130_run box12134_13_gram130_left_eq box12134_13_gram130_right_eq box12134_13_gram131_checked box12134_13_gram132_checked

def box12134_13_gram128 : Tree 12 := .split 0 0x0 9 10 (73001715535639) box12134_13_gram129 box12134_13_gram130
private theorem box12134_13_gram128_checked : box12134_13_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram126_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram128_run box12134_13_gram128_left_eq box12134_13_gram128_right_eq box12134_13_gram129_checked box12134_13_gram130_checked

def box12134_13_gram126 : Tree 12 := .split 0 0x0 3 10 (-163640562402262) box12134_13_gram127 box12134_13_gram128
private theorem box12134_13_gram126_checked : box12134_13_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram112_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram126_run box12134_13_gram126_left_eq box12134_13_gram126_right_eq box12134_13_gram127_checked box12134_13_gram128_checked

def box12134_13_gram112 : Tree 12 := .split 1 0x97a4 3 9 (163640562402261) box12134_13_gram113 box12134_13_gram126
private theorem box12134_13_gram112_checked : box12134_13_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram112_run box12134_13_gram112_left_eq box12134_13_gram112_right_eq box12134_13_gram113_checked box12134_13_gram126_checked

private def box12134_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram111_right.bind (run row12134Orientation.signs 4 0x91a4a894a19491a3))).map Grid.toRows)
private def box12134_13_gram133_run0 : Option (Grid 12) := box12134_13_gram133_run0Rows.map Grid.ofRows
private theorem box12134_13_gram133_run0_eq : (box12134_13_gram111_right.bind (run row12134Orientation.signs 4 0x91a4a894a19491a3)) = box12134_13_gram133_run0 := by decide +kernel

private theorem box12134_13_gram133_run : box12134_13_gram111_right.bind (run row12134Orientation.signs 4 0x91a4a894a19491a3) = box12134_13_gram133_run0 :=
  box12134_13_gram133_run0_eq

private def box12134_13_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram133_run0 0 0 3 9 (163640562402261) false).map Grid.toRows)
private def box12134_13_gram133_left : Option (Grid 12) := box12134_13_gram133_leftRows.map Grid.ofRows
private theorem box12134_13_gram133_left_eq : splitChild? row12134Orientation.signs box12134_13_gram133_run0 0 0 3 9 (163640562402261) false = box12134_13_gram133_left := by decide +kernel

private def box12134_13_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram133_run0 0 0 3 9 (163640562402261) true).map Grid.toRows)
private def box12134_13_gram133_right : Option (Grid 12) := box12134_13_gram133_rightRows.map Grid.ofRows
private theorem box12134_13_gram133_right_eq : splitChild? row12134Orientation.signs box12134_13_gram133_run0 0 0 3 9 (163640562402261) true = box12134_13_gram133_right := by decide +kernel

private def box12134_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram133_left.bind (run row12134Orientation.signs 2 0xa3948193))).map Grid.toRows)
private def box12134_13_gram134_run0 : Option (Grid 12) := box12134_13_gram134_run0Rows.map Grid.ofRows
private theorem box12134_13_gram134_run0_eq : (box12134_13_gram133_left.bind (run row12134Orientation.signs 2 0xa3948193)) = box12134_13_gram134_run0 := by decide +kernel

private theorem box12134_13_gram134_run : box12134_13_gram133_left.bind (run row12134Orientation.signs 2 0xa3948193) = box12134_13_gram134_run0 :=
  box12134_13_gram134_run0_eq

private def box12134_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram134_run0 0 0 9 10 (163640562402261) false).map Grid.toRows)
private def box12134_13_gram134_left : Option (Grid 12) := box12134_13_gram134_leftRows.map Grid.ofRows
private theorem box12134_13_gram134_left_eq : splitChild? row12134Orientation.signs box12134_13_gram134_run0 0 0 9 10 (163640562402261) false = box12134_13_gram134_left := by decide +kernel

private def box12134_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram134_run0 0 0 9 10 (163640562402261) true).map Grid.toRows)
private def box12134_13_gram134_right : Option (Grid 12) := box12134_13_gram134_rightRows.map Grid.ofRows
private theorem box12134_13_gram134_right_eq : splitChild? row12134Orientation.signs box12134_13_gram134_run0 0 0 9 10 (163640562402261) true = box12134_13_gram134_right := by decide +kernel

private def box12134_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram134_left.bind (run row12134Orientation.signs 2 0x97baa194))).map Grid.toRows)
private def box12134_13_gram135_run0 : Option (Grid 12) := box12134_13_gram135_run0Rows.map Grid.ofRows
private theorem box12134_13_gram135_run0_eq : (box12134_13_gram134_left.bind (run row12134Orientation.signs 2 0x97baa194)) = box12134_13_gram135_run0 := by decide +kernel

private theorem box12134_13_gram135_run : box12134_13_gram134_left.bind (run row12134Orientation.signs 2 0x97baa194) = box12134_13_gram135_run0 :=
  box12134_13_gram135_run0_eq

private def box12134_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram135_run0 0 0 3 10 (-155863609980256) false).map Grid.toRows)
private def box12134_13_gram135_left : Option (Grid 12) := box12134_13_gram135_leftRows.map Grid.ofRows
private theorem box12134_13_gram135_left_eq : splitChild? row12134Orientation.signs box12134_13_gram135_run0 0 0 3 10 (-155863609980256) false = box12134_13_gram135_left := by decide +kernel

private def box12134_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram135_run0 0 0 3 10 (-155863609980256) true).map Grid.toRows)
private def box12134_13_gram135_right : Option (Grid 12) := box12134_13_gram135_rightRows.map Grid.ofRows
private theorem box12134_13_gram135_right_eq : splitChild? row12134Orientation.signs box12134_13_gram135_run0 0 0 3 10 (-155863609980256) true = box12134_13_gram135_right := by decide +kernel

private def box12134_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram135_left.bind (run row12134Orientation.signs 13 0x87a1a891874181a7a19487a391a3a89384938193a87393a143a1))).map Grid.toRows)
private def box12134_13_gram136_run0 : Option (Grid 12) := box12134_13_gram136_run0Rows.map Grid.ofRows
private theorem box12134_13_gram136_run0_eq : (box12134_13_gram135_left.bind (run row12134Orientation.signs 13 0x87a1a891874181a7a19487a391a3a89384938193a87393a143a1)) = box12134_13_gram136_run0 := by decide +kernel

private theorem box12134_13_gram136_run : box12134_13_gram135_left.bind (run row12134Orientation.signs 13 0x87a1a891874181a7a19487a391a3a89384938193a87393a143a1) = box12134_13_gram136_run0 :=
  box12134_13_gram136_run0_eq

def box12134_13_gram136 : Tree 12 := .close 13 0x87a1a891874181a7a19487a391a3a89384938193a87393a143a1
private theorem box12134_13_gram136_checked : box12134_13_gram136.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram135_left = true :=
  Tree.checkToFrom_close_eq box12134_13_gram136_run (by decide +kernel)

private def box12134_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram135_right.bind (run row12134Orientation.signs 32 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a3))).map Grid.toRows)
private def box12134_13_gram137_run0 : Option (Grid 12) := box12134_13_gram137_run0Rows.map Grid.ofRows
private theorem box12134_13_gram137_run0_eq : (box12134_13_gram135_right.bind (run row12134Orientation.signs 32 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a3)) = box12134_13_gram137_run0 := by decide +kernel

private def box12134_13_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram137_run0.bind (run row12134Orientation.signs 6 0x947197417194917497839183))).map Grid.toRows)
private def box12134_13_gram137_run32 : Option (Grid 12) := box12134_13_gram137_run32Rows.map Grid.ofRows
private theorem box12134_13_gram137_run32_eq : (box12134_13_gram137_run0.bind (run row12134Orientation.signs 6 0x947197417194917497839183)) = box12134_13_gram137_run32 := by decide +kernel

private theorem box12134_13_gram137_run : box12134_13_gram135_right.bind (run row12134Orientation.signs 38 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a3) = box12134_13_gram137_run32 :=
  run_from_eq row12134Orientation.signs 32 6 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a3 box12134_13_gram137_run0_eq (box12134_13_gram137_run32_eq)

def box12134_13_gram137 : Tree 12 := .close 38 0x947197417194917497839183817387a1a890a19491838173a073a081a8719031a19487a3918370838173a871a89087a390a3a0739031a890a19490a3a093918370838173a0737081903187a3
private theorem box12134_13_gram137_checked : box12134_13_gram137.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram135_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram137_run (by decide +kernel)

def box12134_13_gram135 : Tree 12 := .split 2 0x97baa194 3 10 (-155863609980256) box12134_13_gram136 box12134_13_gram137
private theorem box12134_13_gram135_checked : box12134_13_gram135.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram134_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram135_run box12134_13_gram135_left_eq box12134_13_gram135_right_eq box12134_13_gram136_checked box12134_13_gram137_checked

private def box12134_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram134_right.bind (run row12134Orientation.signs 1 0x53a9))).map Grid.toRows)
private def box12134_13_gram138_run0 : Option (Grid 12) := box12134_13_gram138_run0Rows.map Grid.ofRows
private theorem box12134_13_gram138_run0_eq : (box12134_13_gram134_right.bind (run row12134Orientation.signs 1 0x53a9)) = box12134_13_gram138_run0 := by decide +kernel

private theorem box12134_13_gram138_run : box12134_13_gram134_right.bind (run row12134Orientation.signs 1 0x53a9) = box12134_13_gram138_run0 :=
  box12134_13_gram138_run0_eq

def box12134_13_gram138 : Tree 12 := .close 1 0x53a9
private theorem box12134_13_gram138_checked : box12134_13_gram138.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram138_run (by decide +kernel)

def box12134_13_gram134 : Tree 12 := .split 2 0xa3948193 9 10 (163640562402261) box12134_13_gram135 box12134_13_gram138
private theorem box12134_13_gram134_checked : box12134_13_gram134.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram133_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram134_run box12134_13_gram134_left_eq box12134_13_gram134_right_eq box12134_13_gram135_checked box12134_13_gram138_checked

private def box12134_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_gram133_right.bind (run row12134Orientation.signs 18 0x7195917475a39583518381739753875397a193a1a3919741973153a95398a19491a3a931))).map Grid.toRows)
private def box12134_13_gram139_run0 : Option (Grid 12) := box12134_13_gram139_run0Rows.map Grid.ofRows
private theorem box12134_13_gram139_run0_eq : (box12134_13_gram133_right.bind (run row12134Orientation.signs 18 0x7195917475a39583518381739753875397a193a1a3919741973153a95398a19491a3a931)) = box12134_13_gram139_run0 := by decide +kernel

private theorem box12134_13_gram139_run : box12134_13_gram133_right.bind (run row12134Orientation.signs 18 0x7195917475a39583518381739753875397a193a1a3919741973153a95398a19491a3a931) = box12134_13_gram139_run0 :=
  box12134_13_gram139_run0_eq

def box12134_13_gram139 : Tree 12 := .close 18 0x7195917475a39583518381739753875397a193a1a3919741973153a95398a19491a3a931
private theorem box12134_13_gram139_checked : box12134_13_gram139.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram133_right = true :=
  Tree.checkToFrom_close_eq box12134_13_gram139_run (by decide +kernel)

def box12134_13_gram133 : Tree 12 := .split 4 0x91a4a894a19491a3 3 9 (163640562402261) box12134_13_gram134 box12134_13_gram139
private theorem box12134_13_gram133_checked : box12134_13_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram111_right = true :=
  Tree.checkToFrom_split_eq box12134_13_gram133_run box12134_13_gram133_left_eq box12134_13_gram133_right_eq box12134_13_gram134_checked box12134_13_gram139_checked

def box12134_13_gram111 : Tree 12 := .split 1 0xa173 9 10 (118321138968950) box12134_13_gram112 box12134_13_gram133
theorem box12134_13_gram111_checked : box12134_13_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box12134_13_gram111_run box12134_13_gram111_left_eq box12134_13_gram111_right_eq box12134_13_gram112_checked box12134_13_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
