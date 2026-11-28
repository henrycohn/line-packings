module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

/-! # Gram checks for row 12134 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram106_left.bind (run row12134Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12134_11_gram107_run0 : Option (Grid 12) := box12134_11_gram107_run0Rows.map Grid.ofRows
private theorem box12134_11_gram107_run0_eq : (box12134_11_gram106_left.bind (run row12134Orientation.signs 1 0xa173)) = box12134_11_gram107_run0 := by decide +kernel

private theorem box12134_11_gram107_run : box12134_11_gram106_left.bind (run row12134Orientation.signs 1 0xa173) = box12134_11_gram107_run0 :=
  box12134_11_gram107_run0_eq

private def box12134_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram107_run0 0 0 9 10 (116858542213402) false).map Grid.toRows)
private def box12134_11_gram107_left : Option (Grid 12) := box12134_11_gram107_leftRows.map Grid.ofRows
private theorem box12134_11_gram107_left_eq : splitChild? row12134Orientation.signs box12134_11_gram107_run0 0 0 9 10 (116858542213402) false = box12134_11_gram107_left := by decide +kernel

private def box12134_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram107_run0 0 0 9 10 (116858542213402) true).map Grid.toRows)
private def box12134_11_gram107_right : Option (Grid 12) := box12134_11_gram107_rightRows.map Grid.ofRows
private theorem box12134_11_gram107_right_eq : splitChild? row12134Orientation.signs box12134_11_gram107_run0 0 0 9 10 (116858542213402) true = box12134_11_gram107_right := by decide +kernel

private def box12134_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram107_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_11_gram108_run0 : Option (Grid 12) := box12134_11_gram108_run0Rows.map Grid.ofRows
private theorem box12134_11_gram108_run0_eq : (box12134_11_gram107_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_11_gram108_run0 := by decide +kernel

private theorem box12134_11_gram108_run : box12134_11_gram107_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_11_gram108_run0 :=
  box12134_11_gram108_run0_eq

private def box12134_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram108_run0 0 0 3 9 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram108_left : Option (Grid 12) := box12134_11_gram108_leftRows.map Grid.ofRows
private theorem box12134_11_gram108_left_eq : splitChild? row12134Orientation.signs box12134_11_gram108_run0 0 0 3 9 (162539828117554) false = box12134_11_gram108_left := by decide +kernel

private def box12134_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram108_run0 0 0 3 9 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram108_right : Option (Grid 12) := box12134_11_gram108_rightRows.map Grid.ofRows
private theorem box12134_11_gram108_right_eq : splitChild? row12134Orientation.signs box12134_11_gram108_run0 0 0 3 9 (162539828117554) true = box12134_11_gram108_right := by decide +kernel

private def box12134_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram108_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_11_gram109_run0 : Option (Grid 12) := box12134_11_gram109_run0Rows.map Grid.ofRows
private theorem box12134_11_gram109_run0_eq : (box12134_11_gram108_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_11_gram109_run0 := by decide +kernel

private theorem box12134_11_gram109_run : box12134_11_gram108_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_11_gram109_run0 :=
  box12134_11_gram109_run0_eq

private def box12134_11_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram109_run0 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box12134_11_gram109_left : Option (Grid 12) := box12134_11_gram109_leftRows.map Grid.ofRows
private theorem box12134_11_gram109_left_eq : splitChild? row12134Orientation.signs box12134_11_gram109_run0 0 0 3 10 (-162539828117555) false = box12134_11_gram109_left := by decide +kernel

private def box12134_11_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram109_run0 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box12134_11_gram109_right : Option (Grid 12) := box12134_11_gram109_rightRows.map Grid.ofRows
private theorem box12134_11_gram109_right_eq : splitChild? row12134Orientation.signs box12134_11_gram109_run0 0 0 3 10 (-162539828117555) true = box12134_11_gram109_right := by decide +kernel

private def box12134_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram109_left.bind (run row12134Orientation.signs 19 0x4031437040877084807440738743847170848174849387438143403143a787a38493a87343a1))).map Grid.toRows)
private def box12134_11_gram110_run0 : Option (Grid 12) := box12134_11_gram110_run0Rows.map Grid.ofRows
private theorem box12134_11_gram110_run0_eq : (box12134_11_gram109_left.bind (run row12134Orientation.signs 19 0x4031437040877084807440738743847170848174849387438143403143a787a38493a87343a1)) = box12134_11_gram110_run0 := by decide +kernel

private theorem box12134_11_gram110_run : box12134_11_gram109_left.bind (run row12134Orientation.signs 19 0x4031437040877084807440738743847170848174849387438143403143a787a38493a87343a1) = box12134_11_gram110_run0 :=
  box12134_11_gram110_run0_eq

def box12134_11_gram110 : Tree 12 := .close 19 0x4031437040877084807440738743847170848174849387438143403143a787a38493a87343a1
private theorem box12134_11_gram110_checked : box12134_11_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram109_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram110_run (by decide +kernel)

private theorem box12134_11_gram111_run : box12134_11_gram109_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram109_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram109_right

private def box12134_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram109_right 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram111_left : Option (Grid 12) := box12134_11_gram111_leftRows.map Grid.ofRows
private theorem box12134_11_gram111_left_eq : splitChild? row12134Orientation.signs box12134_11_gram109_right 0 0 9 10 (71177256309250) false = box12134_11_gram111_left := by decide +kernel

private def box12134_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram109_right 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram111_right : Option (Grid 12) := box12134_11_gram111_rightRows.map Grid.ofRows
private theorem box12134_11_gram111_right_eq : splitChild? row12134Orientation.signs box12134_11_gram109_right 0 0 9 10 (71177256309250) true = box12134_11_gram111_right := by decide +kernel

private def box12134_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram111_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram112_run0 : Option (Grid 12) := box12134_11_gram112_run0Rows.map Grid.ofRows
private theorem box12134_11_gram112_run0_eq : (box12134_11_gram111_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram112_run0 := by decide +kernel

private theorem box12134_11_gram112_run : box12134_11_gram111_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram112_run0 :=
  box12134_11_gram112_run0_eq

def box12134_11_gram112 : Tree 12 := .close 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram112_checked : box12134_11_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram111_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram112_run (by decide +kernel)

private def box12134_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram113_run0 : Option (Grid 12) := box12134_11_gram113_run0Rows.map Grid.ofRows
private theorem box12134_11_gram113_run0_eq : (box12134_11_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram113_run0 := by decide +kernel

private theorem box12134_11_gram113_run : box12134_11_gram111_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram113_run0 :=
  box12134_11_gram113_run0_eq

private def box12134_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram113_run0 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram113_left : Option (Grid 12) := box12134_11_gram113_leftRows.map Grid.ofRows
private theorem box12134_11_gram113_left_eq : splitChild? row12134Orientation.signs box12134_11_gram113_run0 0 0 3 9 (139699185165478) false = box12134_11_gram113_left := by decide +kernel

private def box12134_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram113_run0 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram113_right : Option (Grid 12) := box12134_11_gram113_rightRows.map Grid.ofRows
private theorem box12134_11_gram113_right_eq : splitChild? row12134Orientation.signs box12134_11_gram113_run0 0 0 3 9 (139699185165478) true = box12134_11_gram113_right := by decide +kernel

private def box12134_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram113_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_11_gram114_run0 : Option (Grid 12) := box12134_11_gram114_run0Rows.map Grid.ofRows
private theorem box12134_11_gram114_run0_eq : (box12134_11_gram113_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_11_gram114_run0 := by decide +kernel

private theorem box12134_11_gram114_run : box12134_11_gram113_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_11_gram114_run0 :=
  box12134_11_gram114_run0_eq

private def box12134_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram114_run0 0 0 3 10 (-139699185165479) false).map Grid.toRows)
private def box12134_11_gram114_left : Option (Grid 12) := box12134_11_gram114_leftRows.map Grid.ofRows
private theorem box12134_11_gram114_left_eq : splitChild? row12134Orientation.signs box12134_11_gram114_run0 0 0 3 10 (-139699185165479) false = box12134_11_gram114_left := by decide +kernel

private def box12134_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram114_run0 0 0 3 10 (-139699185165479) true).map Grid.toRows)
private def box12134_11_gram114_right : Option (Grid 12) := box12134_11_gram114_rightRows.map Grid.ofRows
private theorem box12134_11_gram114_right_eq : splitChild? row12134Orientation.signs box12134_11_gram114_run0 0 0 3 10 (-139699185165479) true = box12134_11_gram114_right := by decide +kernel

private def box12134_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram114_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893))).map Grid.toRows)
private def box12134_11_gram115_run0 : Option (Grid 12) := box12134_11_gram115_run0Rows.map Grid.ofRows
private theorem box12134_11_gram115_run0_eq : (box12134_11_gram114_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893)) = box12134_11_gram115_run0 := by decide +kernel

private theorem box12134_11_gram115_run : box12134_11_gram114_left.bind (run row12134Orientation.signs 8 0x8471874181748493817343a787a3a893) = box12134_11_gram115_run0 :=
  box12134_11_gram115_run0_eq

def box12134_11_gram115 : Tree 12 := .close 8 0x8471874181748493817343a787a3a893
private theorem box12134_11_gram115_checked : box12134_11_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram114_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram115_run (by decide +kernel)

private def box12134_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram114_right.bind (run row12134Orientation.signs 17 0x917497a39783a9739741874197bab79471949783874184939183817343a787a3a893))).map Grid.toRows)
private def box12134_11_gram116_run0 : Option (Grid 12) := box12134_11_gram116_run0Rows.map Grid.ofRows
private theorem box12134_11_gram116_run0_eq : (box12134_11_gram114_right.bind (run row12134Orientation.signs 17 0x917497a39783a9739741874197bab79471949783874184939183817343a787a3a893)) = box12134_11_gram116_run0 := by decide +kernel

private theorem box12134_11_gram116_run : box12134_11_gram114_right.bind (run row12134Orientation.signs 17 0x917497a39783a9739741874197bab79471949783874184939183817343a787a3a893) = box12134_11_gram116_run0 :=
  box12134_11_gram116_run0_eq

def box12134_11_gram116 : Tree 12 := .close 17 0x917497a39783a9739741874197bab79471949783874184939183817343a787a3a893
private theorem box12134_11_gram116_checked : box12134_11_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram114_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram116_run (by decide +kernel)

def box12134_11_gram114 : Tree 12 := .split 1 0x8193 3 10 (-139699185165479) box12134_11_gram115 box12134_11_gram116
private theorem box12134_11_gram114_checked : box12134_11_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram114_run box12134_11_gram114_left_eq box12134_11_gram114_right_eq box12134_11_gram115_checked box12134_11_gram116_checked

private def box12134_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram113_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193))).map Grid.toRows)
private def box12134_11_gram117_run0 : Option (Grid 12) := box12134_11_gram117_run0Rows.map Grid.ofRows
private theorem box12134_11_gram117_run0_eq : (box12134_11_gram113_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193)) = box12134_11_gram117_run0 := by decide +kernel

private theorem box12134_11_gram117_run : box12134_11_gram113_right.bind (run row12134Orientation.signs 4 0x817387a3a8938193) = box12134_11_gram117_run0 :=
  box12134_11_gram117_run0_eq

private def box12134_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram117_run0 0 0 3 10 (-139699185165479) false).map Grid.toRows)
private def box12134_11_gram117_left : Option (Grid 12) := box12134_11_gram117_leftRows.map Grid.ofRows
private theorem box12134_11_gram117_left_eq : splitChild? row12134Orientation.signs box12134_11_gram117_run0 0 0 3 10 (-139699185165479) false = box12134_11_gram117_left := by decide +kernel

private def box12134_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram117_run0 0 0 3 10 (-139699185165479) true).map Grid.toRows)
private def box12134_11_gram117_right : Option (Grid 12) := box12134_11_gram117_rightRows.map Grid.ofRows
private theorem box12134_11_gram117_right_eq : splitChild? row12134Orientation.signs box12134_11_gram117_run0 0 0 3 10 (-139699185165479) true = box12134_11_gram117_right := by decide +kernel

private def box12134_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram117_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893))).map Grid.toRows)
private def box12134_11_gram118_run0 : Option (Grid 12) := box12134_11_gram118_run0Rows.map Grid.ofRows
private theorem box12134_11_gram118_run0_eq : (box12134_11_gram117_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893)) = box12134_11_gram118_run0 := by decide +kernel

private theorem box12134_11_gram118_run : box12134_11_gram117_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893) = box12134_11_gram118_run0 :=
  box12134_11_gram118_run0_eq

def box12134_11_gram118 : Tree 12 := .close 7 0x817484938173847143a787a3a893
private theorem box12134_11_gram118_checked : box12134_11_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram118_run (by decide +kernel)

private def box12134_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram117_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_11_gram119_run0 : Option (Grid 12) := box12134_11_gram119_run0Rows.map Grid.ofRows
private theorem box12134_11_gram119_run0_eq : (box12134_11_gram117_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_11_gram119_run0 := by decide +kernel

private theorem box12134_11_gram119_run : box12134_11_gram117_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_11_gram119_run0 :=
  box12134_11_gram119_run0_eq

def box12134_11_gram119 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_11_gram119_checked : box12134_11_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram117_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram119_run (by decide +kernel)

def box12134_11_gram117 : Tree 12 := .split 4 0x817387a3a8938193 3 10 (-139699185165479) box12134_11_gram118 box12134_11_gram119
private theorem box12134_11_gram117_checked : box12134_11_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram117_run box12134_11_gram117_left_eq box12134_11_gram117_right_eq box12134_11_gram118_checked box12134_11_gram119_checked

def box12134_11_gram113 : Tree 12 := .split 1 0xb4a9 3 9 (139699185165478) box12134_11_gram114 box12134_11_gram117
private theorem box12134_11_gram113_checked : box12134_11_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram113_run box12134_11_gram113_left_eq box12134_11_gram113_right_eq box12134_11_gram114_checked box12134_11_gram117_checked

def box12134_11_gram111 : Tree 12 := .split 0 0x0 9 10 (71177256309250) box12134_11_gram112 box12134_11_gram113
private theorem box12134_11_gram111_checked : box12134_11_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram109_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram111_run box12134_11_gram111_left_eq box12134_11_gram111_right_eq box12134_11_gram112_checked box12134_11_gram113_checked

def box12134_11_gram109 : Tree 12 := .split 1 0x8193 3 10 (-162539828117555) box12134_11_gram110 box12134_11_gram111
private theorem box12134_11_gram109_checked : box12134_11_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram108_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram109_run box12134_11_gram109_left_eq box12134_11_gram109_right_eq box12134_11_gram110_checked box12134_11_gram111_checked

private theorem box12134_11_gram120_run : box12134_11_gram108_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram108_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram108_right

private def box12134_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram108_right 0 0 3 10 (-162539828117555) false).map Grid.toRows)
private def box12134_11_gram120_left : Option (Grid 12) := box12134_11_gram120_leftRows.map Grid.ofRows
private theorem box12134_11_gram120_left_eq : splitChild? row12134Orientation.signs box12134_11_gram108_right 0 0 3 10 (-162539828117555) false = box12134_11_gram120_left := by decide +kernel

private def box12134_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram108_right 0 0 3 10 (-162539828117555) true).map Grid.toRows)
private def box12134_11_gram120_right : Option (Grid 12) := box12134_11_gram120_rightRows.map Grid.ofRows
private theorem box12134_11_gram120_right_eq : splitChild? row12134Orientation.signs box12134_11_gram108_right 0 0 3 10 (-162539828117555) true = box12134_11_gram120_right := by decide +kernel

private def box12134_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram120_left.bind (run row12134Orientation.signs 15 0x8741849081748173874384319031403143a787a391a38193a873914343a1))).map Grid.toRows)
private def box12134_11_gram121_run0 : Option (Grid 12) := box12134_11_gram121_run0Rows.map Grid.ofRows
private theorem box12134_11_gram121_run0_eq : (box12134_11_gram120_left.bind (run row12134Orientation.signs 15 0x8741849081748173874384319031403143a787a391a38193a873914343a1)) = box12134_11_gram121_run0 := by decide +kernel

private theorem box12134_11_gram121_run : box12134_11_gram120_left.bind (run row12134Orientation.signs 15 0x8741849081748173874384319031403143a787a391a38193a873914343a1) = box12134_11_gram121_run0 :=
  box12134_11_gram121_run0_eq

def box12134_11_gram121 : Tree 12 := .close 15 0x8741849081748173874384319031403143a787a391a38193a873914343a1
private theorem box12134_11_gram121_checked : box12134_11_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram120_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram121_run (by decide +kernel)

private theorem box12134_11_gram122_run : box12134_11_gram120_right.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram120_right :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram120_right

private def box12134_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram120_right 0 0 9 10 (71177256309250) false).map Grid.toRows)
private def box12134_11_gram122_left : Option (Grid 12) := box12134_11_gram122_leftRows.map Grid.ofRows
private theorem box12134_11_gram122_left_eq : splitChild? row12134Orientation.signs box12134_11_gram120_right 0 0 9 10 (71177256309250) false = box12134_11_gram122_left := by decide +kernel

private def box12134_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram120_right 0 0 9 10 (71177256309250) true).map Grid.toRows)
private def box12134_11_gram122_right : Option (Grid 12) := box12134_11_gram122_rightRows.map Grid.ofRows
private theorem box12134_11_gram122_right_eq : splitChild? row12134Orientation.signs box12134_11_gram120_right 0 0 9 10 (71177256309250) true = box12134_11_gram122_right := by decide +kernel

private def box12134_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram122_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_11_gram123_run0 : Option (Grid 12) := box12134_11_gram123_run0Rows.map Grid.ofRows
private theorem box12134_11_gram123_run0_eq : (box12134_11_gram122_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9)) = box12134_11_gram123_run0 := by decide +kernel

private theorem box12134_11_gram123_run : box12134_11_gram122_left.bind (run row12134Orientation.signs 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9) = box12134_11_gram123_run0 :=
  box12134_11_gram123_run0_eq

def box12134_11_gram123 : Tree 12 := .close 17 0xb4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a9
private theorem box12134_11_gram123_checked : box12134_11_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram122_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram123_run (by decide +kernel)

private def box12134_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram122_right.bind (run row12134Orientation.signs 1 0x91a3))).map Grid.toRows)
private def box12134_11_gram124_run0 : Option (Grid 12) := box12134_11_gram124_run0Rows.map Grid.ofRows
private theorem box12134_11_gram124_run0_eq : (box12134_11_gram122_right.bind (run row12134Orientation.signs 1 0x91a3)) = box12134_11_gram124_run0 := by decide +kernel

private theorem box12134_11_gram124_run : box12134_11_gram122_right.bind (run row12134Orientation.signs 1 0x91a3) = box12134_11_gram124_run0 :=
  box12134_11_gram124_run0_eq

private def box12134_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram124_run0 0 0 3 9 (185380471069630) false).map Grid.toRows)
private def box12134_11_gram124_left : Option (Grid 12) := box12134_11_gram124_leftRows.map Grid.ofRows
private theorem box12134_11_gram124_left_eq : splitChild? row12134Orientation.signs box12134_11_gram124_run0 0 0 3 9 (185380471069630) false = box12134_11_gram124_left := by decide +kernel

private def box12134_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram124_run0 0 0 3 9 (185380471069630) true).map Grid.toRows)
private def box12134_11_gram124_right : Option (Grid 12) := box12134_11_gram124_rightRows.map Grid.ofRows
private theorem box12134_11_gram124_right_eq : splitChild? row12134Orientation.signs box12134_11_gram124_run0 0 0 3 9 (185380471069630) true = box12134_11_gram124_right := by decide +kernel

private def box12134_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram124_left.bind (run row12134Orientation.signs 8 0xa043439884718731817387a3a8938193))).map Grid.toRows)
private def box12134_11_gram125_run0 : Option (Grid 12) := box12134_11_gram125_run0Rows.map Grid.ofRows
private theorem box12134_11_gram125_run0_eq : (box12134_11_gram124_left.bind (run row12134Orientation.signs 8 0xa043439884718731817387a3a8938193)) = box12134_11_gram125_run0 := by decide +kernel

private theorem box12134_11_gram125_run : box12134_11_gram124_left.bind (run row12134Orientation.signs 8 0xa043439884718731817387a3a8938193) = box12134_11_gram125_run0 :=
  box12134_11_gram125_run0_eq

def box12134_11_gram125 : Tree 12 := .close 8 0xa043439884718731817387a3a8938193
private theorem box12134_11_gram125_checked : box12134_11_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram125_run (by decide +kernel)

private def box12134_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram124_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783))).map Grid.toRows)
private def box12134_11_gram126_run0 : Option (Grid 12) := box12134_11_gram126_run0Rows.map Grid.ofRows
private theorem box12134_11_gram126_run0_eq : (box12134_11_gram124_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783)) = box12134_11_gram126_run0 := by decide +kernel

private theorem box12134_11_gram126_run : box12134_11_gram124_right.bind (run row12134Orientation.signs 12 0x819781949174978384719741873187a391a3a89381939783) = box12134_11_gram126_run0 :=
  box12134_11_gram126_run0_eq

def box12134_11_gram126 : Tree 12 := .close 12 0x819781949174978384719741873187a391a3a89381939783
private theorem box12134_11_gram126_checked : box12134_11_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram126_run (by decide +kernel)

def box12134_11_gram124 : Tree 12 := .split 1 0x91a3 3 9 (185380471069630) box12134_11_gram125 box12134_11_gram126
private theorem box12134_11_gram124_checked : box12134_11_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram122_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram124_run box12134_11_gram124_left_eq box12134_11_gram124_right_eq box12134_11_gram125_checked box12134_11_gram126_checked

def box12134_11_gram122 : Tree 12 := .split 0 0x0 9 10 (71177256309250) box12134_11_gram123 box12134_11_gram124
private theorem box12134_11_gram122_checked : box12134_11_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram122_run box12134_11_gram122_left_eq box12134_11_gram122_right_eq box12134_11_gram123_checked box12134_11_gram124_checked

def box12134_11_gram120 : Tree 12 := .split 0 0x0 3 10 (-162539828117555) box12134_11_gram121 box12134_11_gram122
private theorem box12134_11_gram120_checked : box12134_11_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram108_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram120_run box12134_11_gram120_left_eq box12134_11_gram120_right_eq box12134_11_gram121_checked box12134_11_gram122_checked

def box12134_11_gram108 : Tree 12 := .split 1 0x97a4 3 9 (162539828117554) box12134_11_gram109 box12134_11_gram120
private theorem box12134_11_gram108_checked : box12134_11_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram107_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram108_run box12134_11_gram108_left_eq box12134_11_gram108_right_eq box12134_11_gram109_checked box12134_11_gram120_checked

private def box12134_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram107_right.bind (run row12134Orientation.signs 3 0x53a991a4a894))).map Grid.toRows)
private def box12134_11_gram127_run0 : Option (Grid 12) := box12134_11_gram127_run0Rows.map Grid.ofRows
private theorem box12134_11_gram127_run0_eq : (box12134_11_gram107_right.bind (run row12134Orientation.signs 3 0x53a991a4a894)) = box12134_11_gram127_run0 := by decide +kernel

private theorem box12134_11_gram127_run : box12134_11_gram107_right.bind (run row12134Orientation.signs 3 0x53a991a4a894) = box12134_11_gram127_run0 :=
  box12134_11_gram127_run0_eq

private def box12134_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram127_run0 0 0 3 9 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram127_left : Option (Grid 12) := box12134_11_gram127_leftRows.map Grid.ofRows
private theorem box12134_11_gram127_left_eq : splitChild? row12134Orientation.signs box12134_11_gram127_run0 0 0 3 9 (162539828117554) false = box12134_11_gram127_left := by decide +kernel

private def box12134_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram127_run0 0 0 3 9 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram127_right : Option (Grid 12) := box12134_11_gram127_rightRows.map Grid.ofRows
private theorem box12134_11_gram127_right_eq : splitChild? row12134Orientation.signs box12134_11_gram127_run0 0 0 3 9 (162539828117554) true = box12134_11_gram127_right := by decide +kernel

private def box12134_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram127_left.bind (run row12134Orientation.signs 2 0xa3948193))).map Grid.toRows)
private def box12134_11_gram128_run0 : Option (Grid 12) := box12134_11_gram128_run0Rows.map Grid.ofRows
private theorem box12134_11_gram128_run0_eq : (box12134_11_gram127_left.bind (run row12134Orientation.signs 2 0xa3948193)) = box12134_11_gram128_run0 := by decide +kernel

private theorem box12134_11_gram128_run : box12134_11_gram127_left.bind (run row12134Orientation.signs 2 0xa3948193) = box12134_11_gram128_run0 :=
  box12134_11_gram128_run0_eq

private def box12134_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram128_run0 0 0 9 10 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram128_left : Option (Grid 12) := box12134_11_gram128_leftRows.map Grid.ofRows
private theorem box12134_11_gram128_left_eq : splitChild? row12134Orientation.signs box12134_11_gram128_run0 0 0 9 10 (162539828117554) false = box12134_11_gram128_left := by decide +kernel

private def box12134_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram128_run0 0 0 9 10 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram128_right : Option (Grid 12) := box12134_11_gram128_rightRows.map Grid.ofRows
private theorem box12134_11_gram128_right_eq : splitChild? row12134Orientation.signs box12134_11_gram128_run0 0 0 9 10 (162539828117554) true = box12134_11_gram128_right := by decide +kernel

private def box12134_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram128_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_11_gram129_run0 : Option (Grid 12) := box12134_11_gram129_run0Rows.map Grid.ofRows
private theorem box12134_11_gram129_run0_eq : (box12134_11_gram128_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_11_gram129_run0 := by decide +kernel

private theorem box12134_11_gram129_run : box12134_11_gram128_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_11_gram129_run0 :=
  box12134_11_gram129_run0_eq

private def box12134_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram129_run0 0 0 3 10 (-156681946348811) false).map Grid.toRows)
private def box12134_11_gram129_left : Option (Grid 12) := box12134_11_gram129_leftRows.map Grid.ofRows
private theorem box12134_11_gram129_left_eq : splitChild? row12134Orientation.signs box12134_11_gram129_run0 0 0 3 10 (-156681946348811) false = box12134_11_gram129_left := by decide +kernel

private def box12134_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram129_run0 0 0 3 10 (-156681946348811) true).map Grid.toRows)
private def box12134_11_gram129_right : Option (Grid 12) := box12134_11_gram129_rightRows.map Grid.ofRows
private theorem box12134_11_gram129_right_eq : splitChild? row12134Orientation.signs box12134_11_gram129_run0 0 0 3 10 (-156681946348811) true = box12134_11_gram129_right := by decide +kernel

private def box12134_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram129_left.bind (run row12134Orientation.signs 8 0xb7a1b75151a95198b194a19475a391a3))).map Grid.toRows)
private def box12134_11_gram130_run0 : Option (Grid 12) := box12134_11_gram130_run0Rows.map Grid.ofRows
private theorem box12134_11_gram130_run0_eq : (box12134_11_gram129_left.bind (run row12134Orientation.signs 8 0xb7a1b75151a95198b194a19475a391a3)) = box12134_11_gram130_run0 := by decide +kernel

private theorem box12134_11_gram130_run : box12134_11_gram129_left.bind (run row12134Orientation.signs 8 0xb7a1b75151a95198b194a19475a391a3) = box12134_11_gram130_run0 :=
  box12134_11_gram130_run0_eq

def box12134_11_gram130 : Tree 12 := .close 8 0xb7a1b75151a95198b194a19475a391a3
private theorem box12134_11_gram130_checked : box12134_11_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram129_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram130_run (by decide +kernel)

private def box12134_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram129_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19490a391838173a073a0819031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3a093918370838173a0737081903187a391a3))).map Grid.toRows)
private def box12134_11_gram131_run0 : Option (Grid 12) := box12134_11_gram131_run0Rows.map Grid.ofRows
private theorem box12134_11_gram131_run0_eq : (box12134_11_gram129_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19490a391838173a073a0819031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3a093918370838173a0737081903187a391a3)) = box12134_11_gram131_run0 := by decide +kernel

private def box12134_11_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram131_run0.bind (run row12134Orientation.signs 10 0x974197317194917497839183817387a1a871a890))).map Grid.toRows)
private def box12134_11_gram131_run32 : Option (Grid 12) := box12134_11_gram131_run32Rows.map Grid.ofRows
private theorem box12134_11_gram131_run32_eq : (box12134_11_gram131_run0.bind (run row12134Orientation.signs 10 0x974197317194917497839183817387a1a871a890)) = box12134_11_gram131_run32 := by decide +kernel

private theorem box12134_11_gram131_run : box12134_11_gram129_right.bind (run row12134Orientation.signs 42 0x974197317194917497839183817387a1a871a890a19490a391838173a073a0819031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3a093918370838173a0737081903187a391a3) = box12134_11_gram131_run32 :=
  run_from_eq row12134Orientation.signs 32 10 0x974197317194917497839183817387a1a871a890a19490a391838173a073a0819031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3a093918370838173a0737081903187a391a3 box12134_11_gram131_run0_eq (box12134_11_gram131_run32_eq)

def box12134_11_gram131 : Tree 12 := .close 42 0x974197317194917497839183817387a1a871a890a19490a391838173a073a0819031a19487a3918370838173a871a89087a390a3a093a073a8719031a890a19490a3a093918370838173a0737081903187a391a3
private theorem box12134_11_gram131_checked : box12134_11_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram129_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram131_run (by decide +kernel)

def box12134_11_gram129 : Tree 12 := .split 2 0x97bab4a9 3 10 (-156681946348811) box12134_11_gram130 box12134_11_gram131
private theorem box12134_11_gram129_checked : box12134_11_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram128_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram129_run box12134_11_gram129_left_eq box12134_11_gram129_right_eq box12134_11_gram130_checked box12134_11_gram131_checked

private def box12134_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram128_right.bind (run row12134Orientation.signs 1 0x53a9))).map Grid.toRows)
private def box12134_11_gram132_run0 : Option (Grid 12) := box12134_11_gram132_run0Rows.map Grid.ofRows
private theorem box12134_11_gram132_run0_eq : (box12134_11_gram128_right.bind (run row12134Orientation.signs 1 0x53a9)) = box12134_11_gram132_run0 := by decide +kernel

private theorem box12134_11_gram132_run : box12134_11_gram128_right.bind (run row12134Orientation.signs 1 0x53a9) = box12134_11_gram132_run0 :=
  box12134_11_gram132_run0_eq

def box12134_11_gram132 : Tree 12 := .close 1 0x53a9
private theorem box12134_11_gram132_checked : box12134_11_gram132.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram128_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram132_run (by decide +kernel)

def box12134_11_gram128 : Tree 12 := .split 2 0xa3948193 9 10 (162539828117554) box12134_11_gram129 box12134_11_gram132
private theorem box12134_11_gram128_checked : box12134_11_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram127_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram128_run box12134_11_gram128_left_eq box12134_11_gram128_right_eq box12134_11_gram129_checked box12134_11_gram132_checked

private def box12134_11_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram127_right.bind (run row12134Orientation.signs 16 0x81a7a897819797a5a19475a381939583a95387539741973153a95398a39491a3))).map Grid.toRows)
private def box12134_11_gram133_run0 : Option (Grid 12) := box12134_11_gram133_run0Rows.map Grid.ofRows
private theorem box12134_11_gram133_run0_eq : (box12134_11_gram127_right.bind (run row12134Orientation.signs 16 0x81a7a897819797a5a19475a381939583a95387539741973153a95398a39491a3)) = box12134_11_gram133_run0 := by decide +kernel

private theorem box12134_11_gram133_run : box12134_11_gram127_right.bind (run row12134Orientation.signs 16 0x81a7a897819797a5a19475a381939583a95387539741973153a95398a39491a3) = box12134_11_gram133_run0 :=
  box12134_11_gram133_run0_eq

def box12134_11_gram133 : Tree 12 := .close 16 0x81a7a897819797a5a19475a381939583a95387539741973153a95398a39491a3
private theorem box12134_11_gram133_checked : box12134_11_gram133.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram127_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram133_run (by decide +kernel)

def box12134_11_gram127 : Tree 12 := .split 3 0x53a991a4a894 3 9 (162539828117554) box12134_11_gram128 box12134_11_gram133
private theorem box12134_11_gram127_checked : box12134_11_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram107_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram127_run box12134_11_gram127_left_eq box12134_11_gram127_right_eq box12134_11_gram128_checked box12134_11_gram133_checked

def box12134_11_gram107 : Tree 12 := .split 1 0xa173 9 10 (116858542213402) box12134_11_gram108 box12134_11_gram127
theorem box12134_11_gram107_checked : box12134_11_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram106_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram107_run box12134_11_gram107_left_eq box12134_11_gram107_right_eq box12134_11_gram108_checked box12134_11_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
