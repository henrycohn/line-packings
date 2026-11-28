module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box06.Bounds

/-! # Gram checks for row 12134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram100_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_6_gram101_run0 : Option (Grid 12) := box12134_6_gram101_run0Rows.map Grid.ofRows
private theorem box12134_6_gram101_run0_eq : (box12134_6_gram100_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_6_gram101_run0 := by decide +kernel

private theorem box12134_6_gram101_run : box12134_6_gram100_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_6_gram101_run0 :=
  box12134_6_gram101_run0_eq

private def box12134_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram101_run0 0 0 9 10 (113219021286510) false).map Grid.toRows)
private def box12134_6_gram101_left : Option (Grid 12) := box12134_6_gram101_leftRows.map Grid.ofRows
private theorem box12134_6_gram101_left_eq : splitChild? row12134Orientation.signs box12134_6_gram101_run0 0 0 9 10 (113219021286510) false = box12134_6_gram101_left := by decide +kernel

private def box12134_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram101_run0 0 0 9 10 (113219021286510) true).map Grid.toRows)
private def box12134_6_gram101_right : Option (Grid 12) := box12134_6_gram101_rightRows.map Grid.ofRows
private theorem box12134_6_gram101_right_eq : splitChild? row12134Orientation.signs box12134_6_gram101_run0 0 0 9 10 (113219021286510) true = box12134_6_gram101_right := by decide +kernel

private def box12134_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram101_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_6_gram102_run0 : Option (Grid 12) := box12134_6_gram102_run0Rows.map Grid.ofRows
private theorem box12134_6_gram102_run0_eq : (box12134_6_gram101_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_6_gram102_run0 := by decide +kernel

private theorem box12134_6_gram102_run : box12134_6_gram101_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_6_gram102_run0 :=
  box12134_6_gram102_run0_eq

private def box12134_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram102_run0 0 0 3 9 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram102_left : Option (Grid 12) := box12134_6_gram102_leftRows.map Grid.ofRows
private theorem box12134_6_gram102_left_eq : splitChild? row12134Orientation.signs box12134_6_gram102_run0 0 0 3 9 (159796477886776) false = box12134_6_gram102_left := by decide +kernel

private def box12134_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram102_run0 0 0 3 9 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram102_right : Option (Grid 12) := box12134_6_gram102_rightRows.map Grid.ofRows
private theorem box12134_6_gram102_right_eq : splitChild? row12134Orientation.signs box12134_6_gram102_run0 0 0 3 9 (159796477886776) true = box12134_6_gram102_right := by decide +kernel

private theorem box12134_6_gram103_run : box12134_6_gram102_left.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram102_left :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram102_left

private def box12134_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram102_left 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box12134_6_gram103_left : Option (Grid 12) := box12134_6_gram103_leftRows.map Grid.ofRows
private theorem box12134_6_gram103_left_eq : splitChild? row12134Orientation.signs box12134_6_gram102_left 0 0 3 10 (-159796477886777) false = box12134_6_gram103_left := by decide +kernel

private def box12134_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram102_left 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box12134_6_gram103_right : Option (Grid 12) := box12134_6_gram103_rightRows.map Grid.ofRows
private theorem box12134_6_gram103_right_eq : splitChild? row12134Orientation.signs box12134_6_gram102_left 0 0 3 10 (-159796477886777) true = box12134_6_gram103_right := by decide +kernel

private def box12134_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram103_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873))).map Grid.toRows)
private def box12134_6_gram104_run0 : Option (Grid 12) := box12134_6_gram104_run0Rows.map Grid.ofRows
private theorem box12134_6_gram104_run0_eq : (box12134_6_gram103_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873)) = box12134_6_gram104_run0 := by decide +kernel

private theorem box12134_6_gram104_run : box12134_6_gram103_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873) = box12134_6_gram104_run0 :=
  box12134_6_gram104_run0_eq

def box12134_6_gram104 : Tree 12 := .close 10 0x974171949783918381738743849343a787a3a873
private theorem box12134_6_gram104_checked : box12134_6_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram103_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram104_run (by decide +kernel)

private theorem box12134_6_gram105_run : box12134_6_gram103_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram103_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram103_right

private def box12134_6_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram103_right 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram105_left : Option (Grid 12) := box12134_6_gram105_leftRows.map Grid.ofRows
private theorem box12134_6_gram105_left_eq : splitChild? row12134Orientation.signs box12134_6_gram103_right 0 0 9 10 (66641564686244) false = box12134_6_gram105_left := by decide +kernel

private def box12134_6_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram103_right 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram105_right : Option (Grid 12) := box12134_6_gram105_rightRows.map Grid.ofRows
private theorem box12134_6_gram105_right_eq : splitChild? row12134Orientation.signs box12134_6_gram103_right 0 0 9 10 (66641564686244) true = box12134_6_gram105_right := by decide +kernel

private def box12134_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram105_left.bind (run row12134Orientation.signs 11 0xb4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_6_gram106_run0 : Option (Grid 12) := box12134_6_gram106_run0Rows.map Grid.ofRows
private theorem box12134_6_gram106_run0_eq : (box12134_6_gram105_left.bind (run row12134Orientation.signs 11 0xb4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4)) = box12134_6_gram106_run0 := by decide +kernel

private theorem box12134_6_gram106_run : box12134_6_gram105_left.bind (run row12134Orientation.signs 11 0xb4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4) = box12134_6_gram106_run0 :=
  box12134_6_gram106_run0_eq

private def box12134_6_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram106_run0 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram106_left : Option (Grid 12) := box12134_6_gram106_leftRows.map Grid.ofRows
private theorem box12134_6_gram106_left_eq : splitChild? row12134Orientation.signs box12134_6_gram106_run0 0 0 3 9 (136507749586643) false = box12134_6_gram106_left := by decide +kernel

private def box12134_6_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram106_run0 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram106_right : Option (Grid 12) := box12134_6_gram106_rightRows.map Grid.ofRows
private theorem box12134_6_gram106_right_eq : splitChild? row12134Orientation.signs box12134_6_gram106_run0 0 0 3 9 (136507749586643) true = box12134_6_gram106_right := by decide +kernel

private def box12134_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram106_left.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a987a3a89384938193))).map Grid.toRows)
private def box12134_6_gram107_run0 : Option (Grid 12) := box12134_6_gram107_run0Rows.map Grid.ofRows
private theorem box12134_6_gram107_run0_eq : (box12134_6_gram106_left.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a987a3a89384938193)) = box12134_6_gram107_run0 := by decide +kernel

private theorem box12134_6_gram107_run : box12134_6_gram106_left.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a987a3a89384938193) = box12134_6_gram107_run0 :=
  box12134_6_gram107_run0_eq

def box12134_6_gram107 : Tree 12 := .close 10 0x3194917497a39783874143a987a3a89384938193
private theorem box12134_6_gram107_checked : box12134_6_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram106_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram107_run (by decide +kernel)

private def box12134_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram106_right.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a9a9b487a3a89384938193))).map Grid.toRows)
private def box12134_6_gram108_run0 : Option (Grid 12) := box12134_6_gram108_run0Rows.map Grid.ofRows
private theorem box12134_6_gram108_run0_eq : (box12134_6_gram106_right.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a9a9b487a3a89384938193)) = box12134_6_gram108_run0 := by decide +kernel

private theorem box12134_6_gram108_run : box12134_6_gram106_right.bind (run row12134Orientation.signs 11 0x3194917497a39783874143a9a9b487a3a89384938193) = box12134_6_gram108_run0 :=
  box12134_6_gram108_run0_eq

def box12134_6_gram108 : Tree 12 := .close 11 0x3194917497a39783874143a9a9b487a3a89384938193
private theorem box12134_6_gram108_checked : box12134_6_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram106_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram108_run (by decide +kernel)

def box12134_6_gram106 : Tree 12 := .split 11 0xb4a943a9a9b4b4a9a9b4b4a9a9b4b4a9a9b4b4a997a4 3 9 (136507749586643) box12134_6_gram107 box12134_6_gram108
private theorem box12134_6_gram106_checked : box12134_6_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram105_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram106_run box12134_6_gram106_left_eq box12134_6_gram106_right_eq box12134_6_gram107_checked box12134_6_gram108_checked

private def box12134_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram105_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_6_gram109_run0 : Option (Grid 12) := box12134_6_gram109_run0Rows.map Grid.ofRows
private theorem box12134_6_gram109_run0_eq : (box12134_6_gram105_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_6_gram109_run0 := by decide +kernel

private theorem box12134_6_gram109_run : box12134_6_gram105_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_6_gram109_run0 :=
  box12134_6_gram109_run0_eq

private def box12134_6_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram109_run0 0 0 3 9 (136507749586643) false).map Grid.toRows)
private def box12134_6_gram109_left : Option (Grid 12) := box12134_6_gram109_leftRows.map Grid.ofRows
private theorem box12134_6_gram109_left_eq : splitChild? row12134Orientation.signs box12134_6_gram109_run0 0 0 3 9 (136507749586643) false = box12134_6_gram109_left := by decide +kernel

private def box12134_6_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram109_run0 0 0 3 9 (136507749586643) true).map Grid.toRows)
private def box12134_6_gram109_right : Option (Grid 12) := box12134_6_gram109_rightRows.map Grid.ofRows
private theorem box12134_6_gram109_right_eq : splitChild? row12134Orientation.signs box12134_6_gram109_run0 0 0 3 9 (136507749586643) true = box12134_6_gram109_right := by decide +kernel

private def box12134_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram109_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_6_gram110_run0 : Option (Grid 12) := box12134_6_gram110_run0Rows.map Grid.ofRows
private theorem box12134_6_gram110_run0_eq : (box12134_6_gram109_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_6_gram110_run0 := by decide +kernel

private theorem box12134_6_gram110_run : box12134_6_gram109_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_6_gram110_run0 :=
  box12134_6_gram110_run0_eq

private def box12134_6_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram110_run0 0 0 3 10 (-136507749586644) false).map Grid.toRows)
private def box12134_6_gram110_left : Option (Grid 12) := box12134_6_gram110_leftRows.map Grid.ofRows
private theorem box12134_6_gram110_left_eq : splitChild? row12134Orientation.signs box12134_6_gram110_run0 0 0 3 10 (-136507749586644) false = box12134_6_gram110_left := by decide +kernel

private def box12134_6_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram110_run0 0 0 3 10 (-136507749586644) true).map Grid.toRows)
private def box12134_6_gram110_right : Option (Grid 12) := box12134_6_gram110_rightRows.map Grid.ofRows
private theorem box12134_6_gram110_right_eq : splitChild? row12134Orientation.signs box12134_6_gram110_run0 0 0 3 10 (-136507749586644) true = box12134_6_gram110_right := by decide +kernel

private def box12134_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram110_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893))).map Grid.toRows)
private def box12134_6_gram111_run0 : Option (Grid 12) := box12134_6_gram111_run0Rows.map Grid.ofRows
private theorem box12134_6_gram111_run0_eq : (box12134_6_gram110_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893)) = box12134_6_gram111_run0 := by decide +kernel

private theorem box12134_6_gram111_run : box12134_6_gram110_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893) = box12134_6_gram111_run0 :=
  box12134_6_gram111_run0_eq

def box12134_6_gram111 : Tree 12 := .close 10 0x874171948174849397839183817343a787a3a893
private theorem box12134_6_gram111_checked : box12134_6_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram110_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram111_run (by decide +kernel)

private def box12134_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram110_right.bind (run row12134Orientation.signs 12 0x917497a39783874197bab794849397839183817387a3a893))).map Grid.toRows)
private def box12134_6_gram112_run0 : Option (Grid 12) := box12134_6_gram112_run0Rows.map Grid.ofRows
private theorem box12134_6_gram112_run0_eq : (box12134_6_gram110_right.bind (run row12134Orientation.signs 12 0x917497a39783874197bab794849397839183817387a3a893)) = box12134_6_gram112_run0 := by decide +kernel

private theorem box12134_6_gram112_run : box12134_6_gram110_right.bind (run row12134Orientation.signs 12 0x917497a39783874197bab794849397839183817387a3a893) = box12134_6_gram112_run0 :=
  box12134_6_gram112_run0_eq

def box12134_6_gram112 : Tree 12 := .close 12 0x917497a39783874197bab794849397839183817387a3a893
private theorem box12134_6_gram112_checked : box12134_6_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram110_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram112_run (by decide +kernel)

def box12134_6_gram110 : Tree 12 := .split 1 0x8193 3 10 (-136507749586644) box12134_6_gram111 box12134_6_gram112
private theorem box12134_6_gram110_checked : box12134_6_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram109_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram110_run box12134_6_gram110_left_eq box12134_6_gram110_right_eq box12134_6_gram111_checked box12134_6_gram112_checked

private def box12134_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram109_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_6_gram113_run0 : Option (Grid 12) := box12134_6_gram113_run0Rows.map Grid.ofRows
private theorem box12134_6_gram113_run0_eq : (box12134_6_gram109_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_6_gram113_run0 := by decide +kernel

private theorem box12134_6_gram113_run : box12134_6_gram109_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_6_gram113_run0 :=
  box12134_6_gram113_run0_eq

private def box12134_6_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram113_run0 0 0 3 10 (-136507749586644) false).map Grid.toRows)
private def box12134_6_gram113_left : Option (Grid 12) := box12134_6_gram113_leftRows.map Grid.ofRows
private theorem box12134_6_gram113_left_eq : splitChild? row12134Orientation.signs box12134_6_gram113_run0 0 0 3 10 (-136507749586644) false = box12134_6_gram113_left := by decide +kernel

private def box12134_6_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram113_run0 0 0 3 10 (-136507749586644) true).map Grid.toRows)
private def box12134_6_gram113_right : Option (Grid 12) := box12134_6_gram113_rightRows.map Grid.ofRows
private theorem box12134_6_gram113_right_eq : splitChild? row12134Orientation.signs box12134_6_gram113_run0 0 0 3 10 (-136507749586644) true = box12134_6_gram113_right := by decide +kernel

private def box12134_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram113_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893))).map Grid.toRows)
private def box12134_6_gram114_run0 : Option (Grid 12) := box12134_6_gram114_run0Rows.map Grid.ofRows
private theorem box12134_6_gram114_run0_eq : (box12134_6_gram113_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893)) = box12134_6_gram114_run0 := by decide +kernel

private theorem box12134_6_gram114_run : box12134_6_gram113_left.bind (run row12134Orientation.signs 7 0x817484938173847143a787a3a893) = box12134_6_gram114_run0 :=
  box12134_6_gram114_run0_eq

def box12134_6_gram114 : Tree 12 := .close 7 0x817484938173847143a787a3a893
private theorem box12134_6_gram114_checked : box12134_6_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram113_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram114_run (by decide +kernel)

private def box12134_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram113_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_6_gram115_run0 : Option (Grid 12) := box12134_6_gram115_run0Rows.map Grid.ofRows
private theorem box12134_6_gram115_run0_eq : (box12134_6_gram113_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_6_gram115_run0 := by decide +kernel

private theorem box12134_6_gram115_run : box12134_6_gram113_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_6_gram115_run0 :=
  box12134_6_gram115_run0_eq

def box12134_6_gram115 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_6_gram115_checked : box12134_6_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram113_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram115_run (by decide +kernel)

def box12134_6_gram113 : Tree 12 := .split 1 0x8193 3 10 (-136507749586644) box12134_6_gram114 box12134_6_gram115
private theorem box12134_6_gram113_checked : box12134_6_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram109_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram113_run box12134_6_gram113_left_eq box12134_6_gram113_right_eq box12134_6_gram114_checked box12134_6_gram115_checked

def box12134_6_gram109 : Tree 12 := .split 1 0xb4a9 3 9 (136507749586643) box12134_6_gram110 box12134_6_gram113
private theorem box12134_6_gram109_checked : box12134_6_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram105_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram109_run box12134_6_gram109_left_eq box12134_6_gram109_right_eq box12134_6_gram110_checked box12134_6_gram113_checked

def box12134_6_gram105 : Tree 12 := .split 0 0x0 9 10 (66641564686244) box12134_6_gram106 box12134_6_gram109
private theorem box12134_6_gram105_checked : box12134_6_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram103_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram105_run box12134_6_gram105_left_eq box12134_6_gram105_right_eq box12134_6_gram106_checked box12134_6_gram109_checked

def box12134_6_gram103 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box12134_6_gram104 box12134_6_gram105
private theorem box12134_6_gram103_checked : box12134_6_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram102_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram103_run box12134_6_gram103_left_eq box12134_6_gram103_right_eq box12134_6_gram104_checked box12134_6_gram105_checked

private theorem box12134_6_gram116_run : box12134_6_gram102_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram102_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram102_right

private def box12134_6_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram102_right 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box12134_6_gram116_left : Option (Grid 12) := box12134_6_gram116_leftRows.map Grid.ofRows
private theorem box12134_6_gram116_left_eq : splitChild? row12134Orientation.signs box12134_6_gram102_right 0 0 3 10 (-159796477886777) false = box12134_6_gram116_left := by decide +kernel

private def box12134_6_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram102_right 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box12134_6_gram116_right : Option (Grid 12) := box12134_6_gram116_rightRows.map Grid.ofRows
private theorem box12134_6_gram116_right_eq : splitChild? row12134Orientation.signs box12134_6_gram102_right 0 0 3 10 (-159796477886777) true = box12134_6_gram116_right := by decide +kernel

private def box12134_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram116_left.bind (run row12134Orientation.signs 11 0x319881949183814384718193817343a787a391a3a873))).map Grid.toRows)
private def box12134_6_gram117_run0 : Option (Grid 12) := box12134_6_gram117_run0Rows.map Grid.ofRows
private theorem box12134_6_gram117_run0_eq : (box12134_6_gram116_left.bind (run row12134Orientation.signs 11 0x319881949183814384718193817343a787a391a3a873)) = box12134_6_gram117_run0 := by decide +kernel

private theorem box12134_6_gram117_run : box12134_6_gram116_left.bind (run row12134Orientation.signs 11 0x319881949183814384718193817343a787a391a3a873) = box12134_6_gram117_run0 :=
  box12134_6_gram117_run0_eq

def box12134_6_gram117 : Tree 12 := .close 11 0x319881949183814384718193817343a787a391a3a873
private theorem box12134_6_gram117_checked : box12134_6_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram116_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram117_run (by decide +kernel)

private theorem box12134_6_gram118_run : box12134_6_gram116_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram116_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram116_right

private def box12134_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram116_right 0 0 9 10 (66641564686244) false).map Grid.toRows)
private def box12134_6_gram118_left : Option (Grid 12) := box12134_6_gram118_leftRows.map Grid.ofRows
private theorem box12134_6_gram118_left_eq : splitChild? row12134Orientation.signs box12134_6_gram116_right 0 0 9 10 (66641564686244) false = box12134_6_gram118_left := by decide +kernel

private def box12134_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram116_right 0 0 9 10 (66641564686244) true).map Grid.toRows)
private def box12134_6_gram118_right : Option (Grid 12) := box12134_6_gram118_rightRows.map Grid.ofRows
private theorem box12134_6_gram118_right_eq : splitChild? row12134Orientation.signs box12134_6_gram116_right 0 0 9 10 (66641564686244) true = box12134_6_gram118_right := by decide +kernel

private def box12134_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram118_left.bind (run row12134Orientation.signs 6 0xb4a9a9b491a3b4a9a9b4b4a9))).map Grid.toRows)
private def box12134_6_gram119_run0 : Option (Grid 12) := box12134_6_gram119_run0Rows.map Grid.ofRows
private theorem box12134_6_gram119_run0_eq : (box12134_6_gram118_left.bind (run row12134Orientation.signs 6 0xb4a9a9b491a3b4a9a9b4b4a9)) = box12134_6_gram119_run0 := by decide +kernel

private theorem box12134_6_gram119_run : box12134_6_gram118_left.bind (run row12134Orientation.signs 6 0xb4a9a9b491a3b4a9a9b4b4a9) = box12134_6_gram119_run0 :=
  box12134_6_gram119_run0_eq

private def box12134_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram119_run0 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box12134_6_gram119_left : Option (Grid 12) := box12134_6_gram119_leftRows.map Grid.ofRows
private theorem box12134_6_gram119_left_eq : splitChild? row12134Orientation.signs box12134_6_gram119_run0 0 0 3 9 (183085206186909) false = box12134_6_gram119_left := by decide +kernel

private def box12134_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram119_run0 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box12134_6_gram119_right : Option (Grid 12) := box12134_6_gram119_rightRows.map Grid.ofRows
private theorem box12134_6_gram119_right_eq : splitChild? row12134Orientation.signs box12134_6_gram119_run0 0 0 3 9 (183085206186909) true = box12134_6_gram119_right := by decide +kernel

private def box12134_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram119_left.bind (run row12134Orientation.signs 10 0xa073a04370437081403143a94398847187a38193))).map Grid.toRows)
private def box12134_6_gram120_run0 : Option (Grid 12) := box12134_6_gram120_run0Rows.map Grid.ofRows
private theorem box12134_6_gram120_run0_eq : (box12134_6_gram119_left.bind (run row12134Orientation.signs 10 0xa073a04370437081403143a94398847187a38193)) = box12134_6_gram120_run0 := by decide +kernel

private theorem box12134_6_gram120_run : box12134_6_gram119_left.bind (run row12134Orientation.signs 10 0xa073a04370437081403143a94398847187a38193) = box12134_6_gram120_run0 :=
  box12134_6_gram120_run0_eq

def box12134_6_gram120 : Tree 12 := .close 10 0xa073a04370437081403143a94398847187a38193
private theorem box12134_6_gram120_checked : box12134_6_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram119_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram120_run (by decide +kernel)

private def box12134_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram119_right.bind (run row12134Orientation.signs 13 0x91a7a197a194917491a3978397418731a9b487a3819397839183))).map Grid.toRows)
private def box12134_6_gram121_run0 : Option (Grid 12) := box12134_6_gram121_run0Rows.map Grid.ofRows
private theorem box12134_6_gram121_run0_eq : (box12134_6_gram119_right.bind (run row12134Orientation.signs 13 0x91a7a197a194917491a3978397418731a9b487a3819397839183)) = box12134_6_gram121_run0 := by decide +kernel

private theorem box12134_6_gram121_run : box12134_6_gram119_right.bind (run row12134Orientation.signs 13 0x91a7a197a194917491a3978397418731a9b487a3819397839183) = box12134_6_gram121_run0 :=
  box12134_6_gram121_run0_eq

def box12134_6_gram121 : Tree 12 := .close 13 0x91a7a197a194917491a3978397418731a9b487a3819397839183
private theorem box12134_6_gram121_checked : box12134_6_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram119_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram121_run (by decide +kernel)

def box12134_6_gram119 : Tree 12 := .split 6 0xb4a9a9b491a3b4a9a9b4b4a9 3 9 (183085206186909) box12134_6_gram120 box12134_6_gram121
private theorem box12134_6_gram119_checked : box12134_6_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram118_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram119_run box12134_6_gram119_left_eq box12134_6_gram119_right_eq box12134_6_gram120_checked box12134_6_gram121_checked

private def box12134_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram118_right.bind (run row12134Orientation.signs 3 0x84b9b4a991a3))).map Grid.toRows)
private def box12134_6_gram122_run0 : Option (Grid 12) := box12134_6_gram122_run0Rows.map Grid.ofRows
private theorem box12134_6_gram122_run0_eq : (box12134_6_gram118_right.bind (run row12134Orientation.signs 3 0x84b9b4a991a3)) = box12134_6_gram122_run0 := by decide +kernel

private theorem box12134_6_gram122_run : box12134_6_gram118_right.bind (run row12134Orientation.signs 3 0x84b9b4a991a3) = box12134_6_gram122_run0 :=
  box12134_6_gram122_run0_eq

private def box12134_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram122_run0 0 0 3 9 (183085206186909) false).map Grid.toRows)
private def box12134_6_gram122_left : Option (Grid 12) := box12134_6_gram122_leftRows.map Grid.ofRows
private theorem box12134_6_gram122_left_eq : splitChild? row12134Orientation.signs box12134_6_gram122_run0 0 0 3 9 (183085206186909) false = box12134_6_gram122_left := by decide +kernel

private def box12134_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram122_run0 0 0 3 9 (183085206186909) true).map Grid.toRows)
private def box12134_6_gram122_right : Option (Grid 12) := box12134_6_gram122_rightRows.map Grid.ofRows
private theorem box12134_6_gram122_right_eq : splitChild? row12134Orientation.signs box12134_6_gram122_run0 0 0 3 9 (183085206186909) true = box12134_6_gram122_right := by decide +kernel

private def box12134_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram122_left.bind (run row12134Orientation.signs 16 0x4310439840a38493403143988493a073708184718731439887a3a89384938193))).map Grid.toRows)
private def box12134_6_gram123_run0 : Option (Grid 12) := box12134_6_gram123_run0Rows.map Grid.ofRows
private theorem box12134_6_gram123_run0_eq : (box12134_6_gram122_left.bind (run row12134Orientation.signs 16 0x4310439840a38493403143988493a073708184718731439887a3a89384938193)) = box12134_6_gram123_run0 := by decide +kernel

private theorem box12134_6_gram123_run : box12134_6_gram122_left.bind (run row12134Orientation.signs 16 0x4310439840a38493403143988493a073708184718731439887a3a89384938193) = box12134_6_gram123_run0 :=
  box12134_6_gram123_run0_eq

def box12134_6_gram123 : Tree 12 := .close 16 0x4310439840a38493403143988493a073708184718731439887a3a89384938193
private theorem box12134_6_gram123_checked : box12134_6_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram122_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram123_run (by decide +kernel)

private def box12134_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram122_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a3a073708184714031439887a3a89381939183))).map Grid.toRows)
private def box12134_6_gram124_run0 : Option (Grid 12) := box12134_6_gram124_run0Rows.map Grid.ofRows
private theorem box12134_6_gram124_run0_eq : (box12134_6_gram122_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a3a073708184714031439887a3a89381939183)) = box12134_6_gram124_run0 := by decide +kernel

private theorem box12134_6_gram124_run : box12134_6_gram122_right.bind (run row12134Orientation.signs 14 0x43104398409890a490a3a073708184714031439887a3a89381939183) = box12134_6_gram124_run0 :=
  box12134_6_gram124_run0_eq

def box12134_6_gram124 : Tree 12 := .close 14 0x43104398409890a490a3a073708184714031439887a3a89381939183
private theorem box12134_6_gram124_checked : box12134_6_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram122_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram124_run (by decide +kernel)

def box12134_6_gram122 : Tree 12 := .split 3 0x84b9b4a991a3 3 9 (183085206186909) box12134_6_gram123 box12134_6_gram124
private theorem box12134_6_gram122_checked : box12134_6_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram118_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram122_run box12134_6_gram122_left_eq box12134_6_gram122_right_eq box12134_6_gram123_checked box12134_6_gram124_checked

def box12134_6_gram118 : Tree 12 := .split 0 0x0 9 10 (66641564686244) box12134_6_gram119 box12134_6_gram122
private theorem box12134_6_gram118_checked : box12134_6_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram116_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram118_run box12134_6_gram118_left_eq box12134_6_gram118_right_eq box12134_6_gram119_checked box12134_6_gram122_checked

def box12134_6_gram116 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box12134_6_gram117 box12134_6_gram118
private theorem box12134_6_gram116_checked : box12134_6_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram116_run box12134_6_gram116_left_eq box12134_6_gram116_right_eq box12134_6_gram117_checked box12134_6_gram118_checked

def box12134_6_gram102 : Tree 12 := .split 1 0x97a4 3 9 (159796477886776) box12134_6_gram103 box12134_6_gram116
private theorem box12134_6_gram102_checked : box12134_6_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram101_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram102_run box12134_6_gram102_left_eq box12134_6_gram102_right_eq box12134_6_gram103_checked box12134_6_gram116_checked

private def box12134_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram101_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894))).map Grid.toRows)
private def box12134_6_gram125_run0 : Option (Grid 12) := box12134_6_gram125_run0Rows.map Grid.ofRows
private theorem box12134_6_gram125_run0_eq : (box12134_6_gram101_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894)) = box12134_6_gram125_run0 := by decide +kernel

private theorem box12134_6_gram125_run : box12134_6_gram101_right.bind (run row12134Orientation.signs 3 0x95ba91a4a894) = box12134_6_gram125_run0 :=
  box12134_6_gram125_run0_eq

private def box12134_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram125_run0 0 0 3 9 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram125_left : Option (Grid 12) := box12134_6_gram125_leftRows.map Grid.ofRows
private theorem box12134_6_gram125_left_eq : splitChild? row12134Orientation.signs box12134_6_gram125_run0 0 0 3 9 (159796477886776) false = box12134_6_gram125_left := by decide +kernel

private def box12134_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram125_run0 0 0 3 9 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram125_right : Option (Grid 12) := box12134_6_gram125_rightRows.map Grid.ofRows
private theorem box12134_6_gram125_right_eq : splitChild? row12134Orientation.signs box12134_6_gram125_run0 0 0 3 9 (159796477886776) true = box12134_6_gram125_right := by decide +kernel

private def box12134_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram125_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_6_gram126_run0 : Option (Grid 12) := box12134_6_gram126_run0Rows.map Grid.ofRows
private theorem box12134_6_gram126_run0_eq : (box12134_6_gram125_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_6_gram126_run0 := by decide +kernel

private theorem box12134_6_gram126_run : box12134_6_gram125_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_6_gram126_run0 :=
  box12134_6_gram126_run0_eq

private def box12134_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram126_run0 0 0 9 10 (159796477886776) false).map Grid.toRows)
private def box12134_6_gram126_left : Option (Grid 12) := box12134_6_gram126_leftRows.map Grid.ofRows
private theorem box12134_6_gram126_left_eq : splitChild? row12134Orientation.signs box12134_6_gram126_run0 0 0 9 10 (159796477886776) false = box12134_6_gram126_left := by decide +kernel

private def box12134_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram126_run0 0 0 9 10 (159796477886776) true).map Grid.toRows)
private def box12134_6_gram126_right : Option (Grid 12) := box12134_6_gram126_rightRows.map Grid.ofRows
private theorem box12134_6_gram126_right_eq : splitChild? row12134Orientation.signs box12134_6_gram126_run0 0 0 9 10 (159796477886776) true = box12134_6_gram126_right := by decide +kernel

private def box12134_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram126_left.bind (run row12134Orientation.signs 2 0x97bab4a9))).map Grid.toRows)
private def box12134_6_gram127_run0 : Option (Grid 12) := box12134_6_gram127_run0Rows.map Grid.ofRows
private theorem box12134_6_gram127_run0_eq : (box12134_6_gram126_left.bind (run row12134Orientation.signs 2 0x97bab4a9)) = box12134_6_gram127_run0 := by decide +kernel

private theorem box12134_6_gram127_run : box12134_6_gram126_left.bind (run row12134Orientation.signs 2 0x97bab4a9) = box12134_6_gram127_run0 :=
  box12134_6_gram127_run0_eq

private def box12134_6_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram127_run0 0 0 3 10 (-158669109532060) false).map Grid.toRows)
private def box12134_6_gram127_left : Option (Grid 12) := box12134_6_gram127_leftRows.map Grid.ofRows
private theorem box12134_6_gram127_left_eq : splitChild? row12134Orientation.signs box12134_6_gram127_run0 0 0 3 10 (-158669109532060) false = box12134_6_gram127_left := by decide +kernel

private def box12134_6_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram127_run0 0 0 3 10 (-158669109532060) true).map Grid.toRows)
private def box12134_6_gram127_right : Option (Grid 12) := box12134_6_gram127_rightRows.map Grid.ofRows
private theorem box12134_6_gram127_right_eq : splitChild? row12134Orientation.signs box12134_6_gram127_run0 0 0 3 10 (-158669109532060) true = box12134_6_gram127_right := by decide +kernel

private def box12134_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram127_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3))).map Grid.toRows)
private def box12134_6_gram128_run0 : Option (Grid 12) := box12134_6_gram128_run0Rows.map Grid.ofRows
private theorem box12134_6_gram128_run0_eq : (box12134_6_gram127_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3)) = box12134_6_gram128_run0 := by decide +kernel

private theorem box12134_6_gram128_run : box12134_6_gram127_left.bind (run row12134Orientation.signs 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3) = box12134_6_gram128_run0 :=
  box12134_6_gram128_run0_eq

def box12134_6_gram128 : Tree 12 := .close 10 0x75a375b1b7a153a9b1a951a95198b194a19491a3
private theorem box12134_6_gram128_checked : box12134_6_gram128.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram127_left = true :=
  Tree.checkToFrom_close_eq box12134_6_gram128_run (by decide +kernel)

private def box12134_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram127_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19487a391838173a8719031a89087a390a3a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3))).map Grid.toRows)
private def box12134_6_gram129_run0 : Option (Grid 12) := box12134_6_gram129_run0Rows.map Grid.ofRows
private theorem box12134_6_gram129_run0_eq : (box12134_6_gram127_right.bind (run row12134Orientation.signs 32 0x974197317194917497839183817387a1a871a890a19487a391838173a8719031a89087a390a3a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3)) = box12134_6_gram129_run0 := by decide +kernel

private def box12134_6_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram129_run0.bind (run row12134Orientation.signs 10 0x974197317194917497839183817387a1a871a890))).map Grid.toRows)
private def box12134_6_gram129_run32 : Option (Grid 12) := box12134_6_gram129_run32Rows.map Grid.ofRows
private theorem box12134_6_gram129_run32_eq : (box12134_6_gram129_run0.bind (run row12134Orientation.signs 10 0x974197317194917497839183817387a1a871a890)) = box12134_6_gram129_run32 := by decide +kernel

private theorem box12134_6_gram129_run : box12134_6_gram127_right.bind (run row12134Orientation.signs 42 0x974197317194917497839183817387a1a871a890a19487a391838173a8719031a89087a390a3a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3) = box12134_6_gram129_run32 :=
  run_from_eq row12134Orientation.signs 32 10 0x974197317194917497839183817387a1a871a890a19487a391838173a8719031a89087a390a3a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3 box12134_6_gram129_run0_eq (box12134_6_gram129_run32_eq)

def box12134_6_gram129 : Tree 12 := .close 42 0x974197317194917497839183817387a1a871a890a19487a391838173a8719031a89087a390a3a073a871a19487a3918370838173a89087a390a3a093a0739031a89090a3a093918370838173a0737081903187a3
private theorem box12134_6_gram129_checked : box12134_6_gram129.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram127_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram129_run (by decide +kernel)

def box12134_6_gram127 : Tree 12 := .split 2 0x97bab4a9 3 10 (-158669109532060) box12134_6_gram128 box12134_6_gram129
private theorem box12134_6_gram127_checked : box12134_6_gram127.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram126_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram127_run box12134_6_gram127_left_eq box12134_6_gram127_right_eq box12134_6_gram128_checked box12134_6_gram129_checked

private def box12134_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram126_right.bind (run row12134Orientation.signs 15 0x987397538753879175919741973197ba95ba53a951a9519891a4a19491a3))).map Grid.toRows)
private def box12134_6_gram130_run0 : Option (Grid 12) := box12134_6_gram130_run0Rows.map Grid.ofRows
private theorem box12134_6_gram130_run0_eq : (box12134_6_gram126_right.bind (run row12134Orientation.signs 15 0x987397538753879175919741973197ba95ba53a951a9519891a4a19491a3)) = box12134_6_gram130_run0 := by decide +kernel

private theorem box12134_6_gram130_run : box12134_6_gram126_right.bind (run row12134Orientation.signs 15 0x987397538753879175919741973197ba95ba53a951a9519891a4a19491a3) = box12134_6_gram130_run0 :=
  box12134_6_gram130_run0_eq

def box12134_6_gram130 : Tree 12 := .close 15 0x987397538753879175919741973197ba95ba53a951a9519891a4a19491a3
private theorem box12134_6_gram130_checked : box12134_6_gram130.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram126_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram130_run (by decide +kernel)

def box12134_6_gram126 : Tree 12 := .split 1 0x8193 9 10 (159796477886776) box12134_6_gram127 box12134_6_gram130
private theorem box12134_6_gram126_checked : box12134_6_gram126.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram125_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram126_run box12134_6_gram126_left_eq box12134_6_gram126_right_eq box12134_6_gram127_checked box12134_6_gram130_checked

private def box12134_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram125_right.bind (run row12134Orientation.signs 21 0x73a5a37575a375a175a9a39551a4a1945193958351839741a931973153a95398a19491a38193a9839183))).map Grid.toRows)
private def box12134_6_gram131_run0 : Option (Grid 12) := box12134_6_gram131_run0Rows.map Grid.ofRows
private theorem box12134_6_gram131_run0_eq : (box12134_6_gram125_right.bind (run row12134Orientation.signs 21 0x73a5a37575a375a175a9a39551a4a1945193958351839741a931973153a95398a19491a38193a9839183)) = box12134_6_gram131_run0 := by decide +kernel

private theorem box12134_6_gram131_run : box12134_6_gram125_right.bind (run row12134Orientation.signs 21 0x73a5a37575a375a175a9a39551a4a1945193958351839741a931973153a95398a19491a38193a9839183) = box12134_6_gram131_run0 :=
  box12134_6_gram131_run0_eq

def box12134_6_gram131 : Tree 12 := .close 21 0x73a5a37575a375a175a9a39551a4a1945193958351839741a931973153a95398a19491a38193a9839183
private theorem box12134_6_gram131_checked : box12134_6_gram131.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram125_right = true :=
  Tree.checkToFrom_close_eq box12134_6_gram131_run (by decide +kernel)

def box12134_6_gram125 : Tree 12 := .split 3 0x95ba91a4a894 3 9 (159796477886776) box12134_6_gram126 box12134_6_gram131
private theorem box12134_6_gram125_checked : box12134_6_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box12134_6_gram125_run box12134_6_gram125_left_eq box12134_6_gram125_right_eq box12134_6_gram126_checked box12134_6_gram131_checked

def box12134_6_gram101 : Tree 12 := .split 1 0x43a7 9 10 (113219021286510) box12134_6_gram102 box12134_6_gram125
theorem box12134_6_gram101_checked : box12134_6_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_6_gram100_left = true :=
  Tree.checkToFrom_split_eq box12134_6_gram101_run box12134_6_gram101_left_eq box12134_6_gram101_right_eq box12134_6_gram102_checked box12134_6_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
