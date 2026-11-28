module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

/-! # Gram checks for row 12134 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram94_left.bind (run row12134Orientation.signs 1 0x43a7))).map Grid.toRows)
private def box12134_4_gram95_run0 : Option (Grid 12) := box12134_4_gram95_run0Rows.map Grid.ofRows
private theorem box12134_4_gram95_run0_eq : (box12134_4_gram94_left.bind (run row12134Orientation.signs 1 0x43a7)) = box12134_4_gram95_run0 := by decide +kernel

private theorem box12134_4_gram95_run : box12134_4_gram94_left.bind (run row12134Orientation.signs 1 0x43a7) = box12134_4_gram95_run0 :=
  box12134_4_gram95_run0_eq

private def box12134_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram95_run0 0 0 9 10 (111770001300543) false).map Grid.toRows)
private def box12134_4_gram95_left : Option (Grid 12) := box12134_4_gram95_leftRows.map Grid.ofRows
private theorem box12134_4_gram95_left_eq : splitChild? row12134Orientation.signs box12134_4_gram95_run0 0 0 9 10 (111770001300543) false = box12134_4_gram95_left := by decide +kernel

private def box12134_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram95_run0 0 0 9 10 (111770001300543) true).map Grid.toRows)
private def box12134_4_gram95_right : Option (Grid 12) := box12134_4_gram95_rightRows.map Grid.ofRows
private theorem box12134_4_gram95_right_eq : splitChild? row12134Orientation.signs box12134_4_gram95_run0 0 0 9 10 (111770001300543) true = box12134_4_gram95_right := by decide +kernel

private def box12134_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram95_left.bind (run row12134Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box12134_4_gram96_run0 : Option (Grid 12) := box12134_4_gram96_run0Rows.map Grid.ofRows
private theorem box12134_4_gram96_run0_eq : (box12134_4_gram95_left.bind (run row12134Orientation.signs 1 0x97a4)) = box12134_4_gram96_run0 := by decide +kernel

private theorem box12134_4_gram96_run : box12134_4_gram95_left.bind (run row12134Orientation.signs 1 0x97a4) = box12134_4_gram96_run0 :=
  box12134_4_gram96_run0_eq

private def box12134_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram96_run0 0 0 3 9 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram96_left : Option (Grid 12) := box12134_4_gram96_leftRows.map Grid.ofRows
private theorem box12134_4_gram96_left_eq : splitChild? row12134Orientation.signs box12134_4_gram96_run0 0 0 3 9 (158702531986860) false = box12134_4_gram96_left := by decide +kernel

private def box12134_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram96_run0 0 0 3 9 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram96_right : Option (Grid 12) := box12134_4_gram96_rightRows.map Grid.ofRows
private theorem box12134_4_gram96_right_eq : splitChild? row12134Orientation.signs box12134_4_gram96_run0 0 0 3 9 (158702531986860) true = box12134_4_gram96_right := by decide +kernel

private theorem box12134_4_gram97_run : box12134_4_gram96_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram96_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram96_left

private def box12134_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram96_left 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box12134_4_gram97_left : Option (Grid 12) := box12134_4_gram97_leftRows.map Grid.ofRows
private theorem box12134_4_gram97_left_eq : splitChild? row12134Orientation.signs box12134_4_gram96_left 0 0 3 10 (-158702531986861) false = box12134_4_gram97_left := by decide +kernel

private def box12134_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram96_left 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box12134_4_gram97_right : Option (Grid 12) := box12134_4_gram97_rightRows.map Grid.ofRows
private theorem box12134_4_gram97_right_eq : splitChild? row12134Orientation.signs box12134_4_gram96_left 0 0 3 10 (-158702531986861) true = box12134_4_gram97_right := by decide +kernel

private def box12134_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram97_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873))).map Grid.toRows)
private def box12134_4_gram98_run0 : Option (Grid 12) := box12134_4_gram98_run0Rows.map Grid.ofRows
private theorem box12134_4_gram98_run0_eq : (box12134_4_gram97_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873)) = box12134_4_gram98_run0 := by decide +kernel

private theorem box12134_4_gram98_run : box12134_4_gram97_left.bind (run row12134Orientation.signs 10 0x974171949783918381738743849343a787a3a873) = box12134_4_gram98_run0 :=
  box12134_4_gram98_run0_eq

def box12134_4_gram98 : Tree 12 := .close 10 0x974171949783918381738743849343a787a3a873
private theorem box12134_4_gram98_checked : box12134_4_gram98.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram98_run (by decide +kernel)

private theorem box12134_4_gram99_run : box12134_4_gram97_right.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram97_right :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram97_right

private def box12134_4_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram97_right 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram99_left : Option (Grid 12) := box12134_4_gram99_leftRows.map Grid.ofRows
private theorem box12134_4_gram99_left_eq : splitChild? row12134Orientation.signs box12134_4_gram97_right 0 0 9 10 (64837470614226) false = box12134_4_gram99_left := by decide +kernel

private def box12134_4_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram97_right 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram99_right : Option (Grid 12) := box12134_4_gram99_rightRows.map Grid.ofRows
private theorem box12134_4_gram99_right_eq : splitChild? row12134Orientation.signs box12134_4_gram97_right 0 0 9 10 (64837470614226) true = box12134_4_gram99_right := by decide +kernel

private def box12134_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram99_left.bind (run row12134Orientation.signs 7 0xb4a943a9a9b4b4a9a9b4b4a997a4))).map Grid.toRows)
private def box12134_4_gram100_run0 : Option (Grid 12) := box12134_4_gram100_run0Rows.map Grid.ofRows
private theorem box12134_4_gram100_run0_eq : (box12134_4_gram99_left.bind (run row12134Orientation.signs 7 0xb4a943a9a9b4b4a9a9b4b4a997a4)) = box12134_4_gram100_run0 := by decide +kernel

private theorem box12134_4_gram100_run : box12134_4_gram99_left.bind (run row12134Orientation.signs 7 0xb4a943a9a9b4b4a9a9b4b4a997a4) = box12134_4_gram100_run0 :=
  box12134_4_gram100_run0_eq

private def box12134_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram100_run0 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram100_left : Option (Grid 12) := box12134_4_gram100_leftRows.map Grid.ofRows
private theorem box12134_4_gram100_left_eq : splitChild? row12134Orientation.signs box12134_4_gram100_run0 0 0 3 9 (135236266643701) false = box12134_4_gram100_left := by decide +kernel

private def box12134_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram100_run0 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram100_right : Option (Grid 12) := box12134_4_gram100_rightRows.map Grid.ofRows
private theorem box12134_4_gram100_right_eq : splitChild? row12134Orientation.signs box12134_4_gram100_run0 0 0 3 9 (135236266643701) true = box12134_4_gram100_right := by decide +kernel

private def box12134_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram100_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a987a384938193))).map Grid.toRows)
private def box12134_4_gram101_run0 : Option (Grid 12) := box12134_4_gram101_run0Rows.map Grid.ofRows
private theorem box12134_4_gram101_run0_eq : (box12134_4_gram100_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a987a384938193)) = box12134_4_gram101_run0 := by decide +kernel

private theorem box12134_4_gram101_run : box12134_4_gram100_left.bind (run row12134Orientation.signs 9 0x3194917497a39783874143a987a384938193) = box12134_4_gram101_run0 :=
  box12134_4_gram101_run0_eq

def box12134_4_gram101 : Tree 12 := .close 9 0x3194917497a39783874143a987a384938193
private theorem box12134_4_gram101_checked : box12134_4_gram101.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram101_run (by decide +kernel)

private def box12134_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram100_right.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a9a9b487a384938193))).map Grid.toRows)
private def box12134_4_gram102_run0 : Option (Grid 12) := box12134_4_gram102_run0Rows.map Grid.ofRows
private theorem box12134_4_gram102_run0_eq : (box12134_4_gram100_right.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a9a9b487a384938193)) = box12134_4_gram102_run0 := by decide +kernel

private theorem box12134_4_gram102_run : box12134_4_gram100_right.bind (run row12134Orientation.signs 10 0x3194917497a39783874143a9a9b487a384938193) = box12134_4_gram102_run0 :=
  box12134_4_gram102_run0_eq

def box12134_4_gram102 : Tree 12 := .close 10 0x3194917497a39783874143a9a9b487a384938193
private theorem box12134_4_gram102_checked : box12134_4_gram102.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram100_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram102_run (by decide +kernel)

def box12134_4_gram100 : Tree 12 := .split 7 0xb4a943a9a9b4b4a9a9b4b4a997a4 3 9 (135236266643701) box12134_4_gram101 box12134_4_gram102
private theorem box12134_4_gram100_checked : box12134_4_gram100.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram99_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram100_run box12134_4_gram100_left_eq box12134_4_gram100_right_eq box12134_4_gram101_checked box12134_4_gram102_checked

private def box12134_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram99_right.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_4_gram103_run0 : Option (Grid 12) := box12134_4_gram103_run0Rows.map Grid.ofRows
private theorem box12134_4_gram103_run0_eq : (box12134_4_gram99_right.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_4_gram103_run0 := by decide +kernel

private theorem box12134_4_gram103_run : box12134_4_gram99_right.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_4_gram103_run0 :=
  box12134_4_gram103_run0_eq

private def box12134_4_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram103_run0 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram103_left : Option (Grid 12) := box12134_4_gram103_leftRows.map Grid.ofRows
private theorem box12134_4_gram103_left_eq : splitChild? row12134Orientation.signs box12134_4_gram103_run0 0 0 3 9 (135236266643701) false = box12134_4_gram103_left := by decide +kernel

private def box12134_4_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram103_run0 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram103_right : Option (Grid 12) := box12134_4_gram103_rightRows.map Grid.ofRows
private theorem box12134_4_gram103_right_eq : splitChild? row12134Orientation.signs box12134_4_gram103_run0 0 0 3 9 (135236266643701) true = box12134_4_gram103_right := by decide +kernel

private def box12134_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram103_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_4_gram104_run0 : Option (Grid 12) := box12134_4_gram104_run0Rows.map Grid.ofRows
private theorem box12134_4_gram104_run0_eq : (box12134_4_gram103_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_4_gram104_run0 := by decide +kernel

private theorem box12134_4_gram104_run : box12134_4_gram103_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_4_gram104_run0 :=
  box12134_4_gram104_run0_eq

private def box12134_4_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram104_run0 0 0 3 10 (-135236266643703) false).map Grid.toRows)
private def box12134_4_gram104_left : Option (Grid 12) := box12134_4_gram104_leftRows.map Grid.ofRows
private theorem box12134_4_gram104_left_eq : splitChild? row12134Orientation.signs box12134_4_gram104_run0 0 0 3 10 (-135236266643703) false = box12134_4_gram104_left := by decide +kernel

private def box12134_4_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram104_run0 0 0 3 10 (-135236266643703) true).map Grid.toRows)
private def box12134_4_gram104_right : Option (Grid 12) := box12134_4_gram104_rightRows.map Grid.ofRows
private theorem box12134_4_gram104_right_eq : splitChild? row12134Orientation.signs box12134_4_gram104_run0 0 0 3 10 (-135236266643703) true = box12134_4_gram104_right := by decide +kernel

private def box12134_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram104_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893))).map Grid.toRows)
private def box12134_4_gram105_run0 : Option (Grid 12) := box12134_4_gram105_run0Rows.map Grid.ofRows
private theorem box12134_4_gram105_run0_eq : (box12134_4_gram104_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893)) = box12134_4_gram105_run0 := by decide +kernel

private theorem box12134_4_gram105_run : box12134_4_gram104_left.bind (run row12134Orientation.signs 10 0x874171948174849397839183817343a787a3a893) = box12134_4_gram105_run0 :=
  box12134_4_gram105_run0_eq

def box12134_4_gram105 : Tree 12 := .close 10 0x874171948174849397839183817343a787a3a893
private theorem box12134_4_gram105_checked : box12134_4_gram105.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram104_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram105_run (by decide +kernel)

private def box12134_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram104_right.bind (run row12134Orientation.signs 12 0x879397839741874197bab794849397839183817387a3a893))).map Grid.toRows)
private def box12134_4_gram106_run0 : Option (Grid 12) := box12134_4_gram106_run0Rows.map Grid.ofRows
private theorem box12134_4_gram106_run0_eq : (box12134_4_gram104_right.bind (run row12134Orientation.signs 12 0x879397839741874197bab794849397839183817387a3a893)) = box12134_4_gram106_run0 := by decide +kernel

private theorem box12134_4_gram106_run : box12134_4_gram104_right.bind (run row12134Orientation.signs 12 0x879397839741874197bab794849397839183817387a3a893) = box12134_4_gram106_run0 :=
  box12134_4_gram106_run0_eq

def box12134_4_gram106 : Tree 12 := .close 12 0x879397839741874197bab794849397839183817387a3a893
private theorem box12134_4_gram106_checked : box12134_4_gram106.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram104_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram106_run (by decide +kernel)

def box12134_4_gram104 : Tree 12 := .split 1 0x8193 3 10 (-135236266643703) box12134_4_gram105 box12134_4_gram106
private theorem box12134_4_gram104_checked : box12134_4_gram104.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram103_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram104_run box12134_4_gram104_left_eq box12134_4_gram104_right_eq box12134_4_gram105_checked box12134_4_gram106_checked

private def box12134_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram103_right.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_4_gram107_run0 : Option (Grid 12) := box12134_4_gram107_run0Rows.map Grid.ofRows
private theorem box12134_4_gram107_run0_eq : (box12134_4_gram103_right.bind (run row12134Orientation.signs 1 0x8193)) = box12134_4_gram107_run0 := by decide +kernel

private theorem box12134_4_gram107_run : box12134_4_gram103_right.bind (run row12134Orientation.signs 1 0x8193) = box12134_4_gram107_run0 :=
  box12134_4_gram107_run0_eq

private def box12134_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram107_run0 0 0 3 10 (-135236266643703) false).map Grid.toRows)
private def box12134_4_gram107_left : Option (Grid 12) := box12134_4_gram107_leftRows.map Grid.ofRows
private theorem box12134_4_gram107_left_eq : splitChild? row12134Orientation.signs box12134_4_gram107_run0 0 0 3 10 (-135236266643703) false = box12134_4_gram107_left := by decide +kernel

private def box12134_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram107_run0 0 0 3 10 (-135236266643703) true).map Grid.toRows)
private def box12134_4_gram107_right : Option (Grid 12) := box12134_4_gram107_rightRows.map Grid.ofRows
private theorem box12134_4_gram107_right_eq : splitChild? row12134Orientation.signs box12134_4_gram107_run0 0 0 3 10 (-135236266643703) true = box12134_4_gram107_right := by decide +kernel

private def box12134_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram107_left.bind (run row12134Orientation.signs 6 0x817484938173847143a787a3))).map Grid.toRows)
private def box12134_4_gram108_run0 : Option (Grid 12) := box12134_4_gram108_run0Rows.map Grid.ofRows
private theorem box12134_4_gram108_run0_eq : (box12134_4_gram107_left.bind (run row12134Orientation.signs 6 0x817484938173847143a787a3)) = box12134_4_gram108_run0 := by decide +kernel

private theorem box12134_4_gram108_run : box12134_4_gram107_left.bind (run row12134Orientation.signs 6 0x817484938173847143a787a3) = box12134_4_gram108_run0 :=
  box12134_4_gram108_run0_eq

def box12134_4_gram108 : Tree 12 := .close 6 0x817484938173847143a787a3
private theorem box12134_4_gram108_checked : box12134_4_gram108.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram107_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram108_run (by decide +kernel)

private def box12134_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram107_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893))).map Grid.toRows)
private def box12134_4_gram109_run0 : Option (Grid 12) := box12134_4_gram109_run0Rows.map Grid.ofRows
private theorem box12134_4_gram109_run0_eq : (box12134_4_gram107_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893)) = box12134_4_gram109_run0 := by decide +kernel

private theorem box12134_4_gram109_run : box12134_4_gram107_right.bind (run row12134Orientation.signs 5 0x30414398847187a3a893) = box12134_4_gram109_run0 :=
  box12134_4_gram109_run0_eq

def box12134_4_gram109 : Tree 12 := .close 5 0x30414398847187a3a893
private theorem box12134_4_gram109_checked : box12134_4_gram109.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram107_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram109_run (by decide +kernel)

def box12134_4_gram107 : Tree 12 := .split 1 0x8193 3 10 (-135236266643703) box12134_4_gram108 box12134_4_gram109
private theorem box12134_4_gram107_checked : box12134_4_gram107.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram103_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram107_run box12134_4_gram107_left_eq box12134_4_gram107_right_eq box12134_4_gram108_checked box12134_4_gram109_checked

def box12134_4_gram103 : Tree 12 := .split 1 0xb4a9 3 9 (135236266643701) box12134_4_gram104 box12134_4_gram107
private theorem box12134_4_gram103_checked : box12134_4_gram103.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram99_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram103_run box12134_4_gram103_left_eq box12134_4_gram103_right_eq box12134_4_gram104_checked box12134_4_gram107_checked

def box12134_4_gram99 : Tree 12 := .split 0 0x0 9 10 (64837470614226) box12134_4_gram100 box12134_4_gram103
private theorem box12134_4_gram99_checked : box12134_4_gram99.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram97_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram99_run box12134_4_gram99_left_eq box12134_4_gram99_right_eq box12134_4_gram100_checked box12134_4_gram103_checked

def box12134_4_gram97 : Tree 12 := .split 0 0x0 3 10 (-158702531986861) box12134_4_gram98 box12134_4_gram99
private theorem box12134_4_gram97_checked : box12134_4_gram97.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram96_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram97_run box12134_4_gram97_left_eq box12134_4_gram97_right_eq box12134_4_gram98_checked box12134_4_gram99_checked

private def box12134_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram96_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_4_gram110_run0 : Option (Grid 12) := box12134_4_gram110_run0Rows.map Grid.ofRows
private theorem box12134_4_gram110_run0_eq : (box12134_4_gram96_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_4_gram110_run0 := by decide +kernel

private theorem box12134_4_gram110_run : box12134_4_gram96_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_4_gram110_run0 :=
  box12134_4_gram110_run0_eq

private def box12134_4_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram110_run0 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box12134_4_gram110_left : Option (Grid 12) := box12134_4_gram110_leftRows.map Grid.ofRows
private theorem box12134_4_gram110_left_eq : splitChild? row12134Orientation.signs box12134_4_gram110_run0 0 0 3 10 (-158702531986861) false = box12134_4_gram110_left := by decide +kernel

private def box12134_4_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram110_run0 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box12134_4_gram110_right : Option (Grid 12) := box12134_4_gram110_rightRows.map Grid.ofRows
private theorem box12134_4_gram110_right_eq : splitChild? row12134Orientation.signs box12134_4_gram110_run0 0 0 3 10 (-158702531986861) true = box12134_4_gram110_right := by decide +kernel

private def box12134_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram110_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873))).map Grid.toRows)
private def box12134_4_gram111_run0 : Option (Grid 12) := box12134_4_gram111_run0Rows.map Grid.ofRows
private theorem box12134_4_gram111_run0_eq : (box12134_4_gram110_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873)) = box12134_4_gram111_run0 := by decide +kernel

private theorem box12134_4_gram111_run : box12134_4_gram110_left.bind (run row12134Orientation.signs 5 0x4398847143a787a3a873) = box12134_4_gram111_run0 :=
  box12134_4_gram111_run0_eq

def box12134_4_gram111 : Tree 12 := .close 5 0x4398847143a787a3a873
private theorem box12134_4_gram111_checked : box12134_4_gram111.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram110_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram111_run (by decide +kernel)

private def box12134_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram110_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_4_gram112_run0 : Option (Grid 12) := box12134_4_gram112_run0Rows.map Grid.ofRows
private theorem box12134_4_gram112_run0_eq : (box12134_4_gram110_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_4_gram112_run0 := by decide +kernel

private theorem box12134_4_gram112_run : box12134_4_gram110_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_4_gram112_run0 :=
  box12134_4_gram112_run0_eq

private def box12134_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram112_run0 0 0 9 10 (64837470614226) false).map Grid.toRows)
private def box12134_4_gram112_left : Option (Grid 12) := box12134_4_gram112_leftRows.map Grid.ofRows
private theorem box12134_4_gram112_left_eq : splitChild? row12134Orientation.signs box12134_4_gram112_run0 0 0 9 10 (64837470614226) false = box12134_4_gram112_left := by decide +kernel

private def box12134_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram112_run0 0 0 9 10 (64837470614226) true).map Grid.toRows)
private def box12134_4_gram112_right : Option (Grid 12) := box12134_4_gram112_rightRows.map Grid.ofRows
private theorem box12134_4_gram112_right_eq : splitChild? row12134Orientation.signs box12134_4_gram112_run0 0 0 9 10 (64837470614226) true = box12134_4_gram112_right := by decide +kernel

private def box12134_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram112_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9))).map Grid.toRows)
private def box12134_4_gram113_run0 : Option (Grid 12) := box12134_4_gram113_run0Rows.map Grid.ofRows
private theorem box12134_4_gram113_run0_eq : (box12134_4_gram112_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9)) = box12134_4_gram113_run0 := by decide +kernel

private theorem box12134_4_gram113_run : box12134_4_gram112_left.bind (run row12134Orientation.signs 3 0xb4a9a9b4b4a9) = box12134_4_gram113_run0 :=
  box12134_4_gram113_run0_eq

private def box12134_4_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram113_run0 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box12134_4_gram113_left : Option (Grid 12) := box12134_4_gram113_leftRows.map Grid.ofRows
private theorem box12134_4_gram113_left_eq : splitChild? row12134Orientation.signs box12134_4_gram113_run0 0 0 3 9 (182168797330018) false = box12134_4_gram113_left := by decide +kernel

private def box12134_4_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram113_run0 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box12134_4_gram113_right : Option (Grid 12) := box12134_4_gram113_rightRows.map Grid.ofRows
private theorem box12134_4_gram113_right_eq : splitChild? row12134Orientation.signs box12134_4_gram113_run0 0 0 3 9 (182168797330018) true = box12134_4_gram113_right := by decide +kernel

private def box12134_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram113_left.bind (run row12134Orientation.signs 7 0xa04340314398a073708184718193))).map Grid.toRows)
private def box12134_4_gram114_run0 : Option (Grid 12) := box12134_4_gram114_run0Rows.map Grid.ofRows
private theorem box12134_4_gram114_run0_eq : (box12134_4_gram113_left.bind (run row12134Orientation.signs 7 0xa04340314398a073708184718193)) = box12134_4_gram114_run0 := by decide +kernel

private theorem box12134_4_gram114_run : box12134_4_gram113_left.bind (run row12134Orientation.signs 7 0xa04340314398a073708184718193) = box12134_4_gram114_run0 :=
  box12134_4_gram114_run0_eq

def box12134_4_gram114 : Tree 12 := .close 7 0xa04340314398a073708184718193
private theorem box12134_4_gram114_checked : box12134_4_gram114.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram113_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram114_run (by decide +kernel)

private def box12134_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram113_right.bind (run row12134Orientation.signs 11 0x91a7a197a1949174978397418731a9b4819397839183))).map Grid.toRows)
private def box12134_4_gram115_run0 : Option (Grid 12) := box12134_4_gram115_run0Rows.map Grid.ofRows
private theorem box12134_4_gram115_run0_eq : (box12134_4_gram113_right.bind (run row12134Orientation.signs 11 0x91a7a197a1949174978397418731a9b4819397839183)) = box12134_4_gram115_run0 := by decide +kernel

private theorem box12134_4_gram115_run : box12134_4_gram113_right.bind (run row12134Orientation.signs 11 0x91a7a197a1949174978397418731a9b4819397839183) = box12134_4_gram115_run0 :=
  box12134_4_gram115_run0_eq

def box12134_4_gram115 : Tree 12 := .close 11 0x91a7a197a1949174978397418731a9b4819397839183
private theorem box12134_4_gram115_checked : box12134_4_gram115.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram113_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram115_run (by decide +kernel)

def box12134_4_gram113 : Tree 12 := .split 3 0xb4a9a9b4b4a9 3 9 (182168797330018) box12134_4_gram114 box12134_4_gram115
private theorem box12134_4_gram113_checked : box12134_4_gram113.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram112_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram113_run box12134_4_gram113_left_eq box12134_4_gram113_right_eq box12134_4_gram114_checked box12134_4_gram115_checked

private def box12134_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram112_right.bind (run row12134Orientation.signs 2 0x84b9b4a9))).map Grid.toRows)
private def box12134_4_gram116_run0 : Option (Grid 12) := box12134_4_gram116_run0Rows.map Grid.ofRows
private theorem box12134_4_gram116_run0_eq : (box12134_4_gram112_right.bind (run row12134Orientation.signs 2 0x84b9b4a9)) = box12134_4_gram116_run0 := by decide +kernel

private theorem box12134_4_gram116_run : box12134_4_gram112_right.bind (run row12134Orientation.signs 2 0x84b9b4a9) = box12134_4_gram116_run0 :=
  box12134_4_gram116_run0_eq

private def box12134_4_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram116_run0 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box12134_4_gram116_left : Option (Grid 12) := box12134_4_gram116_leftRows.map Grid.ofRows
private theorem box12134_4_gram116_left_eq : splitChild? row12134Orientation.signs box12134_4_gram116_run0 0 0 3 9 (182168797330018) false = box12134_4_gram116_left := by decide +kernel

private def box12134_4_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram116_run0 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box12134_4_gram116_right : Option (Grid 12) := box12134_4_gram116_rightRows.map Grid.ofRows
private theorem box12134_4_gram116_right_eq : splitChild? row12134Orientation.signs box12134_4_gram116_run0 0 0 3 9 (182168797330018) true = box12134_4_gram116_right := by decide +kernel

private def box12134_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram116_left.bind (run row12134Orientation.signs 7 0xa04340314398a073708184718193))).map Grid.toRows)
private def box12134_4_gram117_run0 : Option (Grid 12) := box12134_4_gram117_run0Rows.map Grid.ofRows
private theorem box12134_4_gram117_run0_eq : (box12134_4_gram116_left.bind (run row12134Orientation.signs 7 0xa04340314398a073708184718193)) = box12134_4_gram117_run0 := by decide +kernel

private theorem box12134_4_gram117_run : box12134_4_gram116_left.bind (run row12134Orientation.signs 7 0xa04340314398a073708184718193) = box12134_4_gram117_run0 :=
  box12134_4_gram117_run0_eq

def box12134_4_gram117 : Tree 12 := .close 7 0xa04340314398a073708184718193
private theorem box12134_4_gram117_checked : box12134_4_gram117.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram116_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram117_run (by decide +kernel)

private def box12134_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram116_right.bind (run row12134Orientation.signs 12 0x43104398409890a490a3a073708184714031439881939183))).map Grid.toRows)
private def box12134_4_gram118_run0 : Option (Grid 12) := box12134_4_gram118_run0Rows.map Grid.ofRows
private theorem box12134_4_gram118_run0_eq : (box12134_4_gram116_right.bind (run row12134Orientation.signs 12 0x43104398409890a490a3a073708184714031439881939183)) = box12134_4_gram118_run0 := by decide +kernel

private theorem box12134_4_gram118_run : box12134_4_gram116_right.bind (run row12134Orientation.signs 12 0x43104398409890a490a3a073708184714031439881939183) = box12134_4_gram118_run0 :=
  box12134_4_gram118_run0_eq

def box12134_4_gram118 : Tree 12 := .close 12 0x43104398409890a490a3a073708184714031439881939183
private theorem box12134_4_gram118_checked : box12134_4_gram118.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram116_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram118_run (by decide +kernel)

def box12134_4_gram116 : Tree 12 := .split 2 0x84b9b4a9 3 9 (182168797330018) box12134_4_gram117 box12134_4_gram118
private theorem box12134_4_gram116_checked : box12134_4_gram116.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram112_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram116_run box12134_4_gram116_left_eq box12134_4_gram116_right_eq box12134_4_gram117_checked box12134_4_gram118_checked

def box12134_4_gram112 : Tree 12 := .split 1 0x87a3 9 10 (64837470614226) box12134_4_gram113 box12134_4_gram116
private theorem box12134_4_gram112_checked : box12134_4_gram112.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram110_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram112_run box12134_4_gram112_left_eq box12134_4_gram112_right_eq box12134_4_gram113_checked box12134_4_gram116_checked

def box12134_4_gram110 : Tree 12 := .split 2 0x81939183 3 10 (-158702531986861) box12134_4_gram111 box12134_4_gram112
private theorem box12134_4_gram110_checked : box12134_4_gram110.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram96_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram110_run box12134_4_gram110_left_eq box12134_4_gram110_right_eq box12134_4_gram111_checked box12134_4_gram112_checked

def box12134_4_gram96 : Tree 12 := .split 1 0x97a4 3 9 (158702531986860) box12134_4_gram97 box12134_4_gram110
private theorem box12134_4_gram96_checked : box12134_4_gram96.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram95_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram96_run box12134_4_gram96_left_eq box12134_4_gram96_right_eq box12134_4_gram97_checked box12134_4_gram110_checked

private def box12134_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram95_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_4_gram119_run0 : Option (Grid 12) := box12134_4_gram119_run0Rows.map Grid.ofRows
private theorem box12134_4_gram119_run0_eq : (box12134_4_gram95_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_4_gram119_run0 := by decide +kernel

private theorem box12134_4_gram119_run : box12134_4_gram95_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_4_gram119_run0 :=
  box12134_4_gram119_run0_eq

private def box12134_4_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram119_run0 0 0 3 9 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram119_left : Option (Grid 12) := box12134_4_gram119_leftRows.map Grid.ofRows
private theorem box12134_4_gram119_left_eq : splitChild? row12134Orientation.signs box12134_4_gram119_run0 0 0 3 9 (158702531986860) false = box12134_4_gram119_left := by decide +kernel

private def box12134_4_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram119_run0 0 0 3 9 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram119_right : Option (Grid 12) := box12134_4_gram119_rightRows.map Grid.ofRows
private theorem box12134_4_gram119_right_eq : splitChild? row12134Orientation.signs box12134_4_gram119_run0 0 0 3 9 (158702531986860) true = box12134_4_gram119_right := by decide +kernel

private def box12134_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram119_left.bind (run row12134Orientation.signs 1 0x8193))).map Grid.toRows)
private def box12134_4_gram120_run0 : Option (Grid 12) := box12134_4_gram120_run0Rows.map Grid.ofRows
private theorem box12134_4_gram120_run0_eq : (box12134_4_gram119_left.bind (run row12134Orientation.signs 1 0x8193)) = box12134_4_gram120_run0 := by decide +kernel

private theorem box12134_4_gram120_run : box12134_4_gram119_left.bind (run row12134Orientation.signs 1 0x8193) = box12134_4_gram120_run0 :=
  box12134_4_gram120_run0_eq

private def box12134_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram120_run0 0 0 9 10 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram120_left : Option (Grid 12) := box12134_4_gram120_leftRows.map Grid.ofRows
private theorem box12134_4_gram120_left_eq : splitChild? row12134Orientation.signs box12134_4_gram120_run0 0 0 9 10 (158702531986860) false = box12134_4_gram120_left := by decide +kernel

private def box12134_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram120_run0 0 0 9 10 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram120_right : Option (Grid 12) := box12134_4_gram120_rightRows.map Grid.ofRows
private theorem box12134_4_gram120_right_eq : splitChild? row12134Orientation.signs box12134_4_gram120_run0 0 0 9 10 (158702531986860) true = box12134_4_gram120_right := by decide +kernel

private def box12134_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram120_left.bind (run row12134Orientation.signs 1 0x97ba))).map Grid.toRows)
private def box12134_4_gram121_run0 : Option (Grid 12) := box12134_4_gram121_run0Rows.map Grid.ofRows
private theorem box12134_4_gram121_run0_eq : (box12134_4_gram120_left.bind (run row12134Orientation.signs 1 0x97ba)) = box12134_4_gram121_run0 := by decide +kernel

private theorem box12134_4_gram121_run : box12134_4_gram120_left.bind (run row12134Orientation.signs 1 0x97ba) = box12134_4_gram121_run0 :=
  box12134_4_gram121_run0_eq

private def box12134_4_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram121_run0 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box12134_4_gram121_left : Option (Grid 12) := box12134_4_gram121_leftRows.map Grid.ofRows
private theorem box12134_4_gram121_left_eq : splitChild? row12134Orientation.signs box12134_4_gram121_run0 0 0 3 10 (-158702531986861) false = box12134_4_gram121_left := by decide +kernel

private def box12134_4_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram121_run0 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box12134_4_gram121_right : Option (Grid 12) := box12134_4_gram121_rightRows.map Grid.ofRows
private theorem box12134_4_gram121_right_eq : splitChild? row12134Orientation.signs box12134_4_gram121_run0 0 0 3 10 (-158702531986861) true = box12134_4_gram121_right := by decide +kernel

private def box12134_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram121_left.bind (run row12134Orientation.signs 15 0x30744073704374a143a17081403143a781a771a4a19487a391a3a893a873))).map Grid.toRows)
private def box12134_4_gram122_run0 : Option (Grid 12) := box12134_4_gram122_run0Rows.map Grid.ofRows
private theorem box12134_4_gram122_run0_eq : (box12134_4_gram121_left.bind (run row12134Orientation.signs 15 0x30744073704374a143a17081403143a781a771a4a19487a391a3a893a873)) = box12134_4_gram122_run0 := by decide +kernel

private theorem box12134_4_gram122_run : box12134_4_gram121_left.bind (run row12134Orientation.signs 15 0x30744073704374a143a17081403143a781a771a4a19487a391a3a893a873) = box12134_4_gram122_run0 :=
  box12134_4_gram122_run0_eq

def box12134_4_gram122 : Tree 12 := .close 15 0x30744073704374a143a17081403143a781a771a4a19487a391a3a893a873
private theorem box12134_4_gram122_checked : box12134_4_gram122.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram121_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram122_run (by decide +kernel)

private def box12134_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram121_right.bind (run row12134Orientation.signs 32 0x874184a771948174849397839183817387a143a1a8718741a890a194719487a390a38493978391838173a07343a19031a890a19487a390a3918370838173a0737081a871a890a19487a390a3a09391838173a073a871a19487a37083a89087a390a3a0739031a89090a3a093918370838173a0737081903187a3))).map Grid.toRows)
private def box12134_4_gram123_run0 : Option (Grid 12) := box12134_4_gram123_run0Rows.map Grid.ofRows
private theorem box12134_4_gram123_run0_eq : (box12134_4_gram121_right.bind (run row12134Orientation.signs 32 0x874184a771948174849397839183817387a143a1a8718741a890a194719487a390a38493978391838173a07343a19031a890a19487a390a3918370838173a0737081a871a890a19487a390a3a09391838173a073a871a19487a37083a89087a390a3a0739031a89090a3a093918370838173a0737081903187a3)) = box12134_4_gram123_run0 := by decide +kernel

private def box12134_4_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram123_run0.bind (run row12134Orientation.signs 29 0x874184a771948174849397839183817387a143a1a8718741a890a194719487a390a38493978391838173a07343a19031a890a19487a390a39183))).map Grid.toRows)
private def box12134_4_gram123_run32 : Option (Grid 12) := box12134_4_gram123_run32Rows.map Grid.ofRows
private theorem box12134_4_gram123_run32_eq : (box12134_4_gram123_run0.bind (run row12134Orientation.signs 29 0x874184a771948174849397839183817387a143a1a8718741a890a194719487a390a38493978391838173a07343a19031a890a19487a390a39183)) = box12134_4_gram123_run32 := by decide +kernel

private theorem box12134_4_gram123_run : box12134_4_gram121_right.bind (run row12134Orientation.signs 61 0x874184a771948174849397839183817387a143a1a8718741a890a194719487a390a38493978391838173a07343a19031a890a19487a390a3918370838173a0737081a871a890a19487a390a3a09391838173a073a871a19487a37083a89087a390a3a0739031a89090a3a093918370838173a0737081903187a3) = box12134_4_gram123_run32 :=
  run_from_eq row12134Orientation.signs 32 29 0x874184a771948174849397839183817387a143a1a8718741a890a194719487a390a38493978391838173a07343a19031a890a19487a390a3918370838173a0737081a871a890a19487a390a3a09391838173a073a871a19487a37083a89087a390a3a0739031a89090a3a093918370838173a0737081903187a3 box12134_4_gram123_run0_eq (box12134_4_gram123_run32_eq)

def box12134_4_gram123 : Tree 12 := .close 61 0x874184a771948174849397839183817387a143a1a8718741a890a194719487a390a38493978391838173a07343a19031a890a19487a390a3918370838173a0737081a871a890a19487a390a3a09391838173a073a871a19487a37083a89087a390a3a0739031a89090a3a093918370838173a0737081903187a3
private theorem box12134_4_gram123_checked : box12134_4_gram123.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram121_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram123_run (by decide +kernel)

def box12134_4_gram121 : Tree 12 := .split 1 0x97ba 3 10 (-158702531986861) box12134_4_gram122 box12134_4_gram123
private theorem box12134_4_gram121_checked : box12134_4_gram121.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram120_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram121_run box12134_4_gram121_left_eq box12134_4_gram121_right_eq box12134_4_gram122_checked box12134_4_gram123_checked

private def box12134_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram120_right.bind (run row12134Orientation.signs 11 0x81a7a895a19487a3819395ba91a4a894a394a19491a3))).map Grid.toRows)
private def box12134_4_gram124_run0 : Option (Grid 12) := box12134_4_gram124_run0Rows.map Grid.ofRows
private theorem box12134_4_gram124_run0_eq : (box12134_4_gram120_right.bind (run row12134Orientation.signs 11 0x81a7a895a19487a3819395ba91a4a894a394a19491a3)) = box12134_4_gram124_run0 := by decide +kernel

private theorem box12134_4_gram124_run : box12134_4_gram120_right.bind (run row12134Orientation.signs 11 0x81a7a895a19487a3819395ba91a4a894a394a19491a3) = box12134_4_gram124_run0 :=
  box12134_4_gram124_run0_eq

def box12134_4_gram124 : Tree 12 := .close 11 0x81a7a895a19487a3819395ba91a4a894a394a19491a3
private theorem box12134_4_gram124_checked : box12134_4_gram124.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram120_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram124_run (by decide +kernel)

def box12134_4_gram120 : Tree 12 := .split 1 0x8193 9 10 (158702531986860) box12134_4_gram121 box12134_4_gram124
private theorem box12134_4_gram120_checked : box12134_4_gram120.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram119_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram120_run box12134_4_gram120_left_eq box12134_4_gram120_right_eq box12134_4_gram121_checked box12134_4_gram124_checked

private def box12134_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram119_right.bind (run row12134Orientation.signs 6 0x53a775a953989741973191a3))).map Grid.toRows)
private def box12134_4_gram125_run0 : Option (Grid 12) := box12134_4_gram125_run0Rows.map Grid.ofRows
private theorem box12134_4_gram125_run0_eq : (box12134_4_gram119_right.bind (run row12134Orientation.signs 6 0x53a775a953989741973191a3)) = box12134_4_gram125_run0 := by decide +kernel

private theorem box12134_4_gram125_run : box12134_4_gram119_right.bind (run row12134Orientation.signs 6 0x53a775a953989741973191a3) = box12134_4_gram125_run0 :=
  box12134_4_gram125_run0_eq

def box12134_4_gram125 : Tree 12 := .close 6 0x53a775a953989741973191a3
private theorem box12134_4_gram125_checked : box12134_4_gram125.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram119_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram125_run (by decide +kernel)

def box12134_4_gram119 : Tree 12 := .split 2 0x91a4a894 3 9 (158702531986860) box12134_4_gram120 box12134_4_gram125
private theorem box12134_4_gram119_checked : box12134_4_gram119.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram95_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram119_run box12134_4_gram119_left_eq box12134_4_gram119_right_eq box12134_4_gram120_checked box12134_4_gram125_checked

def box12134_4_gram95 : Tree 12 := .split 1 0x43a7 9 10 (111770001300543) box12134_4_gram96 box12134_4_gram119
theorem box12134_4_gram95_checked : box12134_4_gram95.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram94_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram95_run box12134_4_gram95_left_eq box12134_4_gram95_right_eq box12134_4_gram96_checked box12134_4_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
