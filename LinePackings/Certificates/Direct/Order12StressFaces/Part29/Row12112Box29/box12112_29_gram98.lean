module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130))).map Grid.toRows)
private def box12112_29_gram98_run0 : Option (Grid 12) := box12112_29_gram98_run0Rows.map Grid.ofRows
private theorem box12112_29_gram98_run0_eq : (box12112_29_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130)) = box12112_29_gram98_run0 := by decide +kernel

private theorem box12112_29_gram98_run : box12112_29_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130) = box12112_29_gram98_run0 :=
  box12112_29_gram98_run0_eq

private def box12112_29_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram98_run0 0 0 2 8 (-139641015824701) false).map Grid.toRows)
private def box12112_29_gram98_left : Option (Grid 12) := box12112_29_gram98_leftRows.map Grid.ofRows
private theorem box12112_29_gram98_left_eq : splitChild? row12112Orientation.signs box12112_29_gram98_run0 0 0 2 8 (-139641015824701) false = box12112_29_gram98_left := by decide +kernel

private def box12112_29_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram98_run0 0 0 2 8 (-139641015824701) true).map Grid.toRows)
private def box12112_29_gram98_right : Option (Grid 12) := box12112_29_gram98_rightRows.map Grid.ofRows
private theorem box12112_29_gram98_right_eq : splitChild? row12112Orientation.signs box12112_29_gram98_run0 0 0 2 8 (-139641015824701) true = box12112_29_gram98_right := by decide +kernel

private def box12112_29_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632))).map Grid.toRows)
private def box12112_29_gram99_run0 : Option (Grid 12) := box12112_29_gram99_run0Rows.map Grid.ofRows
private theorem box12112_29_gram99_run0_eq : (box12112_29_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632)) = box12112_29_gram99_run0 := by decide +kernel

private theorem box12112_29_gram99_run : box12112_29_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632) = box12112_29_gram99_run0 :=
  box12112_29_gram99_run0_eq

private def box12112_29_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram99_run0 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram99_left : Option (Grid 12) := box12112_29_gram99_leftRows.map Grid.ofRows
private theorem box12112_29_gram99_left_eq : splitChild? row12112Orientation.signs box12112_29_gram99_run0 0 0 2 3 (41425312911852) false = box12112_29_gram99_left := by decide +kernel

private def box12112_29_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram99_run0 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram99_right : Option (Grid 12) := box12112_29_gram99_rightRows.map Grid.ofRows
private theorem box12112_29_gram99_right_eq : splitChild? row12112Orientation.signs box12112_29_gram99_run0 0 0 2 3 (41425312911852) true = box12112_29_gram99_right := by decide +kernel

private def box12112_29_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram99_left.bind (run row12112Orientation.signs 3 0x917272832130))).map Grid.toRows)
private def box12112_29_gram100_run0 : Option (Grid 12) := box12112_29_gram100_run0Rows.map Grid.ofRows
private theorem box12112_29_gram100_run0_eq : (box12112_29_gram99_left.bind (run row12112Orientation.signs 3 0x917272832130)) = box12112_29_gram100_run0 := by decide +kernel

private theorem box12112_29_gram100_run : box12112_29_gram99_left.bind (run row12112Orientation.signs 3 0x917272832130) = box12112_29_gram100_run0 :=
  box12112_29_gram100_run0_eq

private def box12112_29_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram100_run0 0 0 3 6 (-60845617953395) false).map Grid.toRows)
private def box12112_29_gram100_left : Option (Grid 12) := box12112_29_gram100_leftRows.map Grid.ofRows
private theorem box12112_29_gram100_left_eq : splitChild? row12112Orientation.signs box12112_29_gram100_run0 0 0 3 6 (-60845617953395) false = box12112_29_gram100_left := by decide +kernel

private def box12112_29_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram100_run0 0 0 3 6 (-60845617953395) true).map Grid.toRows)
private def box12112_29_gram100_right : Option (Grid 12) := box12112_29_gram100_rightRows.map Grid.ofRows
private theorem box12112_29_gram100_right_eq : splitChild? row12112Orientation.signs box12112_29_gram100_run0 0 0 3 6 (-60845617953395) true = box12112_29_gram100_right := by decide +kernel

private def box12112_29_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram100_left.bind (run row12112Orientation.signs 14 0x72919721213072983296926391729362713292719276768372638632))).map Grid.toRows)
private def box12112_29_gram101_run0 : Option (Grid 12) := box12112_29_gram101_run0Rows.map Grid.ofRows
private theorem box12112_29_gram101_run0_eq : (box12112_29_gram100_left.bind (run row12112Orientation.signs 14 0x72919721213072983296926391729362713292719276768372638632)) = box12112_29_gram101_run0 := by decide +kernel

private theorem box12112_29_gram101_run : box12112_29_gram100_left.bind (run row12112Orientation.signs 14 0x72919721213072983296926391729362713292719276768372638632) = box12112_29_gram101_run0 :=
  box12112_29_gram101_run0_eq

def box12112_29_gram101 : Tree 12 := .close 14 0x72919721213072983296926391729362713292719276768372638632
private theorem box12112_29_gram101_checked : box12112_29_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram100_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram101_run (by decide +kernel)

private def box12112_29_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram100_right.bind (run row12112Orientation.signs 5 0x76838673726365326132))).map Grid.toRows)
private def box12112_29_gram102_run0 : Option (Grid 12) := box12112_29_gram102_run0Rows.map Grid.ofRows
private theorem box12112_29_gram102_run0_eq : (box12112_29_gram100_right.bind (run row12112Orientation.signs 5 0x76838673726365326132)) = box12112_29_gram102_run0 := by decide +kernel

private theorem box12112_29_gram102_run : box12112_29_gram100_right.bind (run row12112Orientation.signs 5 0x76838673726365326132) = box12112_29_gram102_run0 :=
  box12112_29_gram102_run0_eq

private def box12112_29_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram102_run0 0 0 2 8 (-149797387135465) false).map Grid.toRows)
private def box12112_29_gram102_left : Option (Grid 12) := box12112_29_gram102_leftRows.map Grid.ofRows
private theorem box12112_29_gram102_left_eq : splitChild? row12112Orientation.signs box12112_29_gram102_run0 0 0 2 8 (-149797387135465) false = box12112_29_gram102_left := by decide +kernel

private def box12112_29_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram102_run0 0 0 2 8 (-149797387135465) true).map Grid.toRows)
private def box12112_29_gram102_right : Option (Grid 12) := box12112_29_gram102_rightRows.map Grid.ofRows
private theorem box12112_29_gram102_right_eq : splitChild? row12112Orientation.signs box12112_29_gram102_run0 0 0 2 8 (-149797387135465) true = box12112_29_gram102_right := by decide +kernel

private def box12112_29_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram102_left.bind (run row12112Orientation.signs 32 0x97212130729821973296926371329271928691768693978376327285936565327132759853969563216395826532927161975396936595829172713292719276768372838632))).map Grid.toRows)
private def box12112_29_gram103_run0 : Option (Grid 12) := box12112_29_gram103_run0Rows.map Grid.ofRows
private theorem box12112_29_gram103_run0_eq : (box12112_29_gram102_left.bind (run row12112Orientation.signs 32 0x97212130729821973296926371329271928691768693978376327285936565327132759853969563216395826532927161975396936595829172713292719276768372838632)) = box12112_29_gram103_run0 := by decide +kernel

private def box12112_29_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram103_run0.bind (run row12112Orientation.signs 3 0x972121307298))).map Grid.toRows)
private def box12112_29_gram103_run32 : Option (Grid 12) := box12112_29_gram103_run32Rows.map Grid.ofRows
private theorem box12112_29_gram103_run32_eq : (box12112_29_gram103_run0.bind (run row12112Orientation.signs 3 0x972121307298)) = box12112_29_gram103_run32 := by decide +kernel

private theorem box12112_29_gram103_run : box12112_29_gram102_left.bind (run row12112Orientation.signs 35 0x97212130729821973296926371329271928691768693978376327285936565327132759853969563216395826532927161975396936595829172713292719276768372838632) = box12112_29_gram103_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x97212130729821973296926371329271928691768693978376327285936565327132759853969563216395826532927161975396936595829172713292719276768372838632 box12112_29_gram103_run0_eq (box12112_29_gram103_run32_eq)

def box12112_29_gram103 : Tree 12 := .close 35 0x97212130729821973296926371329271928691768693978376327285936565327132759853969563216395826532927161975396936595829172713292719276768372838632
private theorem box12112_29_gram103_checked : box12112_29_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram103_run (by decide +kernel)

private def box12112_29_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram102_right.bind (run row12112Orientation.signs 5 0x93659582917292767283))).map Grid.toRows)
private def box12112_29_gram104_run0 : Option (Grid 12) := box12112_29_gram104_run0Rows.map Grid.ofRows
private theorem box12112_29_gram104_run0_eq : (box12112_29_gram102_right.bind (run row12112Orientation.signs 5 0x93659582917292767283)) = box12112_29_gram104_run0 := by decide +kernel

private theorem box12112_29_gram104_run : box12112_29_gram102_right.bind (run row12112Orientation.signs 5 0x93659582917292767283) = box12112_29_gram104_run0 :=
  box12112_29_gram104_run0_eq

private def box12112_29_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram104_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram104_left : Option (Grid 12) := box12112_29_gram104_leftRows.map Grid.ofRows
private theorem box12112_29_gram104_left_eq : splitChild? row12112Orientation.signs box12112_29_gram104_run0 0 0 2 3 (35376218787846) false = box12112_29_gram104_left := by decide +kernel

private def box12112_29_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram104_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram104_right : Option (Grid 12) := box12112_29_gram104_rightRows.map Grid.ofRows
private theorem box12112_29_gram104_right_eq : splitChild? row12112Orientation.signs box12112_29_gram104_run0 0 0 2 3 (35376218787846) true = box12112_29_gram104_right := by decide +kernel

private def box12112_29_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram104_left.bind (run row12112Orientation.signs 6 0x926392769283728392712130))).map Grid.toRows)
private def box12112_29_gram105_run0 : Option (Grid 12) := box12112_29_gram105_run0Rows.map Grid.ofRows
private theorem box12112_29_gram105_run0_eq : (box12112_29_gram104_left.bind (run row12112Orientation.signs 6 0x926392769283728392712130)) = box12112_29_gram105_run0 := by decide +kernel

private theorem box12112_29_gram105_run : box12112_29_gram104_left.bind (run row12112Orientation.signs 6 0x926392769283728392712130) = box12112_29_gram105_run0 :=
  box12112_29_gram105_run0_eq

def box12112_29_gram105 : Tree 12 := .close 6 0x926392769283728392712130
private theorem box12112_29_gram105_checked : box12112_29_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram105_run (by decide +kernel)

private def box12112_29_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram104_right.bind (run row12112Orientation.signs 7 0x9276768372839263863292712130))).map Grid.toRows)
private def box12112_29_gram106_run0 : Option (Grid 12) := box12112_29_gram106_run0Rows.map Grid.ofRows
private theorem box12112_29_gram106_run0_eq : (box12112_29_gram104_right.bind (run row12112Orientation.signs 7 0x9276768372839263863292712130)) = box12112_29_gram106_run0 := by decide +kernel

private theorem box12112_29_gram106_run : box12112_29_gram104_right.bind (run row12112Orientation.signs 7 0x9276768372839263863292712130) = box12112_29_gram106_run0 :=
  box12112_29_gram106_run0_eq

def box12112_29_gram106 : Tree 12 := .close 7 0x9276768372839263863292712130
private theorem box12112_29_gram106_checked : box12112_29_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram106_run (by decide +kernel)

def box12112_29_gram104 : Tree 12 := .split 5 0x93659582917292767283 2 3 (35376218787846) box12112_29_gram105 box12112_29_gram106
private theorem box12112_29_gram104_checked : box12112_29_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram104_run box12112_29_gram104_left_eq box12112_29_gram104_right_eq box12112_29_gram105_checked box12112_29_gram106_checked

def box12112_29_gram102 : Tree 12 := .split 5 0x76838673726365326132 2 8 (-149797387135465) box12112_29_gram103 box12112_29_gram104
private theorem box12112_29_gram102_checked : box12112_29_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram102_run box12112_29_gram102_left_eq box12112_29_gram102_right_eq box12112_29_gram103_checked box12112_29_gram104_checked

def box12112_29_gram100 : Tree 12 := .split 3 0x917272832130 3 6 (-60845617953395) box12112_29_gram101 box12112_29_gram102
private theorem box12112_29_gram100_checked : box12112_29_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram99_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram100_run box12112_29_gram100_left_eq box12112_29_gram100_right_eq box12112_29_gram101_checked box12112_29_gram102_checked

private def box12112_29_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram99_right.bind (run row12112Orientation.signs 13 0x6197719691767683918361729362863281327132613292712130))).map Grid.toRows)
private def box12112_29_gram107_run0 : Option (Grid 12) := box12112_29_gram107_run0Rows.map Grid.ofRows
private theorem box12112_29_gram107_run0_eq : (box12112_29_gram99_right.bind (run row12112Orientation.signs 13 0x6197719691767683918361729362863281327132613292712130)) = box12112_29_gram107_run0 := by decide +kernel

private theorem box12112_29_gram107_run : box12112_29_gram99_right.bind (run row12112Orientation.signs 13 0x6197719691767683918361729362863281327132613292712130) = box12112_29_gram107_run0 :=
  box12112_29_gram107_run0_eq

def box12112_29_gram107 : Tree 12 := .close 13 0x6197719691767683918361729362863281327132613292712130
private theorem box12112_29_gram107_checked : box12112_29_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram107_run (by decide +kernel)

def box12112_29_gram99 : Tree 12 := .split 5 0x61729286768372838632 2 3 (41425312911852) box12112_29_gram100 box12112_29_gram107
private theorem box12112_29_gram99_checked : box12112_29_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram98_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram99_run box12112_29_gram99_left_eq box12112_29_gram99_right_eq box12112_29_gram100_checked box12112_29_gram107_checked

private theorem box12112_29_gram108_run : box12112_29_gram98_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram98_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram98_right

private def box12112_29_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram98_right 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram108_left : Option (Grid 12) := box12112_29_gram108_leftRows.map Grid.ofRows
private theorem box12112_29_gram108_left_eq : splitChild? row12112Orientation.signs box12112_29_gram98_right 0 0 2 3 (41425312911852) false = box12112_29_gram108_left := by decide +kernel

private def box12112_29_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram98_right 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram108_right : Option (Grid 12) := box12112_29_gram108_rightRows.map Grid.ofRows
private theorem box12112_29_gram108_right_eq : splitChild? row12112Orientation.signs box12112_29_gram98_right 0 0 2 3 (41425312911852) true = box12112_29_gram108_right := by decide +kernel

private theorem box12112_29_gram109_run : box12112_29_gram108_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram108_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram108_left

private def box12112_29_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram108_left 0 0 3 6 (-60845617953395) false).map Grid.toRows)
private def box12112_29_gram109_left : Option (Grid 12) := box12112_29_gram109_leftRows.map Grid.ofRows
private theorem box12112_29_gram109_left_eq : splitChild? row12112Orientation.signs box12112_29_gram108_left 0 0 3 6 (-60845617953395) false = box12112_29_gram109_left := by decide +kernel

private def box12112_29_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram108_left 0 0 3 6 (-60845617953395) true).map Grid.toRows)
private def box12112_29_gram109_right : Option (Grid 12) := box12112_29_gram109_rightRows.map Grid.ofRows
private theorem box12112_29_gram109_right_eq : splitChild? row12112Orientation.signs box12112_29_gram108_left 0 0 3 6 (-60845617953395) true = box12112_29_gram109_right := by decide +kernel

private def box12112_29_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram109_left.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_29_gram110_run0 : Option (Grid 12) := box12112_29_gram110_run0Rows.map Grid.ofRows
private theorem box12112_29_gram110_run0_eq : (box12112_29_gram109_left.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_29_gram110_run0 := by decide +kernel

private theorem box12112_29_gram110_run : box12112_29_gram109_left.bind (run row12112Orientation.signs 2 0x92868632) = box12112_29_gram110_run0 :=
  box12112_29_gram110_run0_eq

private def box12112_29_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram110_run0 0 0 2 8 (-129484644513937) false).map Grid.toRows)
private def box12112_29_gram110_left : Option (Grid 12) := box12112_29_gram110_leftRows.map Grid.ofRows
private theorem box12112_29_gram110_left_eq : splitChild? row12112Orientation.signs box12112_29_gram110_run0 0 0 2 8 (-129484644513937) false = box12112_29_gram110_left := by decide +kernel

private def box12112_29_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram110_run0 0 0 2 8 (-129484644513937) true).map Grid.toRows)
private def box12112_29_gram110_right : Option (Grid 12) := box12112_29_gram110_rightRows.map Grid.ofRows
private theorem box12112_29_gram110_right_eq : splitChild? row12112Orientation.signs box12112_29_gram110_run0 0 0 2 8 (-129484644513937) true = box12112_29_gram110_right := by decide +kernel

private def box12112_29_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram110_left.bind (run row12112Orientation.signs 12 0x956395826398928792769365768372839582658253828632))).map Grid.toRows)
private def box12112_29_gram111_run0 : Option (Grid 12) := box12112_29_gram111_run0Rows.map Grid.ofRows
private theorem box12112_29_gram111_run0_eq : (box12112_29_gram110_left.bind (run row12112Orientation.signs 12 0x956395826398928792769365768372839582658253828632)) = box12112_29_gram111_run0 := by decide +kernel

private theorem box12112_29_gram111_run : box12112_29_gram110_left.bind (run row12112Orientation.signs 12 0x956395826398928792769365768372839582658253828632) = box12112_29_gram111_run0 :=
  box12112_29_gram111_run0_eq

def box12112_29_gram111 : Tree 12 := .close 12 0x956395826398928792769365768372839582658253828632
private theorem box12112_29_gram111_checked : box12112_29_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram111_run (by decide +kernel)

private def box12112_29_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram110_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_29_gram112_run0 : Option (Grid 12) := box12112_29_gram112_run0Rows.map Grid.ofRows
private theorem box12112_29_gram112_run0_eq : (box12112_29_gram110_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_29_gram112_run0 := by decide +kernel

private theorem box12112_29_gram112_run : box12112_29_gram110_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_29_gram112_run0 :=
  box12112_29_gram112_run0_eq

def box12112_29_gram112 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_29_gram112_checked : box12112_29_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram112_run (by decide +kernel)

def box12112_29_gram110 : Tree 12 := .split 2 0x92868632 2 8 (-129484644513937) box12112_29_gram111 box12112_29_gram112
private theorem box12112_29_gram110_checked : box12112_29_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram110_run box12112_29_gram110_left_eq box12112_29_gram110_right_eq box12112_29_gram111_checked box12112_29_gram112_checked

private def box12112_29_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram109_right.bind (run row12112Orientation.signs 3 0x928686326532))).map Grid.toRows)
private def box12112_29_gram113_run0 : Option (Grid 12) := box12112_29_gram113_run0Rows.map Grid.ofRows
private theorem box12112_29_gram113_run0_eq : (box12112_29_gram109_right.bind (run row12112Orientation.signs 3 0x928686326532)) = box12112_29_gram113_run0 := by decide +kernel

private theorem box12112_29_gram113_run : box12112_29_gram109_right.bind (run row12112Orientation.signs 3 0x928686326532) = box12112_29_gram113_run0 :=
  box12112_29_gram113_run0_eq

private def box12112_29_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram113_run0 0 0 2 8 (-129484644513937) false).map Grid.toRows)
private def box12112_29_gram113_left : Option (Grid 12) := box12112_29_gram113_leftRows.map Grid.ofRows
private theorem box12112_29_gram113_left_eq : splitChild? row12112Orientation.signs box12112_29_gram113_run0 0 0 2 8 (-129484644513937) false = box12112_29_gram113_left := by decide +kernel

private def box12112_29_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram113_run0 0 0 2 8 (-129484644513937) true).map Grid.toRows)
private def box12112_29_gram113_right : Option (Grid 12) := box12112_29_gram113_rightRows.map Grid.ofRows
private theorem box12112_29_gram113_right_eq : splitChild? row12112Orientation.signs box12112_29_gram113_run0 0 0 2 8 (-129484644513937) true = box12112_29_gram113_right := by decide +kernel

private def box12112_29_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram113_left.bind (run row12112Orientation.signs 9 0x829692639283938692869365958265828632))).map Grid.toRows)
private def box12112_29_gram114_run0 : Option (Grid 12) := box12112_29_gram114_run0Rows.map Grid.ofRows
private theorem box12112_29_gram114_run0_eq : (box12112_29_gram113_left.bind (run row12112Orientation.signs 9 0x829692639283938692869365958265828632)) = box12112_29_gram114_run0 := by decide +kernel

private theorem box12112_29_gram114_run : box12112_29_gram113_left.bind (run row12112Orientation.signs 9 0x829692639283938692869365958265828632) = box12112_29_gram114_run0 :=
  box12112_29_gram114_run0_eq

def box12112_29_gram114 : Tree 12 := .close 9 0x829692639283938692869365958265828632
private theorem box12112_29_gram114_checked : box12112_29_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram113_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram114_run (by decide +kernel)

private def box12112_29_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram113_right.bind (run row12112Orientation.signs 11 0x82969285956395629362928393626532928653828632))).map Grid.toRows)
private def box12112_29_gram115_run0 : Option (Grid 12) := box12112_29_gram115_run0Rows.map Grid.ofRows
private theorem box12112_29_gram115_run0_eq : (box12112_29_gram113_right.bind (run row12112Orientation.signs 11 0x82969285956395629362928393626532928653828632)) = box12112_29_gram115_run0 := by decide +kernel

private theorem box12112_29_gram115_run : box12112_29_gram113_right.bind (run row12112Orientation.signs 11 0x82969285956395629362928393626532928653828632) = box12112_29_gram115_run0 :=
  box12112_29_gram115_run0_eq

def box12112_29_gram115 : Tree 12 := .close 11 0x82969285956395629362928393626532928653828632
private theorem box12112_29_gram115_checked : box12112_29_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram113_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram115_run (by decide +kernel)

def box12112_29_gram113 : Tree 12 := .split 3 0x928686326532 2 8 (-129484644513937) box12112_29_gram114 box12112_29_gram115
private theorem box12112_29_gram113_checked : box12112_29_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram109_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram113_run box12112_29_gram113_left_eq box12112_29_gram113_right_eq box12112_29_gram114_checked box12112_29_gram115_checked

def box12112_29_gram109 : Tree 12 := .split 0 0x0 3 6 (-60845617953395) box12112_29_gram110 box12112_29_gram113
private theorem box12112_29_gram109_checked : box12112_29_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram108_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram109_run box12112_29_gram109_left_eq box12112_29_gram109_right_eq box12112_29_gram110_checked box12112_29_gram113_checked

private def box12112_29_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram108_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130))).map Grid.toRows)
private def box12112_29_gram116_run0 : Option (Grid 12) := box12112_29_gram116_run0Rows.map Grid.ofRows
private theorem box12112_29_gram116_run0_eq : (box12112_29_gram108_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130)) = box12112_29_gram116_run0 := by decide +kernel

private theorem box12112_29_gram116_run : box12112_29_gram108_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130) = box12112_29_gram116_run0 :=
  box12112_29_gram116_run0_eq

private def box12112_29_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram116_run0 0 0 3 6 (-60845617953395) false).map Grid.toRows)
private def box12112_29_gram116_left : Option (Grid 12) := box12112_29_gram116_leftRows.map Grid.ofRows
private theorem box12112_29_gram116_left_eq : splitChild? row12112Orientation.signs box12112_29_gram116_run0 0 0 3 6 (-60845617953395) false = box12112_29_gram116_left := by decide +kernel

private def box12112_29_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram116_run0 0 0 3 6 (-60845617953395) true).map Grid.toRows)
private def box12112_29_gram116_right : Option (Grid 12) := box12112_29_gram116_rightRows.map Grid.ofRows
private theorem box12112_29_gram116_right_eq : splitChild? row12112Orientation.signs box12112_29_gram116_run0 0 0 3 6 (-60845617953395) true = box12112_29_gram116_right := by decide +kernel

private def box12112_29_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram116_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_29_gram117_run0 : Option (Grid 12) := box12112_29_gram117_run0Rows.map Grid.ofRows
private theorem box12112_29_gram117_run0_eq : (box12112_29_gram116_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_29_gram117_run0 := by decide +kernel

private theorem box12112_29_gram117_run : box12112_29_gram116_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_29_gram117_run0 :=
  box12112_29_gram117_run0_eq

def box12112_29_gram117 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_29_gram117_checked : box12112_29_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram117_run (by decide +kernel)

private def box12112_29_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram116_right.bind (run row12112Orientation.signs 15 0x927692857683956286328296926393629271928691728632928686736532))).map Grid.toRows)
private def box12112_29_gram118_run0 : Option (Grid 12) := box12112_29_gram118_run0Rows.map Grid.ofRows
private theorem box12112_29_gram118_run0_eq : (box12112_29_gram116_right.bind (run row12112Orientation.signs 15 0x927692857683956286328296926393629271928691728632928686736532)) = box12112_29_gram118_run0 := by decide +kernel

private theorem box12112_29_gram118_run : box12112_29_gram116_right.bind (run row12112Orientation.signs 15 0x927692857683956286328296926393629271928691728632928686736532) = box12112_29_gram118_run0 :=
  box12112_29_gram118_run0_eq

def box12112_29_gram118 : Tree 12 := .close 15 0x927692857683956286328296926393629271928691728632928686736532
private theorem box12112_29_gram118_checked : box12112_29_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram118_run (by decide +kernel)

def box12112_29_gram116 : Tree 12 := .split 6 0x927191727132728386322130 3 6 (-60845617953395) box12112_29_gram117 box12112_29_gram118
private theorem box12112_29_gram116_checked : box12112_29_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram108_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram116_run box12112_29_gram116_left_eq box12112_29_gram116_right_eq box12112_29_gram117_checked box12112_29_gram118_checked

def box12112_29_gram108 : Tree 12 := .split 0 0x0 2 3 (41425312911852) box12112_29_gram109 box12112_29_gram116
private theorem box12112_29_gram108_checked : box12112_29_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram98_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram108_run box12112_29_gram108_left_eq box12112_29_gram108_right_eq box12112_29_gram109_checked box12112_29_gram116_checked

def box12112_29_gram98 : Tree 12 := .split 3 0x867372636130 2 8 (-139641015824701) box12112_29_gram99 box12112_29_gram108
theorem box12112_29_gram98_checked : box12112_29_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram98_run box12112_29_gram98_left_eq box12112_29_gram98_right_eq box12112_29_gram99_checked box12112_29_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
