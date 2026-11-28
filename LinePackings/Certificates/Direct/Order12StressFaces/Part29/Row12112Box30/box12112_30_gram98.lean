module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130))).map Grid.toRows)
private def box12112_30_gram98_run0 : Option (Grid 12) := box12112_30_gram98_run0Rows.map Grid.ofRows
private theorem box12112_30_gram98_run0_eq : (box12112_30_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130)) = box12112_30_gram98_run0 := by decide +kernel

private theorem box12112_30_gram98_run : box12112_30_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130) = box12112_30_gram98_run0 :=
  box12112_30_gram98_run0_eq

private def box12112_30_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram98_run0 0 0 2 8 (-139648579185436) false).map Grid.toRows)
private def box12112_30_gram98_left : Option (Grid 12) := box12112_30_gram98_leftRows.map Grid.ofRows
private theorem box12112_30_gram98_left_eq : splitChild? row12112Orientation.signs box12112_30_gram98_run0 0 0 2 8 (-139648579185436) false = box12112_30_gram98_left := by decide +kernel

private def box12112_30_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram98_run0 0 0 2 8 (-139648579185436) true).map Grid.toRows)
private def box12112_30_gram98_right : Option (Grid 12) := box12112_30_gram98_rightRows.map Grid.ofRows
private theorem box12112_30_gram98_right_eq : splitChild? row12112Orientation.signs box12112_30_gram98_run0 0 0 2 8 (-139648579185436) true = box12112_30_gram98_right := by decide +kernel

private def box12112_30_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632))).map Grid.toRows)
private def box12112_30_gram99_run0 : Option (Grid 12) := box12112_30_gram99_run0Rows.map Grid.ofRows
private theorem box12112_30_gram99_run0_eq : (box12112_30_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632)) = box12112_30_gram99_run0 := by decide +kernel

private theorem box12112_30_gram99_run : box12112_30_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632) = box12112_30_gram99_run0 :=
  box12112_30_gram99_run0_eq

private def box12112_30_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram99_run0 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram99_left : Option (Grid 12) := box12112_30_gram99_leftRows.map Grid.ofRows
private theorem box12112_30_gram99_left_eq : splitChild? row12112Orientation.signs box12112_30_gram99_run0 0 0 2 3 (41831480650853) false = box12112_30_gram99_left := by decide +kernel

private def box12112_30_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram99_run0 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram99_right : Option (Grid 12) := box12112_30_gram99_rightRows.map Grid.ofRows
private theorem box12112_30_gram99_right_eq : splitChild? row12112Orientation.signs box12112_30_gram99_run0 0 0 2 3 (41831480650853) true = box12112_30_gram99_right := by decide +kernel

private def box12112_30_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram99_left.bind (run row12112Orientation.signs 4 0x9172713272832130))).map Grid.toRows)
private def box12112_30_gram100_run0 : Option (Grid 12) := box12112_30_gram100_run0Rows.map Grid.ofRows
private theorem box12112_30_gram100_run0_eq : (box12112_30_gram99_left.bind (run row12112Orientation.signs 4 0x9172713272832130)) = box12112_30_gram100_run0 := by decide +kernel

private theorem box12112_30_gram100_run : box12112_30_gram99_left.bind (run row12112Orientation.signs 4 0x9172713272832130) = box12112_30_gram100_run0 :=
  box12112_30_gram100_run0_eq

private def box12112_30_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram100_run0 0 0 3 6 (-60312637288998) false).map Grid.toRows)
private def box12112_30_gram100_left : Option (Grid 12) := box12112_30_gram100_leftRows.map Grid.ofRows
private theorem box12112_30_gram100_left_eq : splitChild? row12112Orientation.signs box12112_30_gram100_run0 0 0 3 6 (-60312637288998) false = box12112_30_gram100_left := by decide +kernel

private def box12112_30_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram100_run0 0 0 3 6 (-60312637288998) true).map Grid.toRows)
private def box12112_30_gram100_right : Option (Grid 12) := box12112_30_gram100_rightRows.map Grid.ofRows
private theorem box12112_30_gram100_right_eq : splitChild? row12112Orientation.signs box12112_30_gram100_run0 0 0 3 6 (-60312637288998) true = box12112_30_gram100_right := by decide +kernel

private def box12112_30_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram100_left.bind (run row12112Orientation.signs 15 0x973272919721213072983296926391729362713292719276768372638632))).map Grid.toRows)
private def box12112_30_gram101_run0 : Option (Grid 12) := box12112_30_gram101_run0Rows.map Grid.ofRows
private theorem box12112_30_gram101_run0_eq : (box12112_30_gram100_left.bind (run row12112Orientation.signs 15 0x973272919721213072983296926391729362713292719276768372638632)) = box12112_30_gram101_run0 := by decide +kernel

private theorem box12112_30_gram101_run : box12112_30_gram100_left.bind (run row12112Orientation.signs 15 0x973272919721213072983296926391729362713292719276768372638632) = box12112_30_gram101_run0 :=
  box12112_30_gram101_run0_eq

def box12112_30_gram101 : Tree 12 := .close 15 0x973272919721213072983296926391729362713292719276768372638632
private theorem box12112_30_gram101_checked : box12112_30_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram100_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram101_run (by decide +kernel)

private def box12112_30_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram100_right.bind (run row12112Orientation.signs 4 0x7683867372636132))).map Grid.toRows)
private def box12112_30_gram102_run0 : Option (Grid 12) := box12112_30_gram102_run0Rows.map Grid.ofRows
private theorem box12112_30_gram102_run0_eq : (box12112_30_gram100_right.bind (run row12112Orientation.signs 4 0x7683867372636132)) = box12112_30_gram102_run0 := by decide +kernel

private theorem box12112_30_gram102_run : box12112_30_gram100_right.bind (run row12112Orientation.signs 4 0x7683867372636132) = box12112_30_gram102_run0 :=
  box12112_30_gram102_run0_eq

private def box12112_30_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram102_run0 0 0 2 8 (-149625240865760) false).map Grid.toRows)
private def box12112_30_gram102_left : Option (Grid 12) := box12112_30_gram102_leftRows.map Grid.ofRows
private theorem box12112_30_gram102_left_eq : splitChild? row12112Orientation.signs box12112_30_gram102_run0 0 0 2 8 (-149625240865760) false = box12112_30_gram102_left := by decide +kernel

private def box12112_30_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram102_run0 0 0 2 8 (-149625240865760) true).map Grid.toRows)
private def box12112_30_gram102_right : Option (Grid 12) := box12112_30_gram102_rightRows.map Grid.ofRows
private theorem box12112_30_gram102_right_eq : splitChild? row12112Orientation.signs box12112_30_gram102_run0 0 0 2 8 (-149625240865760) true = box12112_30_gram102_right := by decide +kernel

private def box12112_30_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram102_left.bind (run row12112Orientation.signs 32 0x9176768321637132619792867285869397839365653275985396956365325396936595826532927153969176216395826532927161979172713292867683728365828632))).map Grid.toRows)
private def box12112_30_gram103_run0 : Option (Grid 12) := box12112_30_gram103_run0Rows.map Grid.ofRows
private theorem box12112_30_gram103_run0_eq : (box12112_30_gram102_left.bind (run row12112Orientation.signs 32 0x9176768321637132619792867285869397839365653275985396956365325396936595826532927153969176216395826532927161979172713292867683728365828632)) = box12112_30_gram103_run0 := by decide +kernel

private def box12112_30_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram103_run0.bind (run row12112Orientation.signs 2 0x91767683))).map Grid.toRows)
private def box12112_30_gram103_run32 : Option (Grid 12) := box12112_30_gram103_run32Rows.map Grid.ofRows
private theorem box12112_30_gram103_run32_eq : (box12112_30_gram103_run0.bind (run row12112Orientation.signs 2 0x91767683)) = box12112_30_gram103_run32 := by decide +kernel

private theorem box12112_30_gram103_run : box12112_30_gram102_left.bind (run row12112Orientation.signs 34 0x9176768321637132619792867285869397839365653275985396956365325396936595826532927153969176216395826532927161979172713292867683728365828632) = box12112_30_gram103_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x9176768321637132619792867285869397839365653275985396956365325396936595826532927153969176216395826532927161979172713292867683728365828632 box12112_30_gram103_run0_eq (box12112_30_gram103_run32_eq)

private def box12112_30_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram103_run32 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram103_left : Option (Grid 12) := box12112_30_gram103_leftRows.map Grid.ofRows
private theorem box12112_30_gram103_left_eq : splitChild? row12112Orientation.signs box12112_30_gram103_run32 0 0 2 3 (35853926302227) false = box12112_30_gram103_left := by decide +kernel

private def box12112_30_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram103_run32 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram103_right : Option (Grid 12) := box12112_30_gram103_rightRows.map Grid.ofRows
private theorem box12112_30_gram103_right_eq : splitChild? row12112Orientation.signs box12112_30_gram103_run32 0 0 2 3 (35853926302227) true = box12112_30_gram103_right := by decide +kernel

private def box12112_30_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram103_left.bind (run row12112Orientation.signs 10 0x9721213072983296917692637132613292712130))).map Grid.toRows)
private def box12112_30_gram104_run0 : Option (Grid 12) := box12112_30_gram104_run0Rows.map Grid.ofRows
private theorem box12112_30_gram104_run0_eq : (box12112_30_gram103_left.bind (run row12112Orientation.signs 10 0x9721213072983296917692637132613292712130)) = box12112_30_gram104_run0 := by decide +kernel

private theorem box12112_30_gram104_run : box12112_30_gram103_left.bind (run row12112Orientation.signs 10 0x9721213072983296917692637132613292712130) = box12112_30_gram104_run0 :=
  box12112_30_gram104_run0_eq

def box12112_30_gram104 : Tree 12 := .close 10 0x9721213072983296917692637132613292712130
private theorem box12112_30_gram104_checked : box12112_30_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram103_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram104_run (by decide +kernel)

private def box12112_30_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram103_right.bind (run row12112Orientation.signs 1 0x3120))).map Grid.toRows)
private def box12112_30_gram105_run0 : Option (Grid 12) := box12112_30_gram105_run0Rows.map Grid.ofRows
private theorem box12112_30_gram105_run0_eq : (box12112_30_gram103_right.bind (run row12112Orientation.signs 1 0x3120)) = box12112_30_gram105_run0 := by decide +kernel

private theorem box12112_30_gram105_run : box12112_30_gram103_right.bind (run row12112Orientation.signs 1 0x3120) = box12112_30_gram105_run0 :=
  box12112_30_gram105_run0_eq

def box12112_30_gram105 : Tree 12 := .close 1 0x3120
private theorem box12112_30_gram105_checked : box12112_30_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram103_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram105_run (by decide +kernel)

def box12112_30_gram103 : Tree 12 := .split 34 0x9176768321637132619792867285869397839365653275985396956365325396936595826532927153969176216395826532927161979172713292867683728365828632 2 3 (35853926302227) box12112_30_gram104 box12112_30_gram105
private theorem box12112_30_gram103_checked : box12112_30_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram103_run box12112_30_gram103_left_eq box12112_30_gram103_right_eq box12112_30_gram104_checked box12112_30_gram105_checked

private def box12112_30_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram102_right.bind (run row12112Orientation.signs 6 0x936595826532927192767283))).map Grid.toRows)
private def box12112_30_gram106_run0 : Option (Grid 12) := box12112_30_gram106_run0Rows.map Grid.ofRows
private theorem box12112_30_gram106_run0_eq : (box12112_30_gram102_right.bind (run row12112Orientation.signs 6 0x936595826532927192767283)) = box12112_30_gram106_run0 := by decide +kernel

private theorem box12112_30_gram106_run : box12112_30_gram102_right.bind (run row12112Orientation.signs 6 0x936595826532927192767283) = box12112_30_gram106_run0 :=
  box12112_30_gram106_run0_eq

private def box12112_30_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram106_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram106_left : Option (Grid 12) := box12112_30_gram106_leftRows.map Grid.ofRows
private theorem box12112_30_gram106_left_eq : splitChild? row12112Orientation.signs box12112_30_gram106_run0 0 0 2 3 (35853926302227) false = box12112_30_gram106_left := by decide +kernel

private def box12112_30_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram106_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram106_right : Option (Grid 12) := box12112_30_gram106_rightRows.map Grid.ofRows
private theorem box12112_30_gram106_right_eq : splitChild? row12112Orientation.signs box12112_30_gram106_run0 0 0 2 3 (35853926302227) true = box12112_30_gram106_right := by decide +kernel

private def box12112_30_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram106_left.bind (run row12112Orientation.signs 10 0x9265659395639263958293629276928372835382))).map Grid.toRows)
private def box12112_30_gram107_run0 : Option (Grid 12) := box12112_30_gram107_run0Rows.map Grid.ofRows
private theorem box12112_30_gram107_run0_eq : (box12112_30_gram106_left.bind (run row12112Orientation.signs 10 0x9265659395639263958293629276928372835382)) = box12112_30_gram107_run0 := by decide +kernel

private theorem box12112_30_gram107_run : box12112_30_gram106_left.bind (run row12112Orientation.signs 10 0x9265659395639263958293629276928372835382) = box12112_30_gram107_run0 :=
  box12112_30_gram107_run0_eq

def box12112_30_gram107 : Tree 12 := .close 10 0x9265659395639263958293629276928372835382
private theorem box12112_30_gram107_checked : box12112_30_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram106_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram107_run (by decide +kernel)

private def box12112_30_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram106_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130))).map Grid.toRows)
private def box12112_30_gram108_run0 : Option (Grid 12) := box12112_30_gram108_run0Rows.map Grid.ofRows
private theorem box12112_30_gram108_run0_eq : (box12112_30_gram106_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130)) = box12112_30_gram108_run0 := by decide +kernel

private theorem box12112_30_gram108_run : box12112_30_gram106_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130) = box12112_30_gram108_run0 :=
  box12112_30_gram108_run0_eq

def box12112_30_gram108 : Tree 12 := .close 7 0x9286869392639362863292712130
private theorem box12112_30_gram108_checked : box12112_30_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram108_run (by decide +kernel)

def box12112_30_gram106 : Tree 12 := .split 6 0x936595826532927192767283 2 3 (35853926302227) box12112_30_gram107 box12112_30_gram108
private theorem box12112_30_gram106_checked : box12112_30_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram106_run box12112_30_gram106_left_eq box12112_30_gram106_right_eq box12112_30_gram107_checked box12112_30_gram108_checked

def box12112_30_gram102 : Tree 12 := .split 4 0x7683867372636132 2 8 (-149625240865760) box12112_30_gram103 box12112_30_gram106
private theorem box12112_30_gram102_checked : box12112_30_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram102_run box12112_30_gram102_left_eq box12112_30_gram102_right_eq box12112_30_gram103_checked box12112_30_gram106_checked

def box12112_30_gram100 : Tree 12 := .split 4 0x9172713272832130 3 6 (-60312637288998) box12112_30_gram101 box12112_30_gram102
private theorem box12112_30_gram100_checked : box12112_30_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram99_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram100_run box12112_30_gram100_left_eq box12112_30_gram100_right_eq box12112_30_gram101_checked box12112_30_gram102_checked

private def box12112_30_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram99_right.bind (run row12112Orientation.signs 10 0x6197719691767683917261728632713261322130))).map Grid.toRows)
private def box12112_30_gram109_run0 : Option (Grid 12) := box12112_30_gram109_run0Rows.map Grid.ofRows
private theorem box12112_30_gram109_run0_eq : (box12112_30_gram99_right.bind (run row12112Orientation.signs 10 0x6197719691767683917261728632713261322130)) = box12112_30_gram109_run0 := by decide +kernel

private theorem box12112_30_gram109_run : box12112_30_gram99_right.bind (run row12112Orientation.signs 10 0x6197719691767683917261728632713261322130) = box12112_30_gram109_run0 :=
  box12112_30_gram109_run0_eq

def box12112_30_gram109 : Tree 12 := .close 10 0x6197719691767683917261728632713261322130
private theorem box12112_30_gram109_checked : box12112_30_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram109_run (by decide +kernel)

def box12112_30_gram99 : Tree 12 := .split 5 0x61729286768372838632 2 3 (41831480650853) box12112_30_gram100 box12112_30_gram109
private theorem box12112_30_gram99_checked : box12112_30_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram98_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram99_run box12112_30_gram99_left_eq box12112_30_gram99_right_eq box12112_30_gram100_checked box12112_30_gram109_checked

private theorem box12112_30_gram110_run : box12112_30_gram98_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram98_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram98_right

private def box12112_30_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram98_right 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram110_left : Option (Grid 12) := box12112_30_gram110_leftRows.map Grid.ofRows
private theorem box12112_30_gram110_left_eq : splitChild? row12112Orientation.signs box12112_30_gram98_right 0 0 2 3 (41831480650853) false = box12112_30_gram110_left := by decide +kernel

private def box12112_30_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram98_right 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram110_right : Option (Grid 12) := box12112_30_gram110_rightRows.map Grid.ofRows
private theorem box12112_30_gram110_right_eq : splitChild? row12112Orientation.signs box12112_30_gram98_right 0 0 2 3 (41831480650853) true = box12112_30_gram110_right := by decide +kernel

private theorem box12112_30_gram111_run : box12112_30_gram110_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram110_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram110_left

private def box12112_30_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram110_left 0 0 3 6 (-60312637288998) false).map Grid.toRows)
private def box12112_30_gram111_left : Option (Grid 12) := box12112_30_gram111_leftRows.map Grid.ofRows
private theorem box12112_30_gram111_left_eq : splitChild? row12112Orientation.signs box12112_30_gram110_left 0 0 3 6 (-60312637288998) false = box12112_30_gram111_left := by decide +kernel

private def box12112_30_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram110_left 0 0 3 6 (-60312637288998) true).map Grid.toRows)
private def box12112_30_gram111_right : Option (Grid 12) := box12112_30_gram111_rightRows.map Grid.ofRows
private theorem box12112_30_gram111_right_eq : splitChild? row12112Orientation.signs box12112_30_gram110_left 0 0 3 6 (-60312637288998) true = box12112_30_gram111_right := by decide +kernel

private def box12112_30_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram111_left.bind (run row12112Orientation.signs 5 0x93659582928686326532))).map Grid.toRows)
private def box12112_30_gram112_run0 : Option (Grid 12) := box12112_30_gram112_run0Rows.map Grid.ofRows
private theorem box12112_30_gram112_run0_eq : (box12112_30_gram111_left.bind (run row12112Orientation.signs 5 0x93659582928686326532)) = box12112_30_gram112_run0 := by decide +kernel

private theorem box12112_30_gram112_run : box12112_30_gram111_left.bind (run row12112Orientation.signs 5 0x93659582928686326532) = box12112_30_gram112_run0 :=
  box12112_30_gram112_run0_eq

private def box12112_30_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram112_run0 0 0 2 8 (-129671917505112) false).map Grid.toRows)
private def box12112_30_gram112_left : Option (Grid 12) := box12112_30_gram112_leftRows.map Grid.ofRows
private theorem box12112_30_gram112_left_eq : splitChild? row12112Orientation.signs box12112_30_gram112_run0 0 0 2 8 (-129671917505112) false = box12112_30_gram112_left := by decide +kernel

private def box12112_30_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram112_run0 0 0 2 8 (-129671917505112) true).map Grid.toRows)
private def box12112_30_gram112_right : Option (Grid 12) := box12112_30_gram112_rightRows.map Grid.ofRows
private theorem box12112_30_gram112_right_eq : splitChild? row12112Orientation.signs box12112_30_gram112_run0 0 0 2 8 (-129671917505112) true = box12112_30_gram112_right := by decide +kernel

private def box12112_30_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram112_left.bind (run row12112Orientation.signs 10 0x9563958265329287938692767683728353828632))).map Grid.toRows)
private def box12112_30_gram113_run0 : Option (Grid 12) := box12112_30_gram113_run0Rows.map Grid.ofRows
private theorem box12112_30_gram113_run0_eq : (box12112_30_gram112_left.bind (run row12112Orientation.signs 10 0x9563958265329287938692767683728353828632)) = box12112_30_gram113_run0 := by decide +kernel

private theorem box12112_30_gram113_run : box12112_30_gram112_left.bind (run row12112Orientation.signs 10 0x9563958265329287938692767683728353828632) = box12112_30_gram113_run0 :=
  box12112_30_gram113_run0_eq

def box12112_30_gram113 : Tree 12 := .close 10 0x9563958265329287938692767683728353828632
private theorem box12112_30_gram113_checked : box12112_30_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram113_run (by decide +kernel)

private def box12112_30_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram112_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_30_gram114_run0 : Option (Grid 12) := box12112_30_gram114_run0Rows.map Grid.ofRows
private theorem box12112_30_gram114_run0_eq : (box12112_30_gram112_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_30_gram114_run0 := by decide +kernel

private theorem box12112_30_gram114_run : box12112_30_gram112_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_30_gram114_run0 :=
  box12112_30_gram114_run0_eq

def box12112_30_gram114 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_30_gram114_checked : box12112_30_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram114_run (by decide +kernel)

def box12112_30_gram112 : Tree 12 := .split 5 0x93659582928686326532 2 8 (-129671917505112) box12112_30_gram113 box12112_30_gram114
private theorem box12112_30_gram112_checked : box12112_30_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram112_run box12112_30_gram112_left_eq box12112_30_gram112_right_eq box12112_30_gram113_checked box12112_30_gram114_checked

private def box12112_30_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram111_right.bind (run row12112Orientation.signs 3 0x928686326532))).map Grid.toRows)
private def box12112_30_gram115_run0 : Option (Grid 12) := box12112_30_gram115_run0Rows.map Grid.ofRows
private theorem box12112_30_gram115_run0_eq : (box12112_30_gram111_right.bind (run row12112Orientation.signs 3 0x928686326532)) = box12112_30_gram115_run0 := by decide +kernel

private theorem box12112_30_gram115_run : box12112_30_gram111_right.bind (run row12112Orientation.signs 3 0x928686326532) = box12112_30_gram115_run0 :=
  box12112_30_gram115_run0_eq

private def box12112_30_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram115_run0 0 0 2 8 (-129671917505112) false).map Grid.toRows)
private def box12112_30_gram115_left : Option (Grid 12) := box12112_30_gram115_leftRows.map Grid.ofRows
private theorem box12112_30_gram115_left_eq : splitChild? row12112Orientation.signs box12112_30_gram115_run0 0 0 2 8 (-129671917505112) false = box12112_30_gram115_left := by decide +kernel

private def box12112_30_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram115_run0 0 0 2 8 (-129671917505112) true).map Grid.toRows)
private def box12112_30_gram115_right : Option (Grid 12) := box12112_30_gram115_rightRows.map Grid.ofRows
private theorem box12112_30_gram115_right_eq : splitChild? row12112Orientation.signs box12112_30_gram115_run0 0 0 2 8 (-129671917505112) true = box12112_30_gram115_right := by decide +kernel

private def box12112_30_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram115_left.bind (run row12112Orientation.signs 11 0x98628632829692639283938692869365958265828632))).map Grid.toRows)
private def box12112_30_gram116_run0 : Option (Grid 12) := box12112_30_gram116_run0Rows.map Grid.ofRows
private theorem box12112_30_gram116_run0_eq : (box12112_30_gram115_left.bind (run row12112Orientation.signs 11 0x98628632829692639283938692869365958265828632)) = box12112_30_gram116_run0 := by decide +kernel

private theorem box12112_30_gram116_run : box12112_30_gram115_left.bind (run row12112Orientation.signs 11 0x98628632829692639283938692869365958265828632) = box12112_30_gram116_run0 :=
  box12112_30_gram116_run0_eq

def box12112_30_gram116 : Tree 12 := .close 11 0x98628632829692639283938692869365958265828632
private theorem box12112_30_gram116_checked : box12112_30_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram116_run (by decide +kernel)

private def box12112_30_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram115_right.bind (run row12112Orientation.signs 13 0x9862865265989563926395829362928393626532928653828632))).map Grid.toRows)
private def box12112_30_gram117_run0 : Option (Grid 12) := box12112_30_gram117_run0Rows.map Grid.ofRows
private theorem box12112_30_gram117_run0_eq : (box12112_30_gram115_right.bind (run row12112Orientation.signs 13 0x9862865265989563926395829362928393626532928653828632)) = box12112_30_gram117_run0 := by decide +kernel

private theorem box12112_30_gram117_run : box12112_30_gram115_right.bind (run row12112Orientation.signs 13 0x9862865265989563926395829362928393626532928653828632) = box12112_30_gram117_run0 :=
  box12112_30_gram117_run0_eq

def box12112_30_gram117 : Tree 12 := .close 13 0x9862865265989563926395829362928393626532928653828632
private theorem box12112_30_gram117_checked : box12112_30_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram117_run (by decide +kernel)

def box12112_30_gram115 : Tree 12 := .split 3 0x928686326532 2 8 (-129671917505112) box12112_30_gram116 box12112_30_gram117
private theorem box12112_30_gram115_checked : box12112_30_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram115_run box12112_30_gram115_left_eq box12112_30_gram115_right_eq box12112_30_gram116_checked box12112_30_gram117_checked

def box12112_30_gram111 : Tree 12 := .split 0 0x0 3 6 (-60312637288998) box12112_30_gram112 box12112_30_gram115
private theorem box12112_30_gram111_checked : box12112_30_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram110_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram111_run box12112_30_gram111_left_eq box12112_30_gram111_right_eq box12112_30_gram112_checked box12112_30_gram115_checked

private def box12112_30_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram110_right.bind (run row12112Orientation.signs 3 0x713272832130))).map Grid.toRows)
private def box12112_30_gram118_run0 : Option (Grid 12) := box12112_30_gram118_run0Rows.map Grid.ofRows
private theorem box12112_30_gram118_run0_eq : (box12112_30_gram110_right.bind (run row12112Orientation.signs 3 0x713272832130)) = box12112_30_gram118_run0 := by decide +kernel

private theorem box12112_30_gram118_run : box12112_30_gram110_right.bind (run row12112Orientation.signs 3 0x713272832130) = box12112_30_gram118_run0 :=
  box12112_30_gram118_run0_eq

private def box12112_30_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram118_run0 0 0 3 6 (-60312637288998) false).map Grid.toRows)
private def box12112_30_gram118_left : Option (Grid 12) := box12112_30_gram118_leftRows.map Grid.ofRows
private theorem box12112_30_gram118_left_eq : splitChild? row12112Orientation.signs box12112_30_gram118_run0 0 0 3 6 (-60312637288998) false = box12112_30_gram118_left := by decide +kernel

private def box12112_30_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram118_run0 0 0 3 6 (-60312637288998) true).map Grid.toRows)
private def box12112_30_gram118_right : Option (Grid 12) := box12112_30_gram118_rightRows.map Grid.ofRows
private theorem box12112_30_gram118_right_eq : splitChild? row12112Orientation.signs box12112_30_gram118_run0 0 0 3 6 (-60312637288998) true = box12112_30_gram118_right := by decide +kernel

private def box12112_30_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram118_left.bind (run row12112Orientation.signs 6 0x829692639362927192868632))).map Grid.toRows)
private def box12112_30_gram119_run0 : Option (Grid 12) := box12112_30_gram119_run0Rows.map Grid.ofRows
private theorem box12112_30_gram119_run0_eq : (box12112_30_gram118_left.bind (run row12112Orientation.signs 6 0x829692639362927192868632)) = box12112_30_gram119_run0 := by decide +kernel

private theorem box12112_30_gram119_run : box12112_30_gram118_left.bind (run row12112Orientation.signs 6 0x829692639362927192868632) = box12112_30_gram119_run0 :=
  box12112_30_gram119_run0_eq

def box12112_30_gram119 : Tree 12 := .close 6 0x829692639362927192868632
private theorem box12112_30_gram119_checked : box12112_30_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram119_run (by decide +kernel)

private def box12112_30_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram118_right.bind (run row12112Orientation.signs 14 0x92769285768395628632829692639362927191729286863286736532))).map Grid.toRows)
private def box12112_30_gram120_run0 : Option (Grid 12) := box12112_30_gram120_run0Rows.map Grid.ofRows
private theorem box12112_30_gram120_run0_eq : (box12112_30_gram118_right.bind (run row12112Orientation.signs 14 0x92769285768395628632829692639362927191729286863286736532)) = box12112_30_gram120_run0 := by decide +kernel

private theorem box12112_30_gram120_run : box12112_30_gram118_right.bind (run row12112Orientation.signs 14 0x92769285768395628632829692639362927191729286863286736532) = box12112_30_gram120_run0 :=
  box12112_30_gram120_run0_eq

def box12112_30_gram120 : Tree 12 := .close 14 0x92769285768395628632829692639362927191729286863286736532
private theorem box12112_30_gram120_checked : box12112_30_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram118_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram120_run (by decide +kernel)

def box12112_30_gram118 : Tree 12 := .split 3 0x713272832130 3 6 (-60312637288998) box12112_30_gram119 box12112_30_gram120
private theorem box12112_30_gram118_checked : box12112_30_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram110_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram118_run box12112_30_gram118_left_eq box12112_30_gram118_right_eq box12112_30_gram119_checked box12112_30_gram120_checked

def box12112_30_gram110 : Tree 12 := .split 0 0x0 2 3 (41831480650853) box12112_30_gram111 box12112_30_gram118
private theorem box12112_30_gram110_checked : box12112_30_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram98_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram110_run box12112_30_gram110_left_eq box12112_30_gram110_right_eq box12112_30_gram111_checked box12112_30_gram118_checked

def box12112_30_gram98 : Tree 12 := .split 3 0x867372636130 2 8 (-139648579185436) box12112_30_gram99 box12112_30_gram110
theorem box12112_30_gram98_checked : box12112_30_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram98_run box12112_30_gram98_left_eq box12112_30_gram98_right_eq box12112_30_gram99_checked box12112_30_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
