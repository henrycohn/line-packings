module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130))).map Grid.toRows)
private def box12112_31_gram98_run0 : Option (Grid 12) := box12112_31_gram98_run0Rows.map Grid.ofRows
private theorem box12112_31_gram98_run0_eq : (box12112_31_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130)) = box12112_31_gram98_run0 := by decide +kernel

private theorem box12112_31_gram98_run : box12112_31_gram97_left.bind (run row12112Orientation.signs 3 0x867372636130) = box12112_31_gram98_run0 :=
  box12112_31_gram98_run0_eq

private def box12112_31_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram98_run0 0 0 2 8 (-139655486737192) false).map Grid.toRows)
private def box12112_31_gram98_left : Option (Grid 12) := box12112_31_gram98_leftRows.map Grid.ofRows
private theorem box12112_31_gram98_left_eq : splitChild? row12112Orientation.signs box12112_31_gram98_run0 0 0 2 8 (-139655486737192) false = box12112_31_gram98_left := by decide +kernel

private def box12112_31_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram98_run0 0 0 2 8 (-139655486737192) true).map Grid.toRows)
private def box12112_31_gram98_right : Option (Grid 12) := box12112_31_gram98_rightRows.map Grid.ofRows
private theorem box12112_31_gram98_right_eq : splitChild? row12112Orientation.signs box12112_31_gram98_run0 0 0 2 8 (-139655486737192) true = box12112_31_gram98_right := by decide +kernel

private def box12112_31_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632))).map Grid.toRows)
private def box12112_31_gram99_run0 : Option (Grid 12) := box12112_31_gram99_run0Rows.map Grid.ofRows
private theorem box12112_31_gram99_run0_eq : (box12112_31_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632)) = box12112_31_gram99_run0 := by decide +kernel

private theorem box12112_31_gram99_run : box12112_31_gram98_left.bind (run row12112Orientation.signs 5 0x61729286768372838632) = box12112_31_gram99_run0 :=
  box12112_31_gram99_run0_eq

private def box12112_31_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram99_run0 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram99_left : Option (Grid 12) := box12112_31_gram99_leftRows.map Grid.ofRows
private theorem box12112_31_gram99_left_eq : splitChild? row12112Orientation.signs box12112_31_gram99_run0 0 0 2 3 (42237112476109) false = box12112_31_gram99_left := by decide +kernel

private def box12112_31_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram99_run0 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram99_right : Option (Grid 12) := box12112_31_gram99_rightRows.map Grid.ofRows
private theorem box12112_31_gram99_right_eq : splitChild? row12112Orientation.signs box12112_31_gram99_run0 0 0 2 3 (42237112476109) true = box12112_31_gram99_right := by decide +kernel

private def box12112_31_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram99_left.bind (run row12112Orientation.signs 6 0x917292767632713272832130))).map Grid.toRows)
private def box12112_31_gram100_run0 : Option (Grid 12) := box12112_31_gram100_run0Rows.map Grid.ofRows
private theorem box12112_31_gram100_run0_eq : (box12112_31_gram99_left.bind (run row12112Orientation.signs 6 0x917292767632713272832130)) = box12112_31_gram100_run0 := by decide +kernel

private theorem box12112_31_gram100_run : box12112_31_gram99_left.bind (run row12112Orientation.signs 6 0x917292767632713272832130) = box12112_31_gram100_run0 :=
  box12112_31_gram100_run0_eq

private def box12112_31_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram100_run0 0 0 3 6 (-59778102485298) false).map Grid.toRows)
private def box12112_31_gram100_left : Option (Grid 12) := box12112_31_gram100_leftRows.map Grid.ofRows
private theorem box12112_31_gram100_left_eq : splitChild? row12112Orientation.signs box12112_31_gram100_run0 0 0 3 6 (-59778102485298) false = box12112_31_gram100_left := by decide +kernel

private def box12112_31_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram100_run0 0 0 3 6 (-59778102485298) true).map Grid.toRows)
private def box12112_31_gram100_right : Option (Grid 12) := box12112_31_gram100_rightRows.map Grid.ofRows
private theorem box12112_31_gram100_right_eq : splitChild? row12112Orientation.signs box12112_31_gram100_run0 0 0 3 6 (-59778102485298) true = box12112_31_gram100_right := by decide +kernel

private def box12112_31_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram100_left.bind (run row12112Orientation.signs 10 0x3296926393629271927691767683726386326132))).map Grid.toRows)
private def box12112_31_gram101_run0 : Option (Grid 12) := box12112_31_gram101_run0Rows.map Grid.ofRows
private theorem box12112_31_gram101_run0_eq : (box12112_31_gram100_left.bind (run row12112Orientation.signs 10 0x3296926393629271927691767683726386326132)) = box12112_31_gram101_run0 := by decide +kernel

private theorem box12112_31_gram101_run : box12112_31_gram100_left.bind (run row12112Orientation.signs 10 0x3296926393629271927691767683726386326132) = box12112_31_gram101_run0 :=
  box12112_31_gram101_run0_eq

def box12112_31_gram101 : Tree 12 := .close 10 0x3296926393629271927691767683726386326132
private theorem box12112_31_gram101_checked : box12112_31_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram100_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram101_run (by decide +kernel)

private def box12112_31_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram100_right.bind (run row12112Orientation.signs 3 0x768372636132))).map Grid.toRows)
private def box12112_31_gram102_run0 : Option (Grid 12) := box12112_31_gram102_run0Rows.map Grid.ofRows
private theorem box12112_31_gram102_run0_eq : (box12112_31_gram100_right.bind (run row12112Orientation.signs 3 0x768372636132)) = box12112_31_gram102_run0 := by decide +kernel

private theorem box12112_31_gram102_run : box12112_31_gram100_right.bind (run row12112Orientation.signs 3 0x768372636132) = box12112_31_gram102_run0 :=
  box12112_31_gram102_run0_eq

private def box12112_31_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram102_run0 0 0 2 8 (-149451989661431) false).map Grid.toRows)
private def box12112_31_gram102_left : Option (Grid 12) := box12112_31_gram102_leftRows.map Grid.ofRows
private theorem box12112_31_gram102_left_eq : splitChild? row12112Orientation.signs box12112_31_gram102_run0 0 0 2 8 (-149451989661431) false = box12112_31_gram102_left := by decide +kernel

private def box12112_31_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram102_run0 0 0 2 8 (-149451989661431) true).map Grid.toRows)
private def box12112_31_gram102_right : Option (Grid 12) := box12112_31_gram102_rightRows.map Grid.ofRows
private theorem box12112_31_gram102_right_eq : splitChild? row12112Orientation.signs box12112_31_gram102_run0 0 0 2 8 (-149451989661431) true = box12112_31_gram102_right := by decide +kernel

private def box12112_31_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram102_left.bind (run row12112Orientation.signs 7 0x6197713292869176768372838632))).map Grid.toRows)
private def box12112_31_gram103_run0 : Option (Grid 12) := box12112_31_gram103_run0Rows.map Grid.ofRows
private theorem box12112_31_gram103_run0_eq : (box12112_31_gram102_left.bind (run row12112Orientation.signs 7 0x6197713292869176768372838632)) = box12112_31_gram103_run0 := by decide +kernel

private theorem box12112_31_gram103_run : box12112_31_gram102_left.bind (run row12112Orientation.signs 7 0x6197713292869176768372838632) = box12112_31_gram103_run0 :=
  box12112_31_gram103_run0_eq

private def box12112_31_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram103_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram103_left : Option (Grid 12) := box12112_31_gram103_leftRows.map Grid.ofRows
private theorem box12112_31_gram103_left_eq : splitChild? row12112Orientation.signs box12112_31_gram103_run0 0 0 2 3 (36331608302049) false = box12112_31_gram103_left := by decide +kernel

private def box12112_31_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram103_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram103_right : Option (Grid 12) := box12112_31_gram103_rightRows.map Grid.ofRows
private theorem box12112_31_gram103_right_eq : splitChild? row12112Orientation.signs box12112_31_gram103_run0 0 0 2 3 (36331608302049) true = box12112_31_gram103_right := by decide +kernel

private def box12112_31_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram103_left.bind (run row12112Orientation.signs 21 0x329692639271917692659783956395827632653271329271539693657283216395826532713292712130))).map Grid.toRows)
private def box12112_31_gram104_run0 : Option (Grid 12) := box12112_31_gram104_run0Rows.map Grid.ofRows
private theorem box12112_31_gram104_run0_eq : (box12112_31_gram103_left.bind (run row12112Orientation.signs 21 0x329692639271917692659783956395827632653271329271539693657283216395826532713292712130)) = box12112_31_gram104_run0 := by decide +kernel

private theorem box12112_31_gram104_run : box12112_31_gram103_left.bind (run row12112Orientation.signs 21 0x329692639271917692659783956395827632653271329271539693657283216395826532713292712130) = box12112_31_gram104_run0 :=
  box12112_31_gram104_run0_eq

def box12112_31_gram104 : Tree 12 := .close 21 0x329692639271917692659783956395827632653271329271539693657283216395826532713292712130
private theorem box12112_31_gram104_checked : box12112_31_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram103_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram104_run (by decide +kernel)

private def box12112_31_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram103_right.bind (run row12112Orientation.signs 2 0x63212130))).map Grid.toRows)
private def box12112_31_gram105_run0 : Option (Grid 12) := box12112_31_gram105_run0Rows.map Grid.ofRows
private theorem box12112_31_gram105_run0_eq : (box12112_31_gram103_right.bind (run row12112Orientation.signs 2 0x63212130)) = box12112_31_gram105_run0 := by decide +kernel

private theorem box12112_31_gram105_run : box12112_31_gram103_right.bind (run row12112Orientation.signs 2 0x63212130) = box12112_31_gram105_run0 :=
  box12112_31_gram105_run0_eq

def box12112_31_gram105 : Tree 12 := .close 2 0x63212130
private theorem box12112_31_gram105_checked : box12112_31_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram103_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram105_run (by decide +kernel)

def box12112_31_gram103 : Tree 12 := .split 7 0x6197713292869176768372838632 2 3 (36331608302049) box12112_31_gram104 box12112_31_gram105
private theorem box12112_31_gram103_checked : box12112_31_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram102_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram103_run box12112_31_gram103_left_eq box12112_31_gram103_right_eq box12112_31_gram104_checked box12112_31_gram105_checked

private def box12112_31_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram102_right.bind (run row12112Orientation.signs 6 0x936595826532927192767283))).map Grid.toRows)
private def box12112_31_gram106_run0 : Option (Grid 12) := box12112_31_gram106_run0Rows.map Grid.ofRows
private theorem box12112_31_gram106_run0_eq : (box12112_31_gram102_right.bind (run row12112Orientation.signs 6 0x936595826532927192767283)) = box12112_31_gram106_run0 := by decide +kernel

private theorem box12112_31_gram106_run : box12112_31_gram102_right.bind (run row12112Orientation.signs 6 0x936595826532927192767283) = box12112_31_gram106_run0 :=
  box12112_31_gram106_run0_eq

private def box12112_31_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram106_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram106_left : Option (Grid 12) := box12112_31_gram106_leftRows.map Grid.ofRows
private theorem box12112_31_gram106_left_eq : splitChild? row12112Orientation.signs box12112_31_gram106_run0 0 0 2 3 (36331608302049) false = box12112_31_gram106_left := by decide +kernel

private def box12112_31_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram106_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram106_right : Option (Grid 12) := box12112_31_gram106_rightRows.map Grid.ofRows
private theorem box12112_31_gram106_right_eq : splitChild? row12112Orientation.signs box12112_31_gram106_run0 0 0 2 3 (36331608302049) true = box12112_31_gram106_right := by decide +kernel

private def box12112_31_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram106_left.bind (run row12112Orientation.signs 10 0x9265659395639263958293629276928372835382))).map Grid.toRows)
private def box12112_31_gram107_run0 : Option (Grid 12) := box12112_31_gram107_run0Rows.map Grid.ofRows
private theorem box12112_31_gram107_run0_eq : (box12112_31_gram106_left.bind (run row12112Orientation.signs 10 0x9265659395639263958293629276928372835382)) = box12112_31_gram107_run0 := by decide +kernel

private theorem box12112_31_gram107_run : box12112_31_gram106_left.bind (run row12112Orientation.signs 10 0x9265659395639263958293629276928372835382) = box12112_31_gram107_run0 :=
  box12112_31_gram107_run0_eq

def box12112_31_gram107 : Tree 12 := .close 10 0x9265659395639263958293629276928372835382
private theorem box12112_31_gram107_checked : box12112_31_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram106_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram107_run (by decide +kernel)

private def box12112_31_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram106_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130))).map Grid.toRows)
private def box12112_31_gram108_run0 : Option (Grid 12) := box12112_31_gram108_run0Rows.map Grid.ofRows
private theorem box12112_31_gram108_run0_eq : (box12112_31_gram106_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130)) = box12112_31_gram108_run0 := by decide +kernel

private theorem box12112_31_gram108_run : box12112_31_gram106_right.bind (run row12112Orientation.signs 7 0x9286869392639362863292712130) = box12112_31_gram108_run0 :=
  box12112_31_gram108_run0_eq

def box12112_31_gram108 : Tree 12 := .close 7 0x9286869392639362863292712130
private theorem box12112_31_gram108_checked : box12112_31_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram106_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram108_run (by decide +kernel)

def box12112_31_gram106 : Tree 12 := .split 6 0x936595826532927192767283 2 3 (36331608302049) box12112_31_gram107 box12112_31_gram108
private theorem box12112_31_gram106_checked : box12112_31_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram106_run box12112_31_gram106_left_eq box12112_31_gram106_right_eq box12112_31_gram107_checked box12112_31_gram108_checked

def box12112_31_gram102 : Tree 12 := .split 3 0x768372636132 2 8 (-149451989661431) box12112_31_gram103 box12112_31_gram106
private theorem box12112_31_gram102_checked : box12112_31_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram102_run box12112_31_gram102_left_eq box12112_31_gram102_right_eq box12112_31_gram103_checked box12112_31_gram106_checked

def box12112_31_gram100 : Tree 12 := .split 6 0x917292767632713272832130 3 6 (-59778102485298) box12112_31_gram101 box12112_31_gram102
private theorem box12112_31_gram100_checked : box12112_31_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram99_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram100_run box12112_31_gram100_left_eq box12112_31_gram100_right_eq box12112_31_gram101_checked box12112_31_gram102_checked

private def box12112_31_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram99_right.bind (run row12112Orientation.signs 9 0x619771969176768391728632713261322130))).map Grid.toRows)
private def box12112_31_gram109_run0 : Option (Grid 12) := box12112_31_gram109_run0Rows.map Grid.ofRows
private theorem box12112_31_gram109_run0_eq : (box12112_31_gram99_right.bind (run row12112Orientation.signs 9 0x619771969176768391728632713261322130)) = box12112_31_gram109_run0 := by decide +kernel

private theorem box12112_31_gram109_run : box12112_31_gram99_right.bind (run row12112Orientation.signs 9 0x619771969176768391728632713261322130) = box12112_31_gram109_run0 :=
  box12112_31_gram109_run0_eq

def box12112_31_gram109 : Tree 12 := .close 9 0x619771969176768391728632713261322130
private theorem box12112_31_gram109_checked : box12112_31_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram109_run (by decide +kernel)

def box12112_31_gram99 : Tree 12 := .split 5 0x61729286768372838632 2 3 (42237112476109) box12112_31_gram100 box12112_31_gram109
private theorem box12112_31_gram99_checked : box12112_31_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram98_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram99_run box12112_31_gram99_left_eq box12112_31_gram99_right_eq box12112_31_gram100_checked box12112_31_gram109_checked

private theorem box12112_31_gram110_run : box12112_31_gram98_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram98_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram98_right

private def box12112_31_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram98_right 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram110_left : Option (Grid 12) := box12112_31_gram110_leftRows.map Grid.ofRows
private theorem box12112_31_gram110_left_eq : splitChild? row12112Orientation.signs box12112_31_gram98_right 0 0 2 3 (42237112476109) false = box12112_31_gram110_left := by decide +kernel

private def box12112_31_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram98_right 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram110_right : Option (Grid 12) := box12112_31_gram110_rightRows.map Grid.ofRows
private theorem box12112_31_gram110_right_eq : splitChild? row12112Orientation.signs box12112_31_gram98_right 0 0 2 3 (42237112476109) true = box12112_31_gram110_right := by decide +kernel

private theorem box12112_31_gram111_run : box12112_31_gram110_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram110_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram110_left

private def box12112_31_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram110_left 0 0 3 6 (-59778102485298) false).map Grid.toRows)
private def box12112_31_gram111_left : Option (Grid 12) := box12112_31_gram111_leftRows.map Grid.ofRows
private theorem box12112_31_gram111_left_eq : splitChild? row12112Orientation.signs box12112_31_gram110_left 0 0 3 6 (-59778102485298) false = box12112_31_gram111_left := by decide +kernel

private def box12112_31_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram110_left 0 0 3 6 (-59778102485298) true).map Grid.toRows)
private def box12112_31_gram111_right : Option (Grid 12) := box12112_31_gram111_rightRows.map Grid.ofRows
private theorem box12112_31_gram111_right_eq : splitChild? row12112Orientation.signs box12112_31_gram110_left 0 0 3 6 (-59778102485298) true = box12112_31_gram111_right := by decide +kernel

private def box12112_31_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram111_left.bind (run row12112Orientation.signs 5 0x93659586928686326532))).map Grid.toRows)
private def box12112_31_gram112_run0 : Option (Grid 12) := box12112_31_gram112_run0Rows.map Grid.ofRows
private theorem box12112_31_gram112_run0_eq : (box12112_31_gram111_left.bind (run row12112Orientation.signs 5 0x93659586928686326532)) = box12112_31_gram112_run0 := by decide +kernel

private theorem box12112_31_gram112_run : box12112_31_gram111_left.bind (run row12112Orientation.signs 5 0x93659586928686326532) = box12112_31_gram112_run0 :=
  box12112_31_gram112_run0_eq

private def box12112_31_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram112_run0 0 0 2 8 (-129858983812954) false).map Grid.toRows)
private def box12112_31_gram112_left : Option (Grid 12) := box12112_31_gram112_leftRows.map Grid.ofRows
private theorem box12112_31_gram112_left_eq : splitChild? row12112Orientation.signs box12112_31_gram112_run0 0 0 2 8 (-129858983812954) false = box12112_31_gram112_left := by decide +kernel

private def box12112_31_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram112_run0 0 0 2 8 (-129858983812954) true).map Grid.toRows)
private def box12112_31_gram112_right : Option (Grid 12) := box12112_31_gram112_rightRows.map Grid.ofRows
private theorem box12112_31_gram112_right_eq : splitChild? row12112Orientation.signs box12112_31_gram112_run0 0 0 2 8 (-129858983812954) true = box12112_31_gram112_right := by decide +kernel

private def box12112_31_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram112_left.bind (run row12112Orientation.signs 13 0x9563958293826532639892879276936576837283958253828632))).map Grid.toRows)
private def box12112_31_gram113_run0 : Option (Grid 12) := box12112_31_gram113_run0Rows.map Grid.ofRows
private theorem box12112_31_gram113_run0_eq : (box12112_31_gram112_left.bind (run row12112Orientation.signs 13 0x9563958293826532639892879276936576837283958253828632)) = box12112_31_gram113_run0 := by decide +kernel

private theorem box12112_31_gram113_run : box12112_31_gram112_left.bind (run row12112Orientation.signs 13 0x9563958293826532639892879276936576837283958253828632) = box12112_31_gram113_run0 :=
  box12112_31_gram113_run0_eq

def box12112_31_gram113 : Tree 12 := .close 13 0x9563958293826532639892879276936576837283958253828632
private theorem box12112_31_gram113_checked : box12112_31_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram112_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram113_run (by decide +kernel)

private def box12112_31_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram112_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_31_gram114_run0 : Option (Grid 12) := box12112_31_gram114_run0Rows.map Grid.ofRows
private theorem box12112_31_gram114_run0_eq : (box12112_31_gram112_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_31_gram114_run0 := by decide +kernel

private theorem box12112_31_gram114_run : box12112_31_gram112_right.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_31_gram114_run0 :=
  box12112_31_gram114_run0_eq

def box12112_31_gram114 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_31_gram114_checked : box12112_31_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram112_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram114_run (by decide +kernel)

def box12112_31_gram112 : Tree 12 := .split 5 0x93659586928686326532 2 8 (-129858983812954) box12112_31_gram113 box12112_31_gram114
private theorem box12112_31_gram112_checked : box12112_31_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram111_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram112_run box12112_31_gram112_left_eq box12112_31_gram112_right_eq box12112_31_gram113_checked box12112_31_gram114_checked

private def box12112_31_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram111_right.bind (run row12112Orientation.signs 3 0x928686326532))).map Grid.toRows)
private def box12112_31_gram115_run0 : Option (Grid 12) := box12112_31_gram115_run0Rows.map Grid.ofRows
private theorem box12112_31_gram115_run0_eq : (box12112_31_gram111_right.bind (run row12112Orientation.signs 3 0x928686326532)) = box12112_31_gram115_run0 := by decide +kernel

private theorem box12112_31_gram115_run : box12112_31_gram111_right.bind (run row12112Orientation.signs 3 0x928686326532) = box12112_31_gram115_run0 :=
  box12112_31_gram115_run0_eq

private def box12112_31_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram115_run0 0 0 2 8 (-129858983812954) false).map Grid.toRows)
private def box12112_31_gram115_left : Option (Grid 12) := box12112_31_gram115_leftRows.map Grid.ofRows
private theorem box12112_31_gram115_left_eq : splitChild? row12112Orientation.signs box12112_31_gram115_run0 0 0 2 8 (-129858983812954) false = box12112_31_gram115_left := by decide +kernel

private def box12112_31_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram115_run0 0 0 2 8 (-129858983812954) true).map Grid.toRows)
private def box12112_31_gram115_right : Option (Grid 12) := box12112_31_gram115_rightRows.map Grid.ofRows
private theorem box12112_31_gram115_right_eq : splitChild? row12112Orientation.signs box12112_31_gram115_run0 0 0 2 8 (-129858983812954) true = box12112_31_gram115_right := by decide +kernel

private def box12112_31_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram115_left.bind (run row12112Orientation.signs 11 0x98628632829692639283938692869365958265828632))).map Grid.toRows)
private def box12112_31_gram116_run0 : Option (Grid 12) := box12112_31_gram116_run0Rows.map Grid.ofRows
private theorem box12112_31_gram116_run0_eq : (box12112_31_gram115_left.bind (run row12112Orientation.signs 11 0x98628632829692639283938692869365958265828632)) = box12112_31_gram116_run0 := by decide +kernel

private theorem box12112_31_gram116_run : box12112_31_gram115_left.bind (run row12112Orientation.signs 11 0x98628632829692639283938692869365958265828632) = box12112_31_gram116_run0 :=
  box12112_31_gram116_run0_eq

def box12112_31_gram116 : Tree 12 := .close 11 0x98628632829692639283938692869365958265828632
private theorem box12112_31_gram116_checked : box12112_31_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram116_run (by decide +kernel)

private def box12112_31_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram115_right.bind (run row12112Orientation.signs 16 0x9862863282969286928595639582936292836532928793657283958253828632))).map Grid.toRows)
private def box12112_31_gram117_run0 : Option (Grid 12) := box12112_31_gram117_run0Rows.map Grid.ofRows
private theorem box12112_31_gram117_run0_eq : (box12112_31_gram115_right.bind (run row12112Orientation.signs 16 0x9862863282969286928595639582936292836532928793657283958253828632)) = box12112_31_gram117_run0 := by decide +kernel

private theorem box12112_31_gram117_run : box12112_31_gram115_right.bind (run row12112Orientation.signs 16 0x9862863282969286928595639582936292836532928793657283958253828632) = box12112_31_gram117_run0 :=
  box12112_31_gram117_run0_eq

def box12112_31_gram117 : Tree 12 := .close 16 0x9862863282969286928595639582936292836532928793657283958253828632
private theorem box12112_31_gram117_checked : box12112_31_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram115_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram117_run (by decide +kernel)

def box12112_31_gram115 : Tree 12 := .split 3 0x928686326532 2 8 (-129858983812954) box12112_31_gram116 box12112_31_gram117
private theorem box12112_31_gram115_checked : box12112_31_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram111_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram115_run box12112_31_gram115_left_eq box12112_31_gram115_right_eq box12112_31_gram116_checked box12112_31_gram117_checked

def box12112_31_gram111 : Tree 12 := .split 0 0x0 3 6 (-59778102485298) box12112_31_gram112 box12112_31_gram115
private theorem box12112_31_gram111_checked : box12112_31_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram110_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram111_run box12112_31_gram111_left_eq box12112_31_gram111_right_eq box12112_31_gram112_checked box12112_31_gram115_checked

private def box12112_31_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram110_right.bind (run row12112Orientation.signs 3 0x713272832130))).map Grid.toRows)
private def box12112_31_gram118_run0 : Option (Grid 12) := box12112_31_gram118_run0Rows.map Grid.ofRows
private theorem box12112_31_gram118_run0_eq : (box12112_31_gram110_right.bind (run row12112Orientation.signs 3 0x713272832130)) = box12112_31_gram118_run0 := by decide +kernel

private theorem box12112_31_gram118_run : box12112_31_gram110_right.bind (run row12112Orientation.signs 3 0x713272832130) = box12112_31_gram118_run0 :=
  box12112_31_gram118_run0_eq

private def box12112_31_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram118_run0 0 0 3 6 (-59778102485298) false).map Grid.toRows)
private def box12112_31_gram118_left : Option (Grid 12) := box12112_31_gram118_leftRows.map Grid.ofRows
private theorem box12112_31_gram118_left_eq : splitChild? row12112Orientation.signs box12112_31_gram118_run0 0 0 3 6 (-59778102485298) false = box12112_31_gram118_left := by decide +kernel

private def box12112_31_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram118_run0 0 0 3 6 (-59778102485298) true).map Grid.toRows)
private def box12112_31_gram118_right : Option (Grid 12) := box12112_31_gram118_rightRows.map Grid.ofRows
private theorem box12112_31_gram118_right_eq : splitChild? row12112Orientation.signs box12112_31_gram118_run0 0 0 3 6 (-59778102485298) true = box12112_31_gram118_right := by decide +kernel

private def box12112_31_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram118_left.bind (run row12112Orientation.signs 6 0x829692639362927192868632))).map Grid.toRows)
private def box12112_31_gram119_run0 : Option (Grid 12) := box12112_31_gram119_run0Rows.map Grid.ofRows
private theorem box12112_31_gram119_run0_eq : (box12112_31_gram118_left.bind (run row12112Orientation.signs 6 0x829692639362927192868632)) = box12112_31_gram119_run0 := by decide +kernel

private theorem box12112_31_gram119_run : box12112_31_gram118_left.bind (run row12112Orientation.signs 6 0x829692639362927192868632) = box12112_31_gram119_run0 :=
  box12112_31_gram119_run0_eq

def box12112_31_gram119 : Tree 12 := .close 6 0x829692639362927192868632
private theorem box12112_31_gram119_checked : box12112_31_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram119_run (by decide +kernel)

private def box12112_31_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram118_right.bind (run row12112Orientation.signs 7 0x9172936292719286863286736132))).map Grid.toRows)
private def box12112_31_gram120_run0 : Option (Grid 12) := box12112_31_gram120_run0Rows.map Grid.ofRows
private theorem box12112_31_gram120_run0_eq : (box12112_31_gram118_right.bind (run row12112Orientation.signs 7 0x9172936292719286863286736132)) = box12112_31_gram120_run0 := by decide +kernel

private theorem box12112_31_gram120_run : box12112_31_gram118_right.bind (run row12112Orientation.signs 7 0x9172936292719286863286736132) = box12112_31_gram120_run0 :=
  box12112_31_gram120_run0_eq

private def box12112_31_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram120_run0 0 0 2 8 (-129858983812954) false).map Grid.toRows)
private def box12112_31_gram120_left : Option (Grid 12) := box12112_31_gram120_leftRows.map Grid.ofRows
private theorem box12112_31_gram120_left_eq : splitChild? row12112Orientation.signs box12112_31_gram120_run0 0 0 2 8 (-129858983812954) false = box12112_31_gram120_left := by decide +kernel

private def box12112_31_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram120_run0 0 0 2 8 (-129858983812954) true).map Grid.toRows)
private def box12112_31_gram120_right : Option (Grid 12) := box12112_31_gram120_rightRows.map Grid.ofRows
private theorem box12112_31_gram120_right_eq : splitChild? row12112Orientation.signs box12112_31_gram120_run0 0 0 2 8 (-129858983812954) true = box12112_31_gram120_right := by decide +kernel

private def box12112_31_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram120_left.bind (run row12112Orientation.signs 12 0x928686939263936292719276917676837283918386328132))).map Grid.toRows)
private def box12112_31_gram121_run0 : Option (Grid 12) := box12112_31_gram121_run0Rows.map Grid.ofRows
private theorem box12112_31_gram121_run0_eq : (box12112_31_gram120_left.bind (run row12112Orientation.signs 12 0x928686939263936292719276917676837283918386328132)) = box12112_31_gram121_run0 := by decide +kernel

private theorem box12112_31_gram121_run : box12112_31_gram120_left.bind (run row12112Orientation.signs 12 0x928686939263936292719276917676837283918386328132) = box12112_31_gram121_run0 :=
  box12112_31_gram121_run0_eq

def box12112_31_gram121 : Tree 12 := .close 12 0x928686939263936292719276917676837283918386328132
private theorem box12112_31_gram121_checked : box12112_31_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram121_run (by decide +kernel)

private def box12112_31_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram120_right.bind (run row12112Orientation.signs 5 0x82969263936292719286))).map Grid.toRows)
private def box12112_31_gram122_run0 : Option (Grid 12) := box12112_31_gram122_run0Rows.map Grid.ofRows
private theorem box12112_31_gram122_run0_eq : (box12112_31_gram120_right.bind (run row12112Orientation.signs 5 0x82969263936292719286)) = box12112_31_gram122_run0 := by decide +kernel

private theorem box12112_31_gram122_run : box12112_31_gram120_right.bind (run row12112Orientation.signs 5 0x82969263936292719286) = box12112_31_gram122_run0 :=
  box12112_31_gram122_run0_eq

def box12112_31_gram122 : Tree 12 := .close 5 0x82969263936292719286
private theorem box12112_31_gram122_checked : box12112_31_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram120_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram122_run (by decide +kernel)

def box12112_31_gram120 : Tree 12 := .split 7 0x9172936292719286863286736132 2 8 (-129858983812954) box12112_31_gram121 box12112_31_gram122
private theorem box12112_31_gram120_checked : box12112_31_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram120_run box12112_31_gram120_left_eq box12112_31_gram120_right_eq box12112_31_gram121_checked box12112_31_gram122_checked

def box12112_31_gram118 : Tree 12 := .split 3 0x713272832130 3 6 (-59778102485298) box12112_31_gram119 box12112_31_gram120
private theorem box12112_31_gram118_checked : box12112_31_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram110_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram118_run box12112_31_gram118_left_eq box12112_31_gram118_right_eq box12112_31_gram119_checked box12112_31_gram120_checked

def box12112_31_gram110 : Tree 12 := .split 0 0x0 2 3 (42237112476109) box12112_31_gram111 box12112_31_gram118
private theorem box12112_31_gram110_checked : box12112_31_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram98_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram110_run box12112_31_gram110_left_eq box12112_31_gram110_right_eq box12112_31_gram111_checked box12112_31_gram118_checked

def box12112_31_gram98 : Tree 12 := .split 3 0x867372636130 2 8 (-139655486737192) box12112_31_gram99 box12112_31_gram110
theorem box12112_31_gram98_checked : box12112_31_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram98_run box12112_31_gram98_left_eq box12112_31_gram98_right_eq box12112_31_gram99_checked box12112_31_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
