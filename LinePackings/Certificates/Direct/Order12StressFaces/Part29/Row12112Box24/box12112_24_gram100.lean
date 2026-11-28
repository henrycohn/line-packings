module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram99_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_24_gram100_run0 : Option (Grid 12) := box12112_24_gram100_run0Rows.map Grid.ofRows
private theorem box12112_24_gram100_run0_eq : (box12112_24_gram99_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_24_gram100_run0 := by decide +kernel

private theorem box12112_24_gram100_run : box12112_24_gram99_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_24_gram100_run0 :=
  box12112_24_gram100_run0_eq

private def box12112_24_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram100_run0 0 0 2 8 (-139593727438259) false).map Grid.toRows)
private def box12112_24_gram100_left : Option (Grid 12) := box12112_24_gram100_leftRows.map Grid.ofRows
private theorem box12112_24_gram100_left_eq : splitChild? row12112Orientation.signs box12112_24_gram100_run0 0 0 2 8 (-139593727438259) false = box12112_24_gram100_left := by decide +kernel

private def box12112_24_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram100_run0 0 0 2 8 (-139593727438259) true).map Grid.toRows)
private def box12112_24_gram100_right : Option (Grid 12) := box12112_24_gram100_rightRows.map Grid.ofRows
private theorem box12112_24_gram100_right_eq : splitChild? row12112Orientation.signs box12112_24_gram100_run0 0 0 2 8 (-139593727438259) true = box12112_24_gram100_right := by decide +kernel

private def box12112_24_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram100_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_24_gram101_run0 : Option (Grid 12) := box12112_24_gram101_run0Rows.map Grid.ofRows
private theorem box12112_24_gram101_run0_eq : (box12112_24_gram100_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_24_gram101_run0 := by decide +kernel

private theorem box12112_24_gram101_run : box12112_24_gram100_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_24_gram101_run0 :=
  box12112_24_gram101_run0_eq

private def box12112_24_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram101_run0 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram101_left : Option (Grid 12) := box12112_24_gram101_leftRows.map Grid.ofRows
private theorem box12112_24_gram101_left_eq : splitChild? row12112Orientation.signs box12112_24_gram101_run0 0 0 2 3 (39387517609917) false = box12112_24_gram101_left := by decide +kernel

private def box12112_24_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram101_run0 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram101_right : Option (Grid 12) := box12112_24_gram101_rightRows.map Grid.ofRows
private theorem box12112_24_gram101_right_eq : splitChild? row12112Orientation.signs box12112_24_gram101_run0 0 0 2 3 (39387517609917) true = box12112_24_gram101_right := by decide +kernel

private def box12112_24_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram101_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_24_gram102_run0 : Option (Grid 12) := box12112_24_gram102_run0Rows.map Grid.ofRows
private theorem box12112_24_gram102_run0_eq : (box12112_24_gram101_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_24_gram102_run0 := by decide +kernel

private theorem box12112_24_gram102_run : box12112_24_gram101_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_24_gram102_run0 :=
  box12112_24_gram102_run0_eq

private def box12112_24_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram102_run0 0 0 3 6 (-63487257202944) false).map Grid.toRows)
private def box12112_24_gram102_left : Option (Grid 12) := box12112_24_gram102_leftRows.map Grid.ofRows
private theorem box12112_24_gram102_left_eq : splitChild? row12112Orientation.signs box12112_24_gram102_run0 0 0 3 6 (-63487257202944) false = box12112_24_gram102_left := by decide +kernel

private def box12112_24_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram102_run0 0 0 3 6 (-63487257202944) true).map Grid.toRows)
private def box12112_24_gram102_right : Option (Grid 12) := box12112_24_gram102_rightRows.map Grid.ofRows
private theorem box12112_24_gram102_right_eq : splitChild? row12112Orientation.signs box12112_24_gram102_run0 0 0 3 6 (-63487257202944) true = box12112_24_gram102_right := by decide +kernel

private def box12112_24_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram102_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632))).map Grid.toRows)
private def box12112_24_gram103_run0 : Option (Grid 12) := box12112_24_gram103_run0Rows.map Grid.ofRows
private theorem box12112_24_gram103_run0_eq : (box12112_24_gram102_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632)) = box12112_24_gram103_run0 := by decide +kernel

private theorem box12112_24_gram103_run : box12112_24_gram102_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632) = box12112_24_gram103_run0 :=
  box12112_24_gram103_run0_eq

def box12112_24_gram103 : Tree 12 := .close 9 0x329692639362927192769286768372638632
private theorem box12112_24_gram103_checked : box12112_24_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram103_run (by decide +kernel)

private def box12112_24_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram102_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_24_gram104_run0 : Option (Grid 12) := box12112_24_gram104_run0Rows.map Grid.ofRows
private theorem box12112_24_gram104_run0_eq : (box12112_24_gram102_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_24_gram104_run0 := by decide +kernel

private theorem box12112_24_gram104_run : box12112_24_gram102_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_24_gram104_run0 :=
  box12112_24_gram104_run0_eq

private def box12112_24_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram104_run0 0 0 2 8 (-150642092792481) false).map Grid.toRows)
private def box12112_24_gram104_left : Option (Grid 12) := box12112_24_gram104_leftRows.map Grid.ofRows
private theorem box12112_24_gram104_left_eq : splitChild? row12112Orientation.signs box12112_24_gram104_run0 0 0 2 8 (-150642092792481) false = box12112_24_gram104_left := by decide +kernel

private def box12112_24_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram104_run0 0 0 2 8 (-150642092792481) true).map Grid.toRows)
private def box12112_24_gram104_right : Option (Grid 12) := box12112_24_gram104_rightRows.map Grid.ofRows
private theorem box12112_24_gram104_right_eq : splitChild? row12112Orientation.signs box12112_24_gram104_run0 0 0 2 8 (-150642092792481) true = box12112_24_gram104_right := by decide +kernel

private def box12112_24_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram104_left.bind (run row12112Orientation.signs 15 0x329692656593956392715396936595829172713292719276768372838632))).map Grid.toRows)
private def box12112_24_gram105_run0 : Option (Grid 12) := box12112_24_gram105_run0Rows.map Grid.ofRows
private theorem box12112_24_gram105_run0_eq : (box12112_24_gram104_left.bind (run row12112Orientation.signs 15 0x329692656593956392715396936595829172713292719276768372838632)) = box12112_24_gram105_run0 := by decide +kernel

private theorem box12112_24_gram105_run : box12112_24_gram104_left.bind (run row12112Orientation.signs 15 0x329692656593956392715396936595829172713292719276768372838632) = box12112_24_gram105_run0 :=
  box12112_24_gram105_run0_eq

def box12112_24_gram105 : Tree 12 := .close 15 0x329692656593956392715396936595829172713292719276768372838632
private theorem box12112_24_gram105_checked : box12112_24_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram105_run (by decide +kernel)

private def box12112_24_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram104_right.bind (run row12112Orientation.signs 14 0x98638653653253969365958292719276653292867683728353828632))).map Grid.toRows)
private def box12112_24_gram106_run0 : Option (Grid 12) := box12112_24_gram106_run0Rows.map Grid.ofRows
private theorem box12112_24_gram106_run0_eq : (box12112_24_gram104_right.bind (run row12112Orientation.signs 14 0x98638653653253969365958292719276653292867683728353828632)) = box12112_24_gram106_run0 := by decide +kernel

private theorem box12112_24_gram106_run : box12112_24_gram104_right.bind (run row12112Orientation.signs 14 0x98638653653253969365958292719276653292867683728353828632) = box12112_24_gram106_run0 :=
  box12112_24_gram106_run0_eq

def box12112_24_gram106 : Tree 12 := .close 14 0x98638653653253969365958292719276653292867683728353828632
private theorem box12112_24_gram106_checked : box12112_24_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram106_run (by decide +kernel)

def box12112_24_gram104 : Tree 12 := .split 1 0x6532 2 8 (-150642092792481) box12112_24_gram105 box12112_24_gram106
private theorem box12112_24_gram104_checked : box12112_24_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram102_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram104_run box12112_24_gram104_left_eq box12112_24_gram104_right_eq box12112_24_gram105_checked box12112_24_gram106_checked

def box12112_24_gram102 : Tree 12 := .split 1 0x2130 3 6 (-63487257202944) box12112_24_gram103 box12112_24_gram104
private theorem box12112_24_gram102_checked : box12112_24_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram101_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram102_run box12112_24_gram102_left_eq box12112_24_gram102_right_eq box12112_24_gram103_checked box12112_24_gram104_checked

private def box12112_24_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram101_right.bind (run row12112Orientation.signs 19 0x6593956365929582956293629271729692867683918372639362863265328132713292712130))).map Grid.toRows)
private def box12112_24_gram107_run0 : Option (Grid 12) := box12112_24_gram107_run0Rows.map Grid.ofRows
private theorem box12112_24_gram107_run0_eq : (box12112_24_gram101_right.bind (run row12112Orientation.signs 19 0x6593956365929582956293629271729692867683918372639362863265328132713292712130)) = box12112_24_gram107_run0 := by decide +kernel

private theorem box12112_24_gram107_run : box12112_24_gram101_right.bind (run row12112Orientation.signs 19 0x6593956365929582956293629271729692867683918372639362863265328132713292712130) = box12112_24_gram107_run0 :=
  box12112_24_gram107_run0_eq

def box12112_24_gram107 : Tree 12 := .close 19 0x6593956365929582956293629271729692867683918372639362863265328132713292712130
private theorem box12112_24_gram107_checked : box12112_24_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram101_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram107_run (by decide +kernel)

def box12112_24_gram101 : Tree 12 := .split 1 0x7283 2 3 (39387517609917) box12112_24_gram102 box12112_24_gram107
private theorem box12112_24_gram101_checked : box12112_24_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram100_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram101_run box12112_24_gram101_left_eq box12112_24_gram101_right_eq box12112_24_gram102_checked box12112_24_gram107_checked

private theorem box12112_24_gram108_run : box12112_24_gram100_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram100_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram100_right

private def box12112_24_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram100_right 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram108_left : Option (Grid 12) := box12112_24_gram108_leftRows.map Grid.ofRows
private theorem box12112_24_gram108_left_eq : splitChild? row12112Orientation.signs box12112_24_gram100_right 0 0 2 3 (39387517609917) false = box12112_24_gram108_left := by decide +kernel

private def box12112_24_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram100_right 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram108_right : Option (Grid 12) := box12112_24_gram108_rightRows.map Grid.ofRows
private theorem box12112_24_gram108_right_eq : splitChild? row12112Orientation.signs box12112_24_gram100_right 0 0 2 3 (39387517609917) true = box12112_24_gram108_right := by decide +kernel

private def box12112_24_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram108_left.bind (run row12112Orientation.signs 1 0x5382))).map Grid.toRows)
private def box12112_24_gram109_run0 : Option (Grid 12) := box12112_24_gram109_run0Rows.map Grid.ofRows
private theorem box12112_24_gram109_run0_eq : (box12112_24_gram108_left.bind (run row12112Orientation.signs 1 0x5382)) = box12112_24_gram109_run0 := by decide +kernel

private theorem box12112_24_gram109_run : box12112_24_gram108_left.bind (run row12112Orientation.signs 1 0x5382) = box12112_24_gram109_run0 :=
  box12112_24_gram109_run0_eq

private def box12112_24_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram109_run0 0 0 3 6 (-63487257202944) false).map Grid.toRows)
private def box12112_24_gram109_left : Option (Grid 12) := box12112_24_gram109_leftRows.map Grid.ofRows
private theorem box12112_24_gram109_left_eq : splitChild? row12112Orientation.signs box12112_24_gram109_run0 0 0 3 6 (-63487257202944) false = box12112_24_gram109_left := by decide +kernel

private def box12112_24_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram109_run0 0 0 3 6 (-63487257202944) true).map Grid.toRows)
private def box12112_24_gram109_right : Option (Grid 12) := box12112_24_gram109_rightRows.map Grid.ofRows
private theorem box12112_24_gram109_right_eq : splitChild? row12112Orientation.signs box12112_24_gram109_run0 0 0 3 6 (-63487257202944) true = box12112_24_gram109_right := by decide +kernel

private def box12112_24_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram109_left.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_24_gram110_run0 : Option (Grid 12) := box12112_24_gram110_run0Rows.map Grid.ofRows
private theorem box12112_24_gram110_run0_eq : (box12112_24_gram109_left.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_24_gram110_run0 := by decide +kernel

private theorem box12112_24_gram110_run : box12112_24_gram109_left.bind (run row12112Orientation.signs 2 0x92868632) = box12112_24_gram110_run0 :=
  box12112_24_gram110_run0_eq

private def box12112_24_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram110_run0 0 0 2 8 (-128545362084038) false).map Grid.toRows)
private def box12112_24_gram110_left : Option (Grid 12) := box12112_24_gram110_leftRows.map Grid.ofRows
private theorem box12112_24_gram110_left_eq : splitChild? row12112Orientation.signs box12112_24_gram110_run0 0 0 2 8 (-128545362084038) false = box12112_24_gram110_left := by decide +kernel

private def box12112_24_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram110_run0 0 0 2 8 (-128545362084038) true).map Grid.toRows)
private def box12112_24_gram110_right : Option (Grid 12) := box12112_24_gram110_rightRows.map Grid.ofRows
private theorem box12112_24_gram110_right_eq : splitChild? row12112Orientation.signs box12112_24_gram110_run0 0 0 2 8 (-128545362084038) true = box12112_24_gram110_right := by decide +kernel

private def box12112_24_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram110_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_24_gram111_run0 : Option (Grid 12) := box12112_24_gram111_run0Rows.map Grid.ofRows
private theorem box12112_24_gram111_run0_eq : (box12112_24_gram110_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_24_gram111_run0 := by decide +kernel

private theorem box12112_24_gram111_run : box12112_24_gram110_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_24_gram111_run0 :=
  box12112_24_gram111_run0_eq

def box12112_24_gram111 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_24_gram111_checked : box12112_24_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram111_run (by decide +kernel)

private def box12112_24_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram110_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_24_gram112_run0 : Option (Grid 12) := box12112_24_gram112_run0Rows.map Grid.ofRows
private theorem box12112_24_gram112_run0_eq : (box12112_24_gram110_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632)) = box12112_24_gram112_run0 := by decide +kernel

private theorem box12112_24_gram112_run : box12112_24_gram110_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632) = box12112_24_gram112_run0 :=
  box12112_24_gram112_run0_eq

def box12112_24_gram112 : Tree 12 := .close 9 0x928692769285768372839563658253828632
private theorem box12112_24_gram112_checked : box12112_24_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram112_run (by decide +kernel)

def box12112_24_gram110 : Tree 12 := .split 2 0x92868632 2 8 (-128545362084038) box12112_24_gram111 box12112_24_gram112
private theorem box12112_24_gram110_checked : box12112_24_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram110_run box12112_24_gram110_left_eq box12112_24_gram110_right_eq box12112_24_gram111_checked box12112_24_gram112_checked

private def box12112_24_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram109_right.bind (run row12112Orientation.signs 5 0x93659586928686326532))).map Grid.toRows)
private def box12112_24_gram113_run0 : Option (Grid 12) := box12112_24_gram113_run0Rows.map Grid.ofRows
private theorem box12112_24_gram113_run0_eq : (box12112_24_gram109_right.bind (run row12112Orientation.signs 5 0x93659586928686326532)) = box12112_24_gram113_run0 := by decide +kernel

private theorem box12112_24_gram113_run : box12112_24_gram109_right.bind (run row12112Orientation.signs 5 0x93659586928686326532) = box12112_24_gram113_run0 :=
  box12112_24_gram113_run0_eq

private def box12112_24_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram113_run0 0 0 2 8 (-128545362084038) false).map Grid.toRows)
private def box12112_24_gram113_left : Option (Grid 12) := box12112_24_gram113_leftRows.map Grid.ofRows
private theorem box12112_24_gram113_left_eq : splitChild? row12112Orientation.signs box12112_24_gram113_run0 0 0 2 8 (-128545362084038) false = box12112_24_gram113_left := by decide +kernel

private def box12112_24_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram113_run0 0 0 2 8 (-128545362084038) true).map Grid.toRows)
private def box12112_24_gram113_right : Option (Grid 12) := box12112_24_gram113_rightRows.map Grid.ofRows
private theorem box12112_24_gram113_right_eq : splitChild? row12112Orientation.signs box12112_24_gram113_run0 0 0 2 8 (-128545362084038) true = box12112_24_gram113_right := by decide +kernel

private def box12112_24_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram113_left.bind (run row12112Orientation.signs 9 0x928595639386928693659582658253828632))).map Grid.toRows)
private def box12112_24_gram114_run0 : Option (Grid 12) := box12112_24_gram114_run0Rows.map Grid.ofRows
private theorem box12112_24_gram114_run0_eq : (box12112_24_gram113_left.bind (run row12112Orientation.signs 9 0x928595639386928693659582658253828632)) = box12112_24_gram114_run0 := by decide +kernel

private theorem box12112_24_gram114_run : box12112_24_gram113_left.bind (run row12112Orientation.signs 9 0x928595639386928693659582658253828632) = box12112_24_gram114_run0 :=
  box12112_24_gram114_run0_eq

def box12112_24_gram114 : Tree 12 := .close 9 0x928595639386928693659582658253828632
private theorem box12112_24_gram114_checked : box12112_24_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram113_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram114_run (by decide +kernel)

private def box12112_24_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram113_right.bind (run row12112Orientation.signs 10 0x9862865265988296928692859563658253828632))).map Grid.toRows)
private def box12112_24_gram115_run0 : Option (Grid 12) := box12112_24_gram115_run0Rows.map Grid.ofRows
private theorem box12112_24_gram115_run0_eq : (box12112_24_gram113_right.bind (run row12112Orientation.signs 10 0x9862865265988296928692859563658253828632)) = box12112_24_gram115_run0 := by decide +kernel

private theorem box12112_24_gram115_run : box12112_24_gram113_right.bind (run row12112Orientation.signs 10 0x9862865265988296928692859563658253828632) = box12112_24_gram115_run0 :=
  box12112_24_gram115_run0_eq

def box12112_24_gram115 : Tree 12 := .close 10 0x9862865265988296928692859563658253828632
private theorem box12112_24_gram115_checked : box12112_24_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram113_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram115_run (by decide +kernel)

def box12112_24_gram113 : Tree 12 := .split 5 0x93659586928686326532 2 8 (-128545362084038) box12112_24_gram114 box12112_24_gram115
private theorem box12112_24_gram113_checked : box12112_24_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram109_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram113_run box12112_24_gram113_left_eq box12112_24_gram113_right_eq box12112_24_gram114_checked box12112_24_gram115_checked

def box12112_24_gram109 : Tree 12 := .split 1 0x5382 3 6 (-63487257202944) box12112_24_gram110 box12112_24_gram113
private theorem box12112_24_gram109_checked : box12112_24_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram108_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram109_run box12112_24_gram109_left_eq box12112_24_gram109_right_eq box12112_24_gram110_checked box12112_24_gram113_checked

private def box12112_24_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram108_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130))).map Grid.toRows)
private def box12112_24_gram116_run0 : Option (Grid 12) := box12112_24_gram116_run0Rows.map Grid.ofRows
private theorem box12112_24_gram116_run0_eq : (box12112_24_gram108_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130)) = box12112_24_gram116_run0 := by decide +kernel

private theorem box12112_24_gram116_run : box12112_24_gram108_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130) = box12112_24_gram116_run0 :=
  box12112_24_gram116_run0_eq

private def box12112_24_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram116_run0 0 0 3 6 (-63487257202944) false).map Grid.toRows)
private def box12112_24_gram116_left : Option (Grid 12) := box12112_24_gram116_leftRows.map Grid.ofRows
private theorem box12112_24_gram116_left_eq : splitChild? row12112Orientation.signs box12112_24_gram116_run0 0 0 3 6 (-63487257202944) false = box12112_24_gram116_left := by decide +kernel

private def box12112_24_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram116_run0 0 0 3 6 (-63487257202944) true).map Grid.toRows)
private def box12112_24_gram116_right : Option (Grid 12) := box12112_24_gram116_rightRows.map Grid.ofRows
private theorem box12112_24_gram116_right_eq : splitChild? row12112Orientation.signs box12112_24_gram116_run0 0 0 3 6 (-63487257202944) true = box12112_24_gram116_right := by decide +kernel

private def box12112_24_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram116_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_24_gram117_run0 : Option (Grid 12) := box12112_24_gram117_run0Rows.map Grid.ofRows
private theorem box12112_24_gram117_run0_eq : (box12112_24_gram116_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_24_gram117_run0 := by decide +kernel

private theorem box12112_24_gram117_run : box12112_24_gram116_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_24_gram117_run0 :=
  box12112_24_gram117_run0_eq

def box12112_24_gram117 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_24_gram117_checked : box12112_24_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram116_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram117_run (by decide +kernel)

private def box12112_24_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram116_right.bind (run row12112Orientation.signs 11 0x92869276928576839563956286328296926393626532))).map Grid.toRows)
private def box12112_24_gram118_run0 : Option (Grid 12) := box12112_24_gram118_run0Rows.map Grid.ofRows
private theorem box12112_24_gram118_run0_eq : (box12112_24_gram116_right.bind (run row12112Orientation.signs 11 0x92869276928576839563956286328296926393626532)) = box12112_24_gram118_run0 := by decide +kernel

private theorem box12112_24_gram118_run : box12112_24_gram116_right.bind (run row12112Orientation.signs 11 0x92869276928576839563956286328296926393626532) = box12112_24_gram118_run0 :=
  box12112_24_gram118_run0_eq

def box12112_24_gram118 : Tree 12 := .close 11 0x92869276928576839563956286328296926393626532
private theorem box12112_24_gram118_checked : box12112_24_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram116_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram118_run (by decide +kernel)

def box12112_24_gram116 : Tree 12 := .split 6 0x927191727132728386322130 3 6 (-63487257202944) box12112_24_gram117 box12112_24_gram118
private theorem box12112_24_gram116_checked : box12112_24_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram108_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram116_run box12112_24_gram116_left_eq box12112_24_gram116_right_eq box12112_24_gram117_checked box12112_24_gram118_checked

def box12112_24_gram108 : Tree 12 := .split 0 0x0 2 3 (39387517609917) box12112_24_gram109 box12112_24_gram116
private theorem box12112_24_gram108_checked : box12112_24_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram108_run box12112_24_gram108_left_eq box12112_24_gram108_right_eq box12112_24_gram109_checked box12112_24_gram116_checked

def box12112_24_gram100 : Tree 12 := .split 2 0x86737263 2 8 (-139593727438259) box12112_24_gram101 box12112_24_gram108
theorem box12112_24_gram100_checked : box12112_24_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram99_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram100_run box12112_24_gram100_left_eq box12112_24_gram100_right_eq box12112_24_gram101_checked box12112_24_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
