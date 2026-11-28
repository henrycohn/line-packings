module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram91_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_23_gram92_run0 : Option (Grid 12) := box12112_23_gram92_run0Rows.map Grid.ofRows
private theorem box12112_23_gram92_run0_eq : (box12112_23_gram91_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_23_gram92_run0 := by decide +kernel

private theorem box12112_23_gram92_run : box12112_23_gram91_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_23_gram92_run0 :=
  box12112_23_gram92_run0_eq

private def box12112_23_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram92_run0 0 0 2 8 (-139582440434176) false).map Grid.toRows)
private def box12112_23_gram92_left : Option (Grid 12) := box12112_23_gram92_leftRows.map Grid.ofRows
private theorem box12112_23_gram92_left_eq : splitChild? row12112Orientation.signs box12112_23_gram92_run0 0 0 2 8 (-139582440434176) false = box12112_23_gram92_left := by decide +kernel

private def box12112_23_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram92_run0 0 0 2 8 (-139582440434176) true).map Grid.toRows)
private def box12112_23_gram92_right : Option (Grid 12) := box12112_23_gram92_rightRows.map Grid.ofRows
private theorem box12112_23_gram92_right_eq : splitChild? row12112Orientation.signs box12112_23_gram92_run0 0 0 2 8 (-139582440434176) true = box12112_23_gram92_right := by decide +kernel

private def box12112_23_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram92_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram93_run0 : Option (Grid 12) := box12112_23_gram93_run0Rows.map Grid.ofRows
private theorem box12112_23_gram93_run0_eq : (box12112_23_gram92_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram93_run0 := by decide +kernel

private theorem box12112_23_gram93_run : box12112_23_gram92_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram93_run0 :=
  box12112_23_gram93_run0_eq

private def box12112_23_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram93_run0 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram93_left : Option (Grid 12) := box12112_23_gram93_leftRows.map Grid.ofRows
private theorem box12112_23_gram93_left_eq : splitChild? row12112Orientation.signs box12112_23_gram93_run0 0 0 2 3 (38978760866757) false = box12112_23_gram93_left := by decide +kernel

private def box12112_23_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram93_run0 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram93_right : Option (Grid 12) := box12112_23_gram93_rightRows.map Grid.ofRows
private theorem box12112_23_gram93_right_eq : splitChild? row12112Orientation.signs box12112_23_gram93_run0 0 0 2 3 (38978760866757) true = box12112_23_gram93_right := by decide +kernel

private def box12112_23_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram93_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
private def box12112_23_gram94_run0 : Option (Grid 12) := box12112_23_gram94_run0Rows.map Grid.ofRows
private theorem box12112_23_gram94_run0_eq : (box12112_23_gram93_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_23_gram94_run0 := by decide +kernel

private theorem box12112_23_gram94_run : box12112_23_gram93_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_23_gram94_run0 :=
  box12112_23_gram94_run0_eq

private def box12112_23_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram94_run0 0 0 3 6 (-64010941841876) false).map Grid.toRows)
private def box12112_23_gram94_left : Option (Grid 12) := box12112_23_gram94_leftRows.map Grid.ofRows
private theorem box12112_23_gram94_left_eq : splitChild? row12112Orientation.signs box12112_23_gram94_run0 0 0 3 6 (-64010941841876) false = box12112_23_gram94_left := by decide +kernel

private def box12112_23_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram94_run0 0 0 3 6 (-64010941841876) true).map Grid.toRows)
private def box12112_23_gram94_right : Option (Grid 12) := box12112_23_gram94_rightRows.map Grid.ofRows
private theorem box12112_23_gram94_right_eq : splitChild? row12112Orientation.signs box12112_23_gram94_run0 0 0 3 6 (-64010941841876) true = box12112_23_gram94_right := by decide +kernel

private def box12112_23_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram94_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632))).map Grid.toRows)
private def box12112_23_gram95_run0 : Option (Grid 12) := box12112_23_gram95_run0Rows.map Grid.ofRows
private theorem box12112_23_gram95_run0_eq : (box12112_23_gram94_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632)) = box12112_23_gram95_run0 := by decide +kernel

private theorem box12112_23_gram95_run : box12112_23_gram94_left.bind (run row12112Orientation.signs 9 0x329692639362927192769286768372638632) = box12112_23_gram95_run0 :=
  box12112_23_gram95_run0_eq

def box12112_23_gram95 : Tree 12 := .close 9 0x329692639362927192769286768372638632
private theorem box12112_23_gram95_checked : box12112_23_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram94_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram95_run (by decide +kernel)

private def box12112_23_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram94_right.bind (run row12112Orientation.signs 3 0x928686736532))).map Grid.toRows)
private def box12112_23_gram96_run0 : Option (Grid 12) := box12112_23_gram96_run0Rows.map Grid.ofRows
private theorem box12112_23_gram96_run0_eq : (box12112_23_gram94_right.bind (run row12112Orientation.signs 3 0x928686736532)) = box12112_23_gram96_run0 := by decide +kernel

private theorem box12112_23_gram96_run : box12112_23_gram94_right.bind (run row12112Orientation.signs 3 0x928686736532) = box12112_23_gram96_run0 :=
  box12112_23_gram96_run0_eq

private def box12112_23_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram96_run0 0 0 2 8 (-150807926270222) false).map Grid.toRows)
private def box12112_23_gram96_left : Option (Grid 12) := box12112_23_gram96_leftRows.map Grid.ofRows
private theorem box12112_23_gram96_left_eq : splitChild? row12112Orientation.signs box12112_23_gram96_run0 0 0 2 8 (-150807926270222) false = box12112_23_gram96_left := by decide +kernel

private def box12112_23_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram96_run0 0 0 2 8 (-150807926270222) true).map Grid.toRows)
private def box12112_23_gram96_right : Option (Grid 12) := box12112_23_gram96_rightRows.map Grid.ofRows
private theorem box12112_23_gram96_right_eq : splitChild? row12112Orientation.signs box12112_23_gram96_run0 0 0 2 8 (-150807926270222) true = box12112_23_gram96_right := by decide +kernel

private def box12112_23_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram96_left.bind (run row12112Orientation.signs 15 0x329692656593956392715396936595829172713292719276768372838632))).map Grid.toRows)
private def box12112_23_gram97_run0 : Option (Grid 12) := box12112_23_gram97_run0Rows.map Grid.ofRows
private theorem box12112_23_gram97_run0_eq : (box12112_23_gram96_left.bind (run row12112Orientation.signs 15 0x329692656593956392715396936595829172713292719276768372838632)) = box12112_23_gram97_run0 := by decide +kernel

private theorem box12112_23_gram97_run : box12112_23_gram96_left.bind (run row12112Orientation.signs 15 0x329692656593956392715396936595829172713292719276768372838632) = box12112_23_gram97_run0 :=
  box12112_23_gram97_run0_eq

def box12112_23_gram97 : Tree 12 := .close 15 0x329692656593956392715396936595829172713292719276768372838632
private theorem box12112_23_gram97_checked : box12112_23_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram96_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram97_run (by decide +kernel)

private def box12112_23_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram96_right.bind (run row12112Orientation.signs 19 0x9563956265325396936565939283958292719276936595829172927192867683728353828632))).map Grid.toRows)
private def box12112_23_gram98_run0 : Option (Grid 12) := box12112_23_gram98_run0Rows.map Grid.ofRows
private theorem box12112_23_gram98_run0_eq : (box12112_23_gram96_right.bind (run row12112Orientation.signs 19 0x9563956265325396936565939283958292719276936595829172927192867683728353828632)) = box12112_23_gram98_run0 := by decide +kernel

private theorem box12112_23_gram98_run : box12112_23_gram96_right.bind (run row12112Orientation.signs 19 0x9563956265325396936565939283958292719276936595829172927192867683728353828632) = box12112_23_gram98_run0 :=
  box12112_23_gram98_run0_eq

def box12112_23_gram98 : Tree 12 := .close 19 0x9563956265325396936565939283958292719276936595829172927192867683728353828632
private theorem box12112_23_gram98_checked : box12112_23_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram96_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram98_run (by decide +kernel)

def box12112_23_gram96 : Tree 12 := .split 3 0x928686736532 2 8 (-150807926270222) box12112_23_gram97 box12112_23_gram98
private theorem box12112_23_gram96_checked : box12112_23_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram94_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram96_run box12112_23_gram96_left_eq box12112_23_gram96_right_eq box12112_23_gram97_checked box12112_23_gram98_checked

def box12112_23_gram94 : Tree 12 := .split 2 0x86322130 3 6 (-64010941841876) box12112_23_gram95 box12112_23_gram96
private theorem box12112_23_gram94_checked : box12112_23_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram93_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram94_run box12112_23_gram94_left_eq box12112_23_gram94_right_eq box12112_23_gram95_checked box12112_23_gram96_checked

private def box12112_23_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram93_right.bind (run row12112Orientation.signs 18 0x659395636592958295629362927172969286768391839362863265328132713292712130))).map Grid.toRows)
private def box12112_23_gram99_run0 : Option (Grid 12) := box12112_23_gram99_run0Rows.map Grid.ofRows
private theorem box12112_23_gram99_run0_eq : (box12112_23_gram93_right.bind (run row12112Orientation.signs 18 0x659395636592958295629362927172969286768391839362863265328132713292712130)) = box12112_23_gram99_run0 := by decide +kernel

private theorem box12112_23_gram99_run : box12112_23_gram93_right.bind (run row12112Orientation.signs 18 0x659395636592958295629362927172969286768391839362863265328132713292712130) = box12112_23_gram99_run0 :=
  box12112_23_gram99_run0_eq

def box12112_23_gram99 : Tree 12 := .close 18 0x659395636592958295629362927172969286768391839362863265328132713292712130
private theorem box12112_23_gram99_checked : box12112_23_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram93_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram99_run (by decide +kernel)

def box12112_23_gram93 : Tree 12 := .split 1 0x7283 2 3 (38978760866757) box12112_23_gram94 box12112_23_gram99
private theorem box12112_23_gram93_checked : box12112_23_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram92_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram93_run box12112_23_gram93_left_eq box12112_23_gram93_right_eq box12112_23_gram94_checked box12112_23_gram99_checked

private theorem box12112_23_gram100_run : box12112_23_gram92_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram92_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram92_right

private def box12112_23_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram92_right 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram100_left : Option (Grid 12) := box12112_23_gram100_leftRows.map Grid.ofRows
private theorem box12112_23_gram100_left_eq : splitChild? row12112Orientation.signs box12112_23_gram92_right 0 0 2 3 (38978760866757) false = box12112_23_gram100_left := by decide +kernel

private def box12112_23_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram92_right 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram100_right : Option (Grid 12) := box12112_23_gram100_rightRows.map Grid.ofRows
private theorem box12112_23_gram100_right_eq : splitChild? row12112Orientation.signs box12112_23_gram92_right 0 0 2 3 (38978760866757) true = box12112_23_gram100_right := by decide +kernel

private def box12112_23_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram100_left.bind (run row12112Orientation.signs 1 0x5382))).map Grid.toRows)
private def box12112_23_gram101_run0 : Option (Grid 12) := box12112_23_gram101_run0Rows.map Grid.ofRows
private theorem box12112_23_gram101_run0_eq : (box12112_23_gram100_left.bind (run row12112Orientation.signs 1 0x5382)) = box12112_23_gram101_run0 := by decide +kernel

private theorem box12112_23_gram101_run : box12112_23_gram100_left.bind (run row12112Orientation.signs 1 0x5382) = box12112_23_gram101_run0 :=
  box12112_23_gram101_run0_eq

private def box12112_23_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram101_run0 0 0 3 6 (-64010941841876) false).map Grid.toRows)
private def box12112_23_gram101_left : Option (Grid 12) := box12112_23_gram101_leftRows.map Grid.ofRows
private theorem box12112_23_gram101_left_eq : splitChild? row12112Orientation.signs box12112_23_gram101_run0 0 0 3 6 (-64010941841876) false = box12112_23_gram101_left := by decide +kernel

private def box12112_23_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram101_run0 0 0 3 6 (-64010941841876) true).map Grid.toRows)
private def box12112_23_gram101_right : Option (Grid 12) := box12112_23_gram101_rightRows.map Grid.ofRows
private theorem box12112_23_gram101_right_eq : splitChild? row12112Orientation.signs box12112_23_gram101_run0 0 0 3 6 (-64010941841876) true = box12112_23_gram101_right := by decide +kernel

private def box12112_23_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram101_left.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_23_gram102_run0 : Option (Grid 12) := box12112_23_gram102_run0Rows.map Grid.ofRows
private theorem box12112_23_gram102_run0_eq : (box12112_23_gram101_left.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_23_gram102_run0 := by decide +kernel

private theorem box12112_23_gram102_run : box12112_23_gram101_left.bind (run row12112Orientation.signs 2 0x92868632) = box12112_23_gram102_run0 :=
  box12112_23_gram102_run0_eq

private def box12112_23_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram102_run0 0 0 2 8 (-128356954598131) false).map Grid.toRows)
private def box12112_23_gram102_left : Option (Grid 12) := box12112_23_gram102_leftRows.map Grid.ofRows
private theorem box12112_23_gram102_left_eq : splitChild? row12112Orientation.signs box12112_23_gram102_run0 0 0 2 8 (-128356954598131) false = box12112_23_gram102_left := by decide +kernel

private def box12112_23_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram102_run0 0 0 2 8 (-128356954598131) true).map Grid.toRows)
private def box12112_23_gram102_right : Option (Grid 12) := box12112_23_gram102_rightRows.map Grid.ofRows
private theorem box12112_23_gram102_right_eq : splitChild? row12112Orientation.signs box12112_23_gram102_run0 0 0 2 8 (-128356954598131) true = box12112_23_gram102_right := by decide +kernel

private def box12112_23_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram102_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_23_gram103_run0 : Option (Grid 12) := box12112_23_gram103_run0Rows.map Grid.ofRows
private theorem box12112_23_gram103_run0_eq : (box12112_23_gram102_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_23_gram103_run0 := by decide +kernel

private theorem box12112_23_gram103_run : box12112_23_gram102_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_23_gram103_run0 :=
  box12112_23_gram103_run0_eq

def box12112_23_gram103 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_23_gram103_checked : box12112_23_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram102_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram103_run (by decide +kernel)

private def box12112_23_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram102_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_23_gram104_run0 : Option (Grid 12) := box12112_23_gram104_run0Rows.map Grid.ofRows
private theorem box12112_23_gram104_run0_eq : (box12112_23_gram102_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632)) = box12112_23_gram104_run0 := by decide +kernel

private theorem box12112_23_gram104_run : box12112_23_gram102_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632) = box12112_23_gram104_run0 :=
  box12112_23_gram104_run0_eq

def box12112_23_gram104 : Tree 12 := .close 9 0x928692769285768372839563658253828632
private theorem box12112_23_gram104_checked : box12112_23_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram102_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram104_run (by decide +kernel)

def box12112_23_gram102 : Tree 12 := .split 2 0x92868632 2 8 (-128356954598131) box12112_23_gram103 box12112_23_gram104
private theorem box12112_23_gram102_checked : box12112_23_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram101_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram102_run box12112_23_gram102_left_eq box12112_23_gram102_right_eq box12112_23_gram103_checked box12112_23_gram104_checked

private def box12112_23_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram101_right.bind (run row12112Orientation.signs 4 0x9365958686326532))).map Grid.toRows)
private def box12112_23_gram105_run0 : Option (Grid 12) := box12112_23_gram105_run0Rows.map Grid.ofRows
private theorem box12112_23_gram105_run0_eq : (box12112_23_gram101_right.bind (run row12112Orientation.signs 4 0x9365958686326532)) = box12112_23_gram105_run0 := by decide +kernel

private theorem box12112_23_gram105_run : box12112_23_gram101_right.bind (run row12112Orientation.signs 4 0x9365958686326532) = box12112_23_gram105_run0 :=
  box12112_23_gram105_run0_eq

private def box12112_23_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram105_run0 0 0 2 8 (-128356954598131) false).map Grid.toRows)
private def box12112_23_gram105_left : Option (Grid 12) := box12112_23_gram105_leftRows.map Grid.ofRows
private theorem box12112_23_gram105_left_eq : splitChild? row12112Orientation.signs box12112_23_gram105_run0 0 0 2 8 (-128356954598131) false = box12112_23_gram105_left := by decide +kernel

private def box12112_23_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram105_run0 0 0 2 8 (-128356954598131) true).map Grid.toRows)
private def box12112_23_gram105_right : Option (Grid 12) := box12112_23_gram105_rightRows.map Grid.ofRows
private theorem box12112_23_gram105_right_eq : splitChild? row12112Orientation.signs box12112_23_gram105_run0 0 0 2 8 (-128356954598131) true = box12112_23_gram105_right := by decide +kernel

private def box12112_23_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram105_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_23_gram106_run0 : Option (Grid 12) := box12112_23_gram106_run0Rows.map Grid.ofRows
private theorem box12112_23_gram106_run0_eq : (box12112_23_gram105_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632)) = box12112_23_gram106_run0 := by decide +kernel

private theorem box12112_23_gram106_run : box12112_23_gram105_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632) = box12112_23_gram106_run0 :=
  box12112_23_gram106_run0_eq

def box12112_23_gram106 : Tree 12 := .close 9 0x928692769285768372839563658253828632
private theorem box12112_23_gram106_checked : box12112_23_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram105_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram106_run (by decide +kernel)

private def box12112_23_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram105_right.bind (run row12112Orientation.signs 9 0x986286526598829692869285956353828632))).map Grid.toRows)
private def box12112_23_gram107_run0 : Option (Grid 12) := box12112_23_gram107_run0Rows.map Grid.ofRows
private theorem box12112_23_gram107_run0_eq : (box12112_23_gram105_right.bind (run row12112Orientation.signs 9 0x986286526598829692869285956353828632)) = box12112_23_gram107_run0 := by decide +kernel

private theorem box12112_23_gram107_run : box12112_23_gram105_right.bind (run row12112Orientation.signs 9 0x986286526598829692869285956353828632) = box12112_23_gram107_run0 :=
  box12112_23_gram107_run0_eq

def box12112_23_gram107 : Tree 12 := .close 9 0x986286526598829692869285956353828632
private theorem box12112_23_gram107_checked : box12112_23_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram105_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram107_run (by decide +kernel)

def box12112_23_gram105 : Tree 12 := .split 4 0x9365958686326532 2 8 (-128356954598131) box12112_23_gram106 box12112_23_gram107
private theorem box12112_23_gram105_checked : box12112_23_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram101_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram105_run box12112_23_gram105_left_eq box12112_23_gram105_right_eq box12112_23_gram106_checked box12112_23_gram107_checked

def box12112_23_gram101 : Tree 12 := .split 1 0x5382 3 6 (-64010941841876) box12112_23_gram102 box12112_23_gram105
private theorem box12112_23_gram101_checked : box12112_23_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram100_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram101_run box12112_23_gram101_left_eq box12112_23_gram101_right_eq box12112_23_gram102_checked box12112_23_gram105_checked

private def box12112_23_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram100_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130))).map Grid.toRows)
private def box12112_23_gram108_run0 : Option (Grid 12) := box12112_23_gram108_run0Rows.map Grid.ofRows
private theorem box12112_23_gram108_run0_eq : (box12112_23_gram100_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130)) = box12112_23_gram108_run0 := by decide +kernel

private theorem box12112_23_gram108_run : box12112_23_gram100_right.bind (run row12112Orientation.signs 6 0x927191727132728386322130) = box12112_23_gram108_run0 :=
  box12112_23_gram108_run0_eq

private def box12112_23_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram108_run0 0 0 3 6 (-64010941841876) false).map Grid.toRows)
private def box12112_23_gram108_left : Option (Grid 12) := box12112_23_gram108_leftRows.map Grid.ofRows
private theorem box12112_23_gram108_left_eq : splitChild? row12112Orientation.signs box12112_23_gram108_run0 0 0 3 6 (-64010941841876) false = box12112_23_gram108_left := by decide +kernel

private def box12112_23_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram108_run0 0 0 3 6 (-64010941841876) true).map Grid.toRows)
private def box12112_23_gram108_right : Option (Grid 12) := box12112_23_gram108_rightRows.map Grid.ofRows
private theorem box12112_23_gram108_right_eq : splitChild? row12112Orientation.signs box12112_23_gram108_run0 0 0 3 6 (-64010941841876) true = box12112_23_gram108_right := by decide +kernel

private def box12112_23_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram108_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532))).map Grid.toRows)
private def box12112_23_gram109_run0 : Option (Grid 12) := box12112_23_gram109_run0Rows.map Grid.ofRows
private theorem box12112_23_gram109_run0_eq : (box12112_23_gram108_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532)) = box12112_23_gram109_run0 := by decide +kernel

private theorem box12112_23_gram109_run : box12112_23_gram108_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532) = box12112_23_gram109_run0 :=
  box12112_23_gram109_run0_eq

def box12112_23_gram109 : Tree 12 := .close 9 0x928692769285768395639562936286326532
private theorem box12112_23_gram109_checked : box12112_23_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram108_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram109_run (by decide +kernel)

private def box12112_23_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram108_right.bind (run row12112Orientation.signs 11 0x92869285956395825382956286328296926393626532))).map Grid.toRows)
private def box12112_23_gram110_run0 : Option (Grid 12) := box12112_23_gram110_run0Rows.map Grid.ofRows
private theorem box12112_23_gram110_run0_eq : (box12112_23_gram108_right.bind (run row12112Orientation.signs 11 0x92869285956395825382956286328296926393626532)) = box12112_23_gram110_run0 := by decide +kernel

private theorem box12112_23_gram110_run : box12112_23_gram108_right.bind (run row12112Orientation.signs 11 0x92869285956395825382956286328296926393626532) = box12112_23_gram110_run0 :=
  box12112_23_gram110_run0_eq

def box12112_23_gram110 : Tree 12 := .close 11 0x92869285956395825382956286328296926393626532
private theorem box12112_23_gram110_checked : box12112_23_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram108_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram110_run (by decide +kernel)

def box12112_23_gram108 : Tree 12 := .split 6 0x927191727132728386322130 3 6 (-64010941841876) box12112_23_gram109 box12112_23_gram110
private theorem box12112_23_gram108_checked : box12112_23_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram100_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram108_run box12112_23_gram108_left_eq box12112_23_gram108_right_eq box12112_23_gram109_checked box12112_23_gram110_checked

def box12112_23_gram100 : Tree 12 := .split 0 0x0 2 3 (38978760866757) box12112_23_gram101 box12112_23_gram108
private theorem box12112_23_gram100_checked : box12112_23_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram92_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram100_run box12112_23_gram100_left_eq box12112_23_gram100_right_eq box12112_23_gram101_checked box12112_23_gram108_checked

def box12112_23_gram92 : Tree 12 := .split 2 0x86737263 2 8 (-139582440434176) box12112_23_gram93 box12112_23_gram100
theorem box12112_23_gram92_checked : box12112_23_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram91_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram92_run box12112_23_gram92_left_eq box12112_23_gram92_right_eq box12112_23_gram93_checked box12112_23_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
