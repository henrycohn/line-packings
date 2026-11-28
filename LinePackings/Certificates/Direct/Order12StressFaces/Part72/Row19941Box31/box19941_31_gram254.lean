module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_31_gram254_run : box19941_31_gram214_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram214_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram214_right

private def box19941_31_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram214_right 0 0 1 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram254_left : Option (Grid 12) := box19941_31_gram254_leftRows.map Grid.ofRows
private theorem box19941_31_gram254_left_eq : splitChild? row19941Orientation.signs box19941_31_gram214_right 0 0 1 11 (52835198318171) false = box19941_31_gram254_left := by decide +kernel

private def box19941_31_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram214_right 0 0 1 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram254_right : Option (Grid 12) := box19941_31_gram254_rightRows.map Grid.ofRows
private theorem box19941_31_gram254_right_eq : splitChild? row19941Orientation.signs box19941_31_gram214_right 0 0 1 11 (52835198318171) true = box19941_31_gram254_right := by decide +kernel

private def box19941_31_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram254_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_31_gram255_run0 : Option (Grid 12) := box19941_31_gram255_run0Rows.map Grid.ofRows
private theorem box19941_31_gram255_run0_eq : (box19941_31_gram254_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_31_gram255_run0 := by decide +kernel

private theorem box19941_31_gram255_run : box19941_31_gram254_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_31_gram255_run0 :=
  box19941_31_gram255_run0_eq

private def box19941_31_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram255_run0 0 0 3 11 (-97653386698534) false).map Grid.toRows)
private def box19941_31_gram255_left : Option (Grid 12) := box19941_31_gram255_leftRows.map Grid.ofRows
private theorem box19941_31_gram255_left_eq : splitChild? row19941Orientation.signs box19941_31_gram255_run0 0 0 3 11 (-97653386698534) false = box19941_31_gram255_left := by decide +kernel

private def box19941_31_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram255_run0 0 0 3 11 (-97653386698534) true).map Grid.toRows)
private def box19941_31_gram255_right : Option (Grid 12) := box19941_31_gram255_rightRows.map Grid.ofRows
private theorem box19941_31_gram255_right_eq : splitChild? row19941Orientation.signs box19941_31_gram255_run0 0 0 3 11 (-97653386698534) true = box19941_31_gram255_right := by decide +kernel

private theorem box19941_31_gram256_run : box19941_31_gram255_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram255_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram255_left

private def box19941_31_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram255_left 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram256_left : Option (Grid 12) := box19941_31_gram256_leftRows.map Grid.ofRows
private theorem box19941_31_gram256_left_eq : splitChild? row19941Orientation.signs box19941_31_gram255_left 0 0 4 11 (97653386698533) false = box19941_31_gram256_left := by decide +kernel

private def box19941_31_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram255_left 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram256_right : Option (Grid 12) := box19941_31_gram256_rightRows.map Grid.ofRows
private theorem box19941_31_gram256_right_eq : splitChild? row19941Orientation.signs box19941_31_gram255_left 0 0 4 11 (97653386698533) true = box19941_31_gram256_right := by decide +kernel

private def box19941_31_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram256_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_31_gram257_run0 : Option (Grid 12) := box19941_31_gram257_run0Rows.map Grid.ofRows
private theorem box19941_31_gram257_run0_eq : (box19941_31_gram256_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_31_gram257_run0 := by decide +kernel

private theorem box19941_31_gram257_run : box19941_31_gram256_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_31_gram257_run0 :=
  box19941_31_gram257_run0_eq

private def box19941_31_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram257_run0 0 0 1 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram257_left : Option (Grid 12) := box19941_31_gram257_leftRows.map Grid.ofRows
private theorem box19941_31_gram257_left_eq : splitChild? row19941Orientation.signs box19941_31_gram257_run0 0 0 1 11 (41630651223080) false = box19941_31_gram257_left := by decide +kernel

private def box19941_31_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram257_run0 0 0 1 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram257_right : Option (Grid 12) := box19941_31_gram257_rightRows.map Grid.ofRows
private theorem box19941_31_gram257_right_eq : splitChild? row19941Orientation.signs box19941_31_gram257_run0 0 0 1 11 (41630651223080) true = box19941_31_gram257_right := by decide +kernel

private def box19941_31_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram257_left.bind (run row19941Orientation.signs 9 0xb0526571b21043ba42b5b052a3b1b251b031))).map Grid.toRows)
private def box19941_31_gram258_run0 : Option (Grid 12) := box19941_31_gram258_run0Rows.map Grid.ofRows
private theorem box19941_31_gram258_run0_eq : (box19941_31_gram257_left.bind (run row19941Orientation.signs 9 0xb0526571b21043ba42b5b052a3b1b251b031)) = box19941_31_gram258_run0 := by decide +kernel

private theorem box19941_31_gram258_run : box19941_31_gram257_left.bind (run row19941Orientation.signs 9 0xb0526571b21043ba42b5b052a3b1b251b031) = box19941_31_gram258_run0 :=
  box19941_31_gram258_run0_eq

private def box19941_31_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram258_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram258_left : Option (Grid 12) := box19941_31_gram258_leftRows.map Grid.ofRows
private theorem box19941_31_gram258_left_eq : splitChild? row19941Orientation.signs box19941_31_gram258_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram258_left := by decide +kernel

private def box19941_31_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram258_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram258_right : Option (Grid 12) := box19941_31_gram258_rightRows.map Grid.ofRows
private theorem box19941_31_gram258_right_eq : splitChild? row19941Orientation.signs box19941_31_gram258_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram258_right := by decide +kernel

private def box19941_31_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram258_left.bind (run row19941Orientation.signs 2 0xb731b031))).map Grid.toRows)
private def box19941_31_gram259_run0 : Option (Grid 12) := box19941_31_gram259_run0Rows.map Grid.ofRows
private theorem box19941_31_gram259_run0_eq : (box19941_31_gram258_left.bind (run row19941Orientation.signs 2 0xb731b031)) = box19941_31_gram259_run0 := by decide +kernel

private theorem box19941_31_gram259_run : box19941_31_gram258_left.bind (run row19941Orientation.signs 2 0xb731b031) = box19941_31_gram259_run0 :=
  box19941_31_gram259_run0_eq

private def box19941_31_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram259_run0 0 0 4 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram259_left : Option (Grid 12) := box19941_31_gram259_leftRows.map Grid.ofRows
private theorem box19941_31_gram259_left_eq : splitChild? row19941Orientation.signs box19941_31_gram259_run0 0 0 4 11 (86448839603442) false = box19941_31_gram259_left := by decide +kernel

private def box19941_31_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram259_run0 0 0 4 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram259_right : Option (Grid 12) := box19941_31_gram259_rightRows.map Grid.ofRows
private theorem box19941_31_gram259_right_eq : splitChild? row19941Orientation.signs box19941_31_gram259_run0 0 0 4 11 (86448839603442) true = box19941_31_gram259_right := by decide +kernel

private def box19941_31_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram259_left.bind (run row19941Orientation.signs 8 0x6320324042533240425354b143b140b1))).map Grid.toRows)
private def box19941_31_gram260_run0 : Option (Grid 12) := box19941_31_gram260_run0Rows.map Grid.ofRows
private theorem box19941_31_gram260_run0_eq : (box19941_31_gram259_left.bind (run row19941Orientation.signs 8 0x6320324042533240425354b143b140b1)) = box19941_31_gram260_run0 := by decide +kernel

private theorem box19941_31_gram260_run : box19941_31_gram259_left.bind (run row19941Orientation.signs 8 0x6320324042533240425354b143b140b1) = box19941_31_gram260_run0 :=
  box19941_31_gram260_run0_eq

private def box19941_31_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram260_run0 0 0 1 11 (36028377675535) false).map Grid.toRows)
private def box19941_31_gram260_left : Option (Grid 12) := box19941_31_gram260_leftRows.map Grid.ofRows
private theorem box19941_31_gram260_left_eq : splitChild? row19941Orientation.signs box19941_31_gram260_run0 0 0 1 11 (36028377675535) false = box19941_31_gram260_left := by decide +kernel

private def box19941_31_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram260_run0 0 0 1 11 (36028377675535) true).map Grid.toRows)
private def box19941_31_gram260_right : Option (Grid 12) := box19941_31_gram260_rightRows.map Grid.ofRows
private theorem box19941_31_gram260_right_eq : splitChild? row19941Orientation.signs box19941_31_gram260_run0 0 0 1 11 (36028377675535) true = box19941_31_gram260_right := by decide +kernel

private def box19941_31_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram260_left.bind (run row19941Orientation.signs 17 0x32512130321032b521535362653221b03240b21021b5425354b153b143b140b1b031))).map Grid.toRows)
private def box19941_31_gram261_run0 : Option (Grid 12) := box19941_31_gram261_run0Rows.map Grid.ofRows
private theorem box19941_31_gram261_run0_eq : (box19941_31_gram260_left.bind (run row19941Orientation.signs 17 0x32512130321032b521535362653221b03240b21021b5425354b153b143b140b1b031)) = box19941_31_gram261_run0 := by decide +kernel

private theorem box19941_31_gram261_run : box19941_31_gram260_left.bind (run row19941Orientation.signs 17 0x32512130321032b521535362653221b03240b21021b5425354b153b143b140b1b031) = box19941_31_gram261_run0 :=
  box19941_31_gram261_run0_eq

def box19941_31_gram261 : Tree 12 := .close 17 0x32512130321032b521535362653221b03240b21021b5425354b153b143b140b1b031
private theorem box19941_31_gram261_checked : box19941_31_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram260_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram261_run (by decide +kernel)

private def box19941_31_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram260_right.bind (run row19941Orientation.signs 12 0x10535362653250b153415041324042b554b143b140b1b051))).map Grid.toRows)
private def box19941_31_gram262_run0 : Option (Grid 12) := box19941_31_gram262_run0Rows.map Grid.ofRows
private theorem box19941_31_gram262_run0_eq : (box19941_31_gram260_right.bind (run row19941Orientation.signs 12 0x10535362653250b153415041324042b554b143b140b1b051)) = box19941_31_gram262_run0 := by decide +kernel

private theorem box19941_31_gram262_run : box19941_31_gram260_right.bind (run row19941Orientation.signs 12 0x10535362653250b153415041324042b554b143b140b1b051) = box19941_31_gram262_run0 :=
  box19941_31_gram262_run0_eq

def box19941_31_gram262 : Tree 12 := .close 12 0x10535362653250b153415041324042b554b143b140b1b051
private theorem box19941_31_gram262_checked : box19941_31_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram260_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram262_run (by decide +kernel)

def box19941_31_gram260 : Tree 12 := .split 8 0x6320324042533240425354b143b140b1 1 11 (36028377675535) box19941_31_gram261 box19941_31_gram262
private theorem box19941_31_gram260_checked : box19941_31_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram259_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram260_run box19941_31_gram260_left_eq box19941_31_gram260_right_eq box19941_31_gram261_checked box19941_31_gram262_checked

private def box19941_31_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram259_right.bind (run row19941Orientation.signs 13 0x3240632071b342536052b7a150413240a1b4425354b143b140b1))).map Grid.toRows)
private def box19941_31_gram263_run0 : Option (Grid 12) := box19941_31_gram263_run0Rows.map Grid.ofRows
private theorem box19941_31_gram263_run0_eq : (box19941_31_gram259_right.bind (run row19941Orientation.signs 13 0x3240632071b342536052b7a150413240a1b4425354b143b140b1)) = box19941_31_gram263_run0 := by decide +kernel

private theorem box19941_31_gram263_run : box19941_31_gram259_right.bind (run row19941Orientation.signs 13 0x3240632071b342536052b7a150413240a1b4425354b143b140b1) = box19941_31_gram263_run0 :=
  box19941_31_gram263_run0_eq

private def box19941_31_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram263_run0 0 0 4 11 (92051113150987) false).map Grid.toRows)
private def box19941_31_gram263_left : Option (Grid 12) := box19941_31_gram263_leftRows.map Grid.ofRows
private theorem box19941_31_gram263_left_eq : splitChild? row19941Orientation.signs box19941_31_gram263_run0 0 0 4 11 (92051113150987) false = box19941_31_gram263_left := by decide +kernel

private def box19941_31_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram263_run0 0 0 4 11 (92051113150987) true).map Grid.toRows)
private def box19941_31_gram263_right : Option (Grid 12) := box19941_31_gram263_rightRows.map Grid.ofRows
private theorem box19941_31_gram263_right_eq : splitChild? row19941Orientation.signs box19941_31_gram263_run0 0 0 4 11 (92051113150987) true = box19941_31_gram263_right := by decide +kernel

private def box19941_31_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram263_left.bind (run row19941Orientation.signs 32 0x53212130321032b5215353622130321021535362213032102153536232402130321042532153536240b13240213042535362b05240b150313240b25342535362b05250313240b21042532153536232404253536265323240425343b140b1))).map Grid.toRows)
private def box19941_31_gram264_run0 : Option (Grid 12) := box19941_31_gram264_run0Rows.map Grid.ofRows
private theorem box19941_31_gram264_run0_eq : (box19941_31_gram263_left.bind (run row19941Orientation.signs 32 0x53212130321032b5215353622130321021535362213032102153536232402130321042532153536240b13240213042535362b05240b150313240b25342535362b05250313240b21042532153536232404253536265323240425343b140b1)) = box19941_31_gram264_run0 := by decide +kernel

private def box19941_31_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram264_run0.bind (run row19941Orientation.signs 15 0x53212130321032b521535362213032102153536221303210215353623240))).map Grid.toRows)
private def box19941_31_gram264_run32 : Option (Grid 12) := box19941_31_gram264_run32Rows.map Grid.ofRows
private theorem box19941_31_gram264_run32_eq : (box19941_31_gram264_run0.bind (run row19941Orientation.signs 15 0x53212130321032b521535362213032102153536221303210215353623240)) = box19941_31_gram264_run32 := by decide +kernel

private theorem box19941_31_gram264_run : box19941_31_gram263_left.bind (run row19941Orientation.signs 47 0x53212130321032b5215353622130321021535362213032102153536232402130321042532153536240b13240213042535362b05240b150313240b25342535362b05250313240b21042532153536232404253536265323240425343b140b1) = box19941_31_gram264_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x53212130321032b5215353622130321021535362213032102153536232402130321042532153536240b13240213042535362b05240b150313240b25342535362b05250313240b21042532153536232404253536265323240425343b140b1 box19941_31_gram264_run0_eq (box19941_31_gram264_run32_eq)

def box19941_31_gram264 : Tree 12 := .close 47 0x53212130321032b5215353622130321021535362213032102153536232402130321042532153536240b13240213042535362b05240b150313240b25342535362b05250313240b21042532153536232404253536265323240425343b140b1
private theorem box19941_31_gram264_checked : box19941_31_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram263_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram264_run (by decide +kernel)

private def box19941_31_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram263_right.bind (run row19941Orientation.signs 32 0xb4535362543132102153536221b0321021535362b052503121b03210b25321535362b05221b03210b073b25321535362b052b7a1503121b03240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1))).map Grid.toRows)
private def box19941_31_gram265_run0 : Option (Grid 12) := box19941_31_gram265_run0Rows.map Grid.ofRows
private theorem box19941_31_gram265_run0_eq : (box19941_31_gram263_right.bind (run row19941Orientation.signs 32 0xb4535362543132102153536221b0321021535362b052503121b03210b25321535362b05221b03210b073b25321535362b052b7a1503121b03240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1)) = box19941_31_gram265_run0 := by decide +kernel

private def box19941_31_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram265_run0.bind (run row19941Orientation.signs 12 0xb4535362543132102153536221b0321021535362b0525031))).map Grid.toRows)
private def box19941_31_gram265_run32 : Option (Grid 12) := box19941_31_gram265_run32Rows.map Grid.ofRows
private theorem box19941_31_gram265_run32_eq : (box19941_31_gram265_run0.bind (run row19941Orientation.signs 12 0xb4535362543132102153536221b0321021535362b0525031)) = box19941_31_gram265_run32 := by decide +kernel

private theorem box19941_31_gram265_run : box19941_31_gram263_right.bind (run row19941Orientation.signs 44 0xb4535362543132102153536221b0321021535362b052503121b03210b25321535362b05221b03210b073b25321535362b052b7a1503121b03240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1) = box19941_31_gram265_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb4535362543132102153536221b0321021535362b052503121b03210b25321535362b05221b03210b073b25321535362b052b7a1503121b03240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1 box19941_31_gram265_run0_eq (box19941_31_gram265_run32_eq)

def box19941_31_gram265 : Tree 12 := .close 44 0xb4535362543132102153536221b0321021535362b052503121b03210b25321535362b05221b03210b073b25321535362b052b7a1503121b03240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1
private theorem box19941_31_gram265_checked : box19941_31_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram265_run (by decide +kernel)

def box19941_31_gram263 : Tree 12 := .split 13 0x3240632071b342536052b7a150413240a1b4425354b143b140b1 4 11 (92051113150987) box19941_31_gram264 box19941_31_gram265
private theorem box19941_31_gram263_checked : box19941_31_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram259_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram263_run box19941_31_gram263_left_eq box19941_31_gram263_right_eq box19941_31_gram264_checked box19941_31_gram265_checked

def box19941_31_gram259 : Tree 12 := .split 2 0xb731b031 4 11 (86448839603442) box19941_31_gram260 box19941_31_gram263
private theorem box19941_31_gram259_checked : box19941_31_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram258_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram259_run box19941_31_gram259_left_eq box19941_31_gram259_right_eq box19941_31_gram260_checked box19941_31_gram263_checked

private def box19941_31_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram258_right.bind (run row19941Orientation.signs 18 0x32512130321032b5215353626532532121b0632032102153b052325121b0b25353b1b031))).map Grid.toRows)
private def box19941_31_gram266_run0 : Option (Grid 12) := box19941_31_gram266_run0Rows.map Grid.ofRows
private theorem box19941_31_gram266_run0_eq : (box19941_31_gram258_right.bind (run row19941Orientation.signs 18 0x32512130321032b5215353626532532121b0632032102153b052325121b0b25353b1b031)) = box19941_31_gram266_run0 := by decide +kernel

private theorem box19941_31_gram266_run : box19941_31_gram258_right.bind (run row19941Orientation.signs 18 0x32512130321032b5215353626532532121b0632032102153b052325121b0b25353b1b031) = box19941_31_gram266_run0 :=
  box19941_31_gram266_run0_eq

def box19941_31_gram266 : Tree 12 := .close 18 0x32512130321032b5215353626532532121b0632032102153b052325121b0b25353b1b031
private theorem box19941_31_gram266_checked : box19941_31_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram258_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram266_run (by decide +kernel)

def box19941_31_gram258 : Tree 12 := .split 9 0xb0526571b21043ba42b5b052a3b1b251b031 3 11 (-108857933793625) box19941_31_gram259 box19941_31_gram266
private theorem box19941_31_gram258_checked : box19941_31_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram258_run box19941_31_gram258_left_eq box19941_31_gram258_right_eq box19941_31_gram259_checked box19941_31_gram266_checked

private def box19941_31_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram257_right.bind (run row19941Orientation.signs 24 0xb451543143b5b4535362653263203210215321503240531042b543b150b1435143b0b310b21050b454b140b1b051b031))).map Grid.toRows)
private def box19941_31_gram267_run0 : Option (Grid 12) := box19941_31_gram267_run0Rows.map Grid.ofRows
private theorem box19941_31_gram267_run0_eq : (box19941_31_gram257_right.bind (run row19941Orientation.signs 24 0xb451543143b5b4535362653263203210215321503240531042b543b150b1435143b0b310b21050b454b140b1b051b031)) = box19941_31_gram267_run0 := by decide +kernel

private theorem box19941_31_gram267_run : box19941_31_gram257_right.bind (run row19941Orientation.signs 24 0xb451543143b5b4535362653263203210215321503240531042b543b150b1435143b0b310b21050b454b140b1b051b031) = box19941_31_gram267_run0 :=
  box19941_31_gram267_run0_eq

def box19941_31_gram267 : Tree 12 := .close 24 0xb451543143b5b4535362653263203210215321503240531042b543b150b1435143b0b310b21050b454b140b1b051b031
private theorem box19941_31_gram267_checked : box19941_31_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram257_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram267_run (by decide +kernel)

def box19941_31_gram257 : Tree 12 := .split 1 0xa1b4 1 11 (41630651223080) box19941_31_gram258 box19941_31_gram267
private theorem box19941_31_gram257_checked : box19941_31_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram256_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram257_run box19941_31_gram257_left_eq box19941_31_gram257_right_eq box19941_31_gram258_checked box19941_31_gram267_checked

private def box19941_31_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram256_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_31_gram268_run0 : Option (Grid 12) := box19941_31_gram268_run0Rows.map Grid.ofRows
private theorem box19941_31_gram268_run0_eq : (box19941_31_gram256_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_31_gram268_run0 := by decide +kernel

private theorem box19941_31_gram268_run : box19941_31_gram256_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_31_gram268_run0 :=
  box19941_31_gram268_run0_eq

private def box19941_31_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram268_run0 0 0 1 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram268_left : Option (Grid 12) := box19941_31_gram268_leftRows.map Grid.ofRows
private theorem box19941_31_gram268_left_eq : splitChild? row19941Orientation.signs box19941_31_gram268_run0 0 0 1 11 (41630651223080) false = box19941_31_gram268_left := by decide +kernel

private def box19941_31_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram268_run0 0 0 1 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram268_right : Option (Grid 12) := box19941_31_gram268_rightRows.map Grid.ofRows
private theorem box19941_31_gram268_right_eq : splitChild? row19941Orientation.signs box19941_31_gram268_run0 0 0 1 11 (41630651223080) true = box19941_31_gram268_right := by decide +kernel

private def box19941_31_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram268_left.bind (run row19941Orientation.signs 14 0x6320b0526052657150416120b21043ba605254b1a3b150b140b1b031))).map Grid.toRows)
private def box19941_31_gram269_run0 : Option (Grid 12) := box19941_31_gram269_run0Rows.map Grid.ofRows
private theorem box19941_31_gram269_run0_eq : (box19941_31_gram268_left.bind (run row19941Orientation.signs 14 0x6320b0526052657150416120b21043ba605254b1a3b150b140b1b031)) = box19941_31_gram269_run0 := by decide +kernel

private theorem box19941_31_gram269_run : box19941_31_gram268_left.bind (run row19941Orientation.signs 14 0x6320b0526052657150416120b21043ba605254b1a3b150b140b1b031) = box19941_31_gram269_run0 :=
  box19941_31_gram269_run0_eq

private def box19941_31_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram269_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram269_left : Option (Grid 12) := box19941_31_gram269_leftRows.map Grid.ofRows
private theorem box19941_31_gram269_left_eq : splitChild? row19941Orientation.signs box19941_31_gram269_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram269_left := by decide +kernel

private def box19941_31_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram269_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram269_right : Option (Grid 12) := box19941_31_gram269_rightRows.map Grid.ofRows
private theorem box19941_31_gram269_right_eq : splitChild? row19941Orientation.signs box19941_31_gram269_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram269_right := by decide +kernel

private theorem box19941_31_gram270_run : box19941_31_gram269_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram269_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram269_left

private def box19941_31_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram269_left 0 0 4 11 (108857933793623) false).map Grid.toRows)
private def box19941_31_gram270_left : Option (Grid 12) := box19941_31_gram270_leftRows.map Grid.ofRows
private theorem box19941_31_gram270_left_eq : splitChild? row19941Orientation.signs box19941_31_gram269_left 0 0 4 11 (108857933793623) false = box19941_31_gram270_left := by decide +kernel

private def box19941_31_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram269_left 0 0 4 11 (108857933793623) true).map Grid.toRows)
private def box19941_31_gram270_right : Option (Grid 12) := box19941_31_gram270_rightRows.map Grid.ofRows
private theorem box19941_31_gram270_right_eq : splitChild? row19941Orientation.signs box19941_31_gram269_left 0 0 4 11 (108857933793623) true = box19941_31_gram270_right := by decide +kernel

private theorem box19941_31_gram271_run : box19941_31_gram270_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram270_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram270_left

private def box19941_31_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram270_left 0 0 1 11 (36028377675535) false).map Grid.toRows)
private def box19941_31_gram271_left : Option (Grid 12) := box19941_31_gram271_leftRows.map Grid.ofRows
private theorem box19941_31_gram271_left_eq : splitChild? row19941Orientation.signs box19941_31_gram270_left 0 0 1 11 (36028377675535) false = box19941_31_gram271_left := by decide +kernel

private def box19941_31_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram270_left 0 0 1 11 (36028377675535) true).map Grid.toRows)
private def box19941_31_gram271_right : Option (Grid 12) := box19941_31_gram271_rightRows.map Grid.ofRows
private theorem box19941_31_gram271_right_eq : splitChild? row19941Orientation.signs box19941_31_gram270_left 0 0 1 11 (36028377675535) true = box19941_31_gram271_right := by decide +kernel

private def box19941_31_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram271_left.bind (run row19941Orientation.signs 12 0x312032b52153536265323240425354b153b143b140b1b031))).map Grid.toRows)
private def box19941_31_gram272_run0 : Option (Grid 12) := box19941_31_gram272_run0Rows.map Grid.ofRows
private theorem box19941_31_gram272_run0_eq : (box19941_31_gram271_left.bind (run row19941Orientation.signs 12 0x312032b52153536265323240425354b153b143b140b1b031)) = box19941_31_gram272_run0 := by decide +kernel

private theorem box19941_31_gram272_run : box19941_31_gram271_left.bind (run row19941Orientation.signs 12 0x312032b52153536265323240425354b153b143b140b1b031) = box19941_31_gram272_run0 :=
  box19941_31_gram272_run0_eq

def box19941_31_gram272 : Tree 12 := .close 12 0x312032b52153536265323240425354b153b143b140b1b031
private theorem box19941_31_gram272_checked : box19941_31_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram271_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram272_run (by decide +kernel)

private def box19941_31_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram271_right.bind (run row19941Orientation.signs 11 0x10535362653250b15041324042b554b143b140b1b051))).map Grid.toRows)
private def box19941_31_gram273_run0 : Option (Grid 12) := box19941_31_gram273_run0Rows.map Grid.ofRows
private theorem box19941_31_gram273_run0_eq : (box19941_31_gram271_right.bind (run row19941Orientation.signs 11 0x10535362653250b15041324042b554b143b140b1b051)) = box19941_31_gram273_run0 := by decide +kernel

private theorem box19941_31_gram273_run : box19941_31_gram271_right.bind (run row19941Orientation.signs 11 0x10535362653250b15041324042b554b143b140b1b051) = box19941_31_gram273_run0 :=
  box19941_31_gram273_run0_eq

def box19941_31_gram273 : Tree 12 := .close 11 0x10535362653250b15041324042b554b143b140b1b051
private theorem box19941_31_gram273_checked : box19941_31_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram271_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram273_run (by decide +kernel)

def box19941_31_gram271 : Tree 12 := .split 0 0x0 1 11 (36028377675535) box19941_31_gram272 box19941_31_gram273
private theorem box19941_31_gram271_checked : box19941_31_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram271_run box19941_31_gram271_left_eq box19941_31_gram271_right_eq box19941_31_gram272_checked box19941_31_gram273_checked

private def box19941_31_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram270_right.bind (run row19941Orientation.signs 11 0x43b553623210215353626532324042b554b143b140b1))).map Grid.toRows)
private def box19941_31_gram274_run0 : Option (Grid 12) := box19941_31_gram274_run0Rows.map Grid.ofRows
private theorem box19941_31_gram274_run0_eq : (box19941_31_gram270_right.bind (run row19941Orientation.signs 11 0x43b553623210215353626532324042b554b143b140b1)) = box19941_31_gram274_run0 := by decide +kernel

private theorem box19941_31_gram274_run : box19941_31_gram270_right.bind (run row19941Orientation.signs 11 0x43b553623210215353626532324042b554b143b140b1) = box19941_31_gram274_run0 :=
  box19941_31_gram274_run0_eq

def box19941_31_gram274 : Tree 12 := .close 11 0x43b553623210215353626532324042b554b143b140b1
private theorem box19941_31_gram274_checked : box19941_31_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram270_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram274_run (by decide +kernel)

def box19941_31_gram270 : Tree 12 := .split 0 0x0 4 11 (108857933793623) box19941_31_gram271 box19941_31_gram274
private theorem box19941_31_gram270_checked : box19941_31_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram269_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram270_run box19941_31_gram270_left_eq box19941_31_gram270_right_eq box19941_31_gram271_checked box19941_31_gram274_checked

private def box19941_31_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram269_right.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b03240425353b143b140b1b031))).map Grid.toRows)
private def box19941_31_gram275_run0 : Option (Grid 12) := box19941_31_gram275_run0Rows.map Grid.ofRows
private theorem box19941_31_gram275_run0_eq : (box19941_31_gram269_right.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b03240425353b143b140b1b031)) = box19941_31_gram275_run0 := by decide +kernel

private theorem box19941_31_gram275_run : box19941_31_gram269_right.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b03240425353b143b140b1b031) = box19941_31_gram275_run0 :=
  box19941_31_gram275_run0_eq

def box19941_31_gram275 : Tree 12 := .close 14 0x52b3b2535362321021535362653221b03240425353b143b140b1b031
private theorem box19941_31_gram275_checked : box19941_31_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram269_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram275_run (by decide +kernel)

def box19941_31_gram269 : Tree 12 := .split 14 0x6320b0526052657150416120b21043ba605254b1a3b150b140b1b031 3 11 (-108857933793625) box19941_31_gram270 box19941_31_gram275
private theorem box19941_31_gram269_checked : box19941_31_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram269_run box19941_31_gram269_left_eq box19941_31_gram269_right_eq box19941_31_gram270_checked box19941_31_gram275_checked

private def box19941_31_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram268_right.bind (run row19941Orientation.signs 22 0x43b55362321021535362215032406520531042b543b150b14051504143b0b310b21050b454b140b1b051b031))).map Grid.toRows)
private def box19941_31_gram276_run0 : Option (Grid 12) := box19941_31_gram276_run0Rows.map Grid.ofRows
private theorem box19941_31_gram276_run0_eq : (box19941_31_gram268_right.bind (run row19941Orientation.signs 22 0x43b55362321021535362215032406520531042b543b150b14051504143b0b310b21050b454b140b1b051b031)) = box19941_31_gram276_run0 := by decide +kernel

private theorem box19941_31_gram276_run : box19941_31_gram268_right.bind (run row19941Orientation.signs 22 0x43b55362321021535362215032406520531042b543b150b14051504143b0b310b21050b454b140b1b051b031) = box19941_31_gram276_run0 :=
  box19941_31_gram276_run0_eq

def box19941_31_gram276 : Tree 12 := .close 22 0x43b55362321021535362215032406520531042b543b150b14051504143b0b310b21050b454b140b1b051b031
private theorem box19941_31_gram276_checked : box19941_31_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram268_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram276_run (by decide +kernel)

def box19941_31_gram268 : Tree 12 := .split 1 0xa1b4 1 11 (41630651223080) box19941_31_gram269 box19941_31_gram276
private theorem box19941_31_gram268_checked : box19941_31_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram256_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram268_run box19941_31_gram268_left_eq box19941_31_gram268_right_eq box19941_31_gram269_checked box19941_31_gram276_checked

def box19941_31_gram256 : Tree 12 := .split 0 0x0 4 11 (97653386698533) box19941_31_gram257 box19941_31_gram268
private theorem box19941_31_gram256_checked : box19941_31_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram255_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram256_run box19941_31_gram256_left_eq box19941_31_gram256_right_eq box19941_31_gram257_checked box19941_31_gram268_checked

private def box19941_31_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram255_right.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231))).map Grid.toRows)
private def box19941_31_gram277_run0 : Option (Grid 12) := box19941_31_gram277_run0Rows.map Grid.ofRows
private theorem box19941_31_gram277_run0_eq : (box19941_31_gram255_right.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231)) = box19941_31_gram277_run0 := by decide +kernel

private theorem box19941_31_gram277_run : box19941_31_gram255_right.bind (run row19941Orientation.signs 6 0xb3523251213032b5b253b231) = box19941_31_gram277_run0 :=
  box19941_31_gram277_run0_eq

def box19941_31_gram277 : Tree 12 := .close 6 0xb3523251213032b5b253b231
private theorem box19941_31_gram277_checked : box19941_31_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram255_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram277_run (by decide +kernel)

def box19941_31_gram255 : Tree 12 := .split 1 0xb051 3 11 (-97653386698534) box19941_31_gram256 box19941_31_gram277
private theorem box19941_31_gram255_checked : box19941_31_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram254_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram255_run box19941_31_gram255_left_eq box19941_31_gram255_right_eq box19941_31_gram256_checked box19941_31_gram277_checked

private theorem box19941_31_gram278_run : box19941_31_gram254_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram254_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram254_right

private def box19941_31_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram254_right 0 0 3 11 (-97653386698534) false).map Grid.toRows)
private def box19941_31_gram278_left : Option (Grid 12) := box19941_31_gram278_leftRows.map Grid.ofRows
private theorem box19941_31_gram278_left_eq : splitChild? row19941Orientation.signs box19941_31_gram254_right 0 0 3 11 (-97653386698534) false = box19941_31_gram278_left := by decide +kernel

private def box19941_31_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram254_right 0 0 3 11 (-97653386698534) true).map Grid.toRows)
private def box19941_31_gram278_right : Option (Grid 12) := box19941_31_gram278_rightRows.map Grid.ofRows
private theorem box19941_31_gram278_right_eq : splitChild? row19941Orientation.signs box19941_31_gram254_right 0 0 3 11 (-97653386698534) true = box19941_31_gram278_right := by decide +kernel

private theorem box19941_31_gram279_run : box19941_31_gram278_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram278_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram278_left

private def box19941_31_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram278_left 0 0 4 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram279_left : Option (Grid 12) := box19941_31_gram279_leftRows.map Grid.ofRows
private theorem box19941_31_gram279_left_eq : splitChild? row19941Orientation.signs box19941_31_gram278_left 0 0 4 11 (97653386698533) false = box19941_31_gram279_left := by decide +kernel

private def box19941_31_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram278_left 0 0 4 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram279_right : Option (Grid 12) := box19941_31_gram279_rightRows.map Grid.ofRows
private theorem box19941_31_gram279_right_eq : splitChild? row19941Orientation.signs box19941_31_gram278_left 0 0 4 11 (97653386698533) true = box19941_31_gram279_right := by decide +kernel

private theorem box19941_31_gram280_run : box19941_31_gram279_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram279_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram279_left

private def box19941_31_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram279_left 0 0 1 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram280_left : Option (Grid 12) := box19941_31_gram280_leftRows.map Grid.ofRows
private theorem box19941_31_gram280_left_eq : splitChild? row19941Orientation.signs box19941_31_gram279_left 0 0 1 11 (64039745413261) false = box19941_31_gram280_left := by decide +kernel

private def box19941_31_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram279_left 0 0 1 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram280_right : Option (Grid 12) := box19941_31_gram280_rightRows.map Grid.ofRows
private theorem box19941_31_gram280_right_eq : splitChild? row19941Orientation.signs box19941_31_gram279_left 0 0 1 11 (64039745413261) true = box19941_31_gram280_right := by decide +kernel

private def box19941_31_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram280_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_31_gram281_run0 : Option (Grid 12) := box19941_31_gram281_run0Rows.map Grid.ofRows
private theorem box19941_31_gram281_run0_eq : (box19941_31_gram280_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_31_gram281_run0 := by decide +kernel

private theorem box19941_31_gram281_run : box19941_31_gram280_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_31_gram281_run0 :=
  box19941_31_gram281_run0_eq

private def box19941_31_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram281_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram281_left : Option (Grid 12) := box19941_31_gram281_leftRows.map Grid.ofRows
private theorem box19941_31_gram281_left_eq : splitChild? row19941Orientation.signs box19941_31_gram281_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram281_left := by decide +kernel

private def box19941_31_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram281_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram281_right : Option (Grid 12) := box19941_31_gram281_rightRows.map Grid.ofRows
private theorem box19941_31_gram281_right_eq : splitChild? row19941Orientation.signs box19941_31_gram281_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram281_right := by decide +kernel

private def box19941_31_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram281_left.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_31_gram282_run0 : Option (Grid 12) := box19941_31_gram282_run0Rows.map Grid.ofRows
private theorem box19941_31_gram282_run0_eq : (box19941_31_gram281_left.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3)) = box19941_31_gram282_run0 := by decide +kernel

private theorem box19941_31_gram282_run : box19941_31_gram281_left.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3) = box19941_31_gram282_run0 :=
  box19941_31_gram282_run0_eq

def box19941_31_gram282 : Tree 12 := .close 13 0x53623210215353b121506520531050b1b031b073708187b381b3
private theorem box19941_31_gram282_checked : box19941_31_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram281_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram282_run (by decide +kernel)

private def box19941_31_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram281_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram283_run0 : Option (Grid 12) := box19941_31_gram283_run0Rows.map Grid.ofRows
private theorem box19941_31_gram283_run0_eq : (box19941_31_gram281_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram283_run0 := by decide +kernel

private theorem box19941_31_gram283_run : box19941_31_gram281_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram283_run0 :=
  box19941_31_gram283_run0_eq

def box19941_31_gram283 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram283_checked : box19941_31_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram283_run (by decide +kernel)

def box19941_31_gram281 : Tree 12 := .split 1 0xb051 3 11 (-108857933793625) box19941_31_gram282 box19941_31_gram283
private theorem box19941_31_gram281_checked : box19941_31_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram280_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram281_run box19941_31_gram281_left_eq box19941_31_gram281_right_eq box19941_31_gram282_checked box19941_31_gram283_checked

private def box19941_31_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram280_right.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_31_gram284_run0 : Option (Grid 12) := box19941_31_gram284_run0Rows.map Grid.ofRows
private theorem box19941_31_gram284_run0_eq : (box19941_31_gram280_right.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_31_gram284_run0 := by decide +kernel

private theorem box19941_31_gram284_run : box19941_31_gram280_right.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_31_gram284_run0 :=
  box19941_31_gram284_run0_eq

private def box19941_31_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram284_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram284_left : Option (Grid 12) := box19941_31_gram284_leftRows.map Grid.ofRows
private theorem box19941_31_gram284_left_eq : splitChild? row19941Orientation.signs box19941_31_gram284_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram284_left := by decide +kernel

private def box19941_31_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram284_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram284_right : Option (Grid 12) := box19941_31_gram284_rightRows.map Grid.ofRows
private theorem box19941_31_gram284_right_eq : splitChild? row19941Orientation.signs box19941_31_gram284_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram284_right := by decide +kernel

private def box19941_31_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram284_left.bind (run row19941Orientation.signs 27 0x71bab1a7b741b73174bab741743074ba71bab7a4b7417031743074ba71ba43b143b0b73040b1b0317031b073708171ba87b381b3b731))).map Grid.toRows)
private def box19941_31_gram285_run0 : Option (Grid 12) := box19941_31_gram285_run0Rows.map Grid.ofRows
private theorem box19941_31_gram285_run0_eq : (box19941_31_gram284_left.bind (run row19941Orientation.signs 27 0x71bab1a7b741b73174bab741743074ba71bab7a4b7417031743074ba71ba43b143b0b73040b1b0317031b073708171ba87b381b3b731)) = box19941_31_gram285_run0 := by decide +kernel

private theorem box19941_31_gram285_run : box19941_31_gram284_left.bind (run row19941Orientation.signs 27 0x71bab1a7b741b73174bab741743074ba71bab7a4b7417031743074ba71ba43b143b0b73040b1b0317031b073708171ba87b381b3b731) = box19941_31_gram285_run0 :=
  box19941_31_gram285_run0_eq

def box19941_31_gram285 : Tree 12 := .close 27 0x71bab1a7b741b73174bab741743074ba71bab7a4b7417031743074ba71ba43b143b0b73040b1b0317031b073708171ba87b381b3b731
private theorem box19941_31_gram285_checked : box19941_31_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram284_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram285_run (by decide +kernel)

private def box19941_31_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram284_right.bind (run row19941Orientation.signs 5 0x10b3b04343b143baa3b1))).map Grid.toRows)
private def box19941_31_gram286_run0 : Option (Grid 12) := box19941_31_gram286_run0Rows.map Grid.ofRows
private theorem box19941_31_gram286_run0_eq : (box19941_31_gram284_right.bind (run row19941Orientation.signs 5 0x10b3b04343b143baa3b1)) = box19941_31_gram286_run0 := by decide +kernel

private theorem box19941_31_gram286_run : box19941_31_gram284_right.bind (run row19941Orientation.signs 5 0x10b3b04343b143baa3b1) = box19941_31_gram286_run0 :=
  box19941_31_gram286_run0_eq

def box19941_31_gram286 : Tree 12 := .close 5 0x10b3b04343b143baa3b1
private theorem box19941_31_gram286_checked : box19941_31_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram286_run (by decide +kernel)

def box19941_31_gram284 : Tree 12 := .split 2 0xa1b4b051 3 11 (-108857933793625) box19941_31_gram285 box19941_31_gram286
private theorem box19941_31_gram284_checked : box19941_31_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram280_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram284_run box19941_31_gram284_left_eq box19941_31_gram284_right_eq box19941_31_gram285_checked box19941_31_gram286_checked

def box19941_31_gram280 : Tree 12 := .split 0 0x0 1 11 (64039745413261) box19941_31_gram281 box19941_31_gram284
private theorem box19941_31_gram280_checked : box19941_31_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram279_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram280_run box19941_31_gram280_left_eq box19941_31_gram280_right_eq box19941_31_gram281_checked box19941_31_gram284_checked

private theorem box19941_31_gram287_run : box19941_31_gram279_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram279_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram279_right

private def box19941_31_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram279_right 0 0 1 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram287_left : Option (Grid 12) := box19941_31_gram287_leftRows.map Grid.ofRows
private theorem box19941_31_gram287_left_eq : splitChild? row19941Orientation.signs box19941_31_gram279_right 0 0 1 11 (64039745413261) false = box19941_31_gram287_left := by decide +kernel

private def box19941_31_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram279_right 0 0 1 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram287_right : Option (Grid 12) := box19941_31_gram287_rightRows.map Grid.ofRows
private theorem box19941_31_gram287_right_eq : splitChild? row19941Orientation.signs box19941_31_gram279_right 0 0 1 11 (64039745413261) true = box19941_31_gram287_right := by decide +kernel

private def box19941_31_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram287_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_31_gram288_run0 : Option (Grid 12) := box19941_31_gram288_run0Rows.map Grid.ofRows
private theorem box19941_31_gram288_run0_eq : (box19941_31_gram287_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_31_gram288_run0 := by decide +kernel

private theorem box19941_31_gram288_run : box19941_31_gram287_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_31_gram288_run0 :=
  box19941_31_gram288_run0_eq

private def box19941_31_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram288_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram288_left : Option (Grid 12) := box19941_31_gram288_leftRows.map Grid.ofRows
private theorem box19941_31_gram288_left_eq : splitChild? row19941Orientation.signs box19941_31_gram288_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram288_left := by decide +kernel

private def box19941_31_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram288_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram288_right : Option (Grid 12) := box19941_31_gram288_rightRows.map Grid.ofRows
private theorem box19941_31_gram288_right_eq : splitChild? row19941Orientation.signs box19941_31_gram288_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram288_right := by decide +kernel

private def box19941_31_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram288_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_31_gram289_run0 : Option (Grid 12) := box19941_31_gram289_run0Rows.map Grid.ofRows
private theorem box19941_31_gram289_run0_eq : (box19941_31_gram288_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731)) = box19941_31_gram289_run0 := by decide +kernel

private theorem box19941_31_gram289_run : box19941_31_gram288_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731) = box19941_31_gram289_run0 :=
  box19941_31_gram289_run0_eq

def box19941_31_gram289 : Tree 12 := .close 6 0xa7b1b7a1b74174ba71bab731
private theorem box19941_31_gram289_checked : box19941_31_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram288_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram289_run (by decide +kernel)

private def box19941_31_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram288_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram290_run0 : Option (Grid 12) := box19941_31_gram290_run0Rows.map Grid.ofRows
private theorem box19941_31_gram290_run0_eq : (box19941_31_gram288_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram290_run0 := by decide +kernel

private theorem box19941_31_gram290_run : box19941_31_gram288_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram290_run0 :=
  box19941_31_gram290_run0_eq

def box19941_31_gram290 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram290_checked : box19941_31_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram288_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram290_run (by decide +kernel)

def box19941_31_gram288 : Tree 12 := .split 2 0xa1b4b051 3 11 (-108857933793625) box19941_31_gram289 box19941_31_gram290
private theorem box19941_31_gram288_checked : box19941_31_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram287_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram288_run box19941_31_gram288_left_eq box19941_31_gram288_right_eq box19941_31_gram289_checked box19941_31_gram290_checked

private def box19941_31_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram287_right.bind (run row19941Orientation.signs 8 0xb07370b4405174baa1b454b1b051b731))).map Grid.toRows)
private def box19941_31_gram291_run0 : Option (Grid 12) := box19941_31_gram291_run0Rows.map Grid.ofRows
private theorem box19941_31_gram291_run0_eq : (box19941_31_gram287_right.bind (run row19941Orientation.signs 8 0xb07370b4405174baa1b454b1b051b731)) = box19941_31_gram291_run0 := by decide +kernel

private theorem box19941_31_gram291_run : box19941_31_gram287_right.bind (run row19941Orientation.signs 8 0xb07370b4405174baa1b454b1b051b731) = box19941_31_gram291_run0 :=
  box19941_31_gram291_run0_eq

private def box19941_31_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram291_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
private def box19941_31_gram291_left : Option (Grid 12) := box19941_31_gram291_leftRows.map Grid.ofRows
private theorem box19941_31_gram291_left_eq : splitChild? row19941Orientation.signs box19941_31_gram291_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram291_left := by decide +kernel

private def box19941_31_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram291_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
private def box19941_31_gram291_right : Option (Grid 12) := box19941_31_gram291_rightRows.map Grid.ofRows
private theorem box19941_31_gram291_right_eq : splitChild? row19941Orientation.signs box19941_31_gram291_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram291_right := by decide +kernel

private def box19941_31_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram291_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_31_gram292_run0 : Option (Grid 12) := box19941_31_gram292_run0Rows.map Grid.ofRows
private theorem box19941_31_gram292_run0_eq : (box19941_31_gram291_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731)) = box19941_31_gram292_run0 := by decide +kernel

private theorem box19941_31_gram292_run : box19941_31_gram291_left.bind (run row19941Orientation.signs 6 0xb7a474b1b7a1b74174bab731) = box19941_31_gram292_run0 :=
  box19941_31_gram292_run0_eq

def box19941_31_gram292 : Tree 12 := .close 6 0xb7a474b1b7a1b74174bab731
private theorem box19941_31_gram292_checked : box19941_31_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram291_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram292_run (by decide +kernel)

private def box19941_31_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram291_right.bind (run row19941Orientation.signs 2 0x10b3b031))).map Grid.toRows)
private def box19941_31_gram293_run0 : Option (Grid 12) := box19941_31_gram293_run0Rows.map Grid.ofRows
private theorem box19941_31_gram293_run0_eq : (box19941_31_gram291_right.bind (run row19941Orientation.signs 2 0x10b3b031)) = box19941_31_gram293_run0 := by decide +kernel

private theorem box19941_31_gram293_run : box19941_31_gram291_right.bind (run row19941Orientation.signs 2 0x10b3b031) = box19941_31_gram293_run0 :=
  box19941_31_gram293_run0_eq

def box19941_31_gram293 : Tree 12 := .close 2 0x10b3b031
private theorem box19941_31_gram293_checked : box19941_31_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram291_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram293_run (by decide +kernel)

def box19941_31_gram291 : Tree 12 := .split 8 0xb07370b4405174baa1b454b1b051b731 3 11 (-108857933793625) box19941_31_gram292 box19941_31_gram293
private theorem box19941_31_gram291_checked : box19941_31_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram287_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram291_run box19941_31_gram291_left_eq box19941_31_gram291_right_eq box19941_31_gram292_checked box19941_31_gram293_checked

def box19941_31_gram287 : Tree 12 := .split 0 0x0 1 11 (64039745413261) box19941_31_gram288 box19941_31_gram291
private theorem box19941_31_gram287_checked : box19941_31_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram279_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram287_run box19941_31_gram287_left_eq box19941_31_gram287_right_eq box19941_31_gram288_checked box19941_31_gram291_checked

def box19941_31_gram279 : Tree 12 := .split 0 0x0 4 11 (97653386698533) box19941_31_gram280 box19941_31_gram287
private theorem box19941_31_gram279_checked : box19941_31_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram278_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram279_run box19941_31_gram279_left_eq box19941_31_gram279_right_eq box19941_31_gram280_checked box19941_31_gram287_checked

private def box19941_31_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram278_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1))).map Grid.toRows)
private def box19941_31_gram294_run0 : Option (Grid 12) := box19941_31_gram294_run0Rows.map Grid.ofRows
private theorem box19941_31_gram294_run0_eq : (box19941_31_gram278_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1)) = box19941_31_gram294_run0 := by decide +kernel

private theorem box19941_31_gram294_run : box19941_31_gram278_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1) = box19941_31_gram294_run0 :=
  box19941_31_gram294_run0_eq

def box19941_31_gram294 : Tree 12 := .close 5 0xb051b0315031b08353b1
private theorem box19941_31_gram294_checked : box19941_31_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram278_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram294_run (by decide +kernel)

def box19941_31_gram278 : Tree 12 := .split 0 0x0 3 11 (-97653386698534) box19941_31_gram279 box19941_31_gram294
private theorem box19941_31_gram278_checked : box19941_31_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram254_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram278_run box19941_31_gram278_left_eq box19941_31_gram278_right_eq box19941_31_gram279_checked box19941_31_gram294_checked

def box19941_31_gram254 : Tree 12 := .split 0 0x0 1 11 (52835198318171) box19941_31_gram255 box19941_31_gram278
theorem box19941_31_gram254_checked : box19941_31_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram214_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram254_run box19941_31_gram254_left_eq box19941_31_gram254_right_eq box19941_31_gram255_checked box19941_31_gram278_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
