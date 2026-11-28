module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram729_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_22_gram739_run0 : Option (Grid 12) := box12112_22_gram739_run0Rows.map Grid.ofRows
private theorem box12112_22_gram739_run0_eq : (box12112_22_gram729_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_22_gram739_run0 := by decide +kernel

private theorem box12112_22_gram739_run : box12112_22_gram729_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_22_gram739_run0 :=
  box12112_22_gram739_run0_eq

private def box12112_22_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram739_run0 0 0 3 6 (89527927366841) false).map Grid.toRows)
private def box12112_22_gram739_left : Option (Grid 12) := box12112_22_gram739_leftRows.map Grid.ofRows
private theorem box12112_22_gram739_left_eq : splitChild? row12112Orientation.signs box12112_22_gram739_run0 0 0 3 6 (89527927366841) false = box12112_22_gram739_left := by decide +kernel

private def box12112_22_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram739_run0 0 0 3 6 (89527927366841) true).map Grid.toRows)
private def box12112_22_gram739_right : Option (Grid 12) := box12112_22_gram739_rightRows.map Grid.ofRows
private theorem box12112_22_gram739_right_eq : splitChild? row12112Orientation.signs box12112_22_gram739_run0 0 0 3 6 (89527927366841) true = box12112_22_gram739_right := by decide +kernel

private def box12112_22_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram739_left.bind (run row12112Orientation.signs 4 0x7683516265326132))).map Grid.toRows)
private def box12112_22_gram740_run0 : Option (Grid 12) := box12112_22_gram740_run0Rows.map Grid.ofRows
private theorem box12112_22_gram740_run0_eq : (box12112_22_gram739_left.bind (run row12112Orientation.signs 4 0x7683516265326132)) = box12112_22_gram740_run0 := by decide +kernel

private theorem box12112_22_gram740_run : box12112_22_gram739_left.bind (run row12112Orientation.signs 4 0x7683516265326132) = box12112_22_gram740_run0 :=
  box12112_22_gram740_run0_eq

private def box12112_22_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram740_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram740_left : Option (Grid 12) := box12112_22_gram740_leftRows.map Grid.ofRows
private theorem box12112_22_gram740_left_eq : splitChild? row12112Orientation.signs box12112_22_gram740_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram740_left := by decide +kernel

private def box12112_22_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram740_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram740_right : Option (Grid 12) := box12112_22_gram740_rightRows.map Grid.ofRows
private theorem box12112_22_gram740_right_eq : splitChild? row12112Orientation.signs box12112_22_gram740_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram740_right := by decide +kernel

private def box12112_22_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram740_left.bind (run row12112Orientation.signs 3 0xb162b263a285))).map Grid.toRows)
private def box12112_22_gram741_run0 : Option (Grid 12) := box12112_22_gram741_run0Rows.map Grid.ofRows
private theorem box12112_22_gram741_run0_eq : (box12112_22_gram740_left.bind (run row12112Orientation.signs 3 0xb162b263a285)) = box12112_22_gram741_run0 := by decide +kernel

private theorem box12112_22_gram741_run : box12112_22_gram740_left.bind (run row12112Orientation.signs 3 0xb162b263a285) = box12112_22_gram741_run0 :=
  box12112_22_gram741_run0_eq

private def box12112_22_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram741_run0 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram741_left : Option (Grid 12) := box12112_22_gram741_leftRows.map Grid.ofRows
private theorem box12112_22_gram741_left_eq : splitChild? row12112Orientation.signs box12112_22_gram741_run0 0 0 2 3 (64717047700981) false = box12112_22_gram741_left := by decide +kernel

private def box12112_22_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram741_run0 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram741_right : Option (Grid 12) := box12112_22_gram741_rightRows.map Grid.ofRows
private theorem box12112_22_gram741_right_eq : splitChild? row12112Orientation.signs box12112_22_gram741_run0 0 0 2 3 (64717047700981) true = box12112_22_gram741_right := by decide +kernel

private def box12112_22_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram741_left.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b263b372b362b263b372a7217285a194b263b37291729271752172857521728371838152813251322130))).map Grid.toRows)
private def box12112_22_gram742_run0 : Option (Grid 12) := box12112_22_gram742_run0Rows.map Grid.ofRows
private theorem box12112_22_gram742_run0_eq : (box12112_22_gram741_left.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b263b372b362b263b372a7217285a194b263b37291729271752172857521728371838152813251322130)) = box12112_22_gram742_run0 := by decide +kernel

private theorem box12112_22_gram742_run : box12112_22_gram741_left.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b263b372b362b263b372a7217285a194b263b37291729271752172857521728371838152813251322130) = box12112_22_gram742_run0 :=
  box12112_22_gram742_run0_eq

private def box12112_22_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram742_run0 0 0 3 6 (77677080496701) false).map Grid.toRows)
private def box12112_22_gram742_left : Option (Grid 12) := box12112_22_gram742_leftRows.map Grid.ofRows
private theorem box12112_22_gram742_left_eq : splitChild? row12112Orientation.signs box12112_22_gram742_run0 0 0 3 6 (77677080496701) false = box12112_22_gram742_left := by decide +kernel

private def box12112_22_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram742_run0 0 0 3 6 (77677080496701) true).map Grid.toRows)
private def box12112_22_gram742_right : Option (Grid 12) := box12112_22_gram742_rightRows.map Grid.ofRows
private theorem box12112_22_gram742_right_eq : splitChild? row12112Orientation.signs box12112_22_gram742_run0 0 0 3 6 (77677080496701) true = box12112_22_gram742_right := by decide +kernel

private def box12112_22_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram742_left.bind (run row12112Orientation.signs 2 0xb2636532))).map Grid.toRows)
private def box12112_22_gram743_run0 : Option (Grid 12) := box12112_22_gram743_run0Rows.map Grid.ofRows
private theorem box12112_22_gram743_run0_eq : (box12112_22_gram742_left.bind (run row12112Orientation.signs 2 0xb2636532)) = box12112_22_gram743_run0 := by decide +kernel

private theorem box12112_22_gram743_run : box12112_22_gram742_left.bind (run row12112Orientation.signs 2 0xb2636532) = box12112_22_gram743_run0 :=
  box12112_22_gram743_run0_eq

private def box12112_22_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram743_run0 0 0 2 8 (-150992513048509) false).map Grid.toRows)
private def box12112_22_gram743_left : Option (Grid 12) := box12112_22_gram743_leftRows.map Grid.ofRows
private theorem box12112_22_gram743_left_eq : splitChild? row12112Orientation.signs box12112_22_gram743_run0 0 0 2 8 (-150992513048509) false = box12112_22_gram743_left := by decide +kernel

private def box12112_22_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram743_run0 0 0 2 8 (-150992513048509) true).map Grid.toRows)
private def box12112_22_gram743_right : Option (Grid 12) := box12112_22_gram743_rightRows.map Grid.ofRows
private theorem box12112_22_gram743_right_eq : splitChild? row12112Orientation.signs box12112_22_gram743_run0 0 0 2 8 (-150992513048509) true = box12112_22_gram743_right := by decide +kernel

private def box12112_22_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram743_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram744_run0 : Option (Grid 12) := box12112_22_gram744_run0Rows.map Grid.ofRows
private theorem box12112_22_gram744_run0_eq : (box12112_22_gram743_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram744_run0 := by decide +kernel

private theorem box12112_22_gram744_run : box12112_22_gram743_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram744_run0 :=
  box12112_22_gram744_run0_eq

def box12112_22_gram744 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram744_checked : box12112_22_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram743_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram744_run (by decide +kernel)

private def box12112_22_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram743_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2a152a2b1a25151bab563b263b372a152b132a2b1b1a5a194b563b263b372b172917271327285))).map Grid.toRows)
private def box12112_22_gram745_run0 : Option (Grid 12) := box12112_22_gram745_run0Rows.map Grid.ofRows
private theorem box12112_22_gram745_run0_eq : (box12112_22_gram743_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2a152a2b1a25151bab563b263b372a152b132a2b1b1a5a194b563b263b372b172917271327285)) = box12112_22_gram745_run0 := by decide +kernel

private theorem box12112_22_gram745_run : box12112_22_gram743_right.bind (run row12112Orientation.signs 21 0xa1b2b1a2a152a2b1a25151bab563b263b372a152b132a2b1b1a5a194b563b263b372b172917271327285) = box12112_22_gram745_run0 :=
  box12112_22_gram745_run0_eq

def box12112_22_gram745 : Tree 12 := .close 21 0xa1b2b1a2a152a2b1a25151bab563b263b372a152b132a2b1b1a5a194b563b263b372b172917271327285
private theorem box12112_22_gram745_checked : box12112_22_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram743_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram745_run (by decide +kernel)

def box12112_22_gram743 : Tree 12 := .split 2 0xb2636532 2 8 (-150992513048509) box12112_22_gram744 box12112_22_gram745
private theorem box12112_22_gram743_checked : box12112_22_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram742_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram743_run box12112_22_gram743_left_eq box12112_22_gram743_right_eq box12112_22_gram744_checked box12112_22_gram745_checked

private def box12112_22_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram742_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b142513251432154ba51ba42a5b1a5a165a6b3b563a6b2b372b432b1324391a2514251a321532154ba51baa3b8a2b8a8b5b1a5b873b563b263b372b3629362a152b132a2b8a3b7a8b57285a194b873b5637563b26376b2b372b362916265326132))).map Grid.toRows)
private def box12112_22_gram746_run0 : Option (Grid 12) := box12112_22_gram746_run0Rows.map Grid.ofRows
private theorem box12112_22_gram746_run0_eq : (box12112_22_gram742_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b142513251432154ba51ba42a5b1a5a165a6b3b563a6b2b372b432b1324391a2514251a321532154ba51baa3b8a2b8a8b5b1a5b873b563b263b372b3629362a152b132a2b8a3b7a8b57285a194b873b5637563b26376b2b372b362916265326132)) = box12112_22_gram746_run0 := by decide +kernel

private def box12112_22_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram746_run0.bind (run row12112Orientation.signs 20 0xb142b432b13242b142513251432154ba51ba42a5b1a5a165a6b3b563a6b2b372b432b1324391a251))).map Grid.toRows)
private def box12112_22_gram746_run32 : Option (Grid 12) := box12112_22_gram746_run32Rows.map Grid.ofRows
private theorem box12112_22_gram746_run32_eq : (box12112_22_gram746_run0.bind (run row12112Orientation.signs 20 0xb142b432b13242b142513251432154ba51ba42a5b1a5a165a6b3b563a6b2b372b432b1324391a251)) = box12112_22_gram746_run32 := by decide +kernel

private theorem box12112_22_gram746_run : box12112_22_gram742_right.bind (run row12112Orientation.signs 52 0xb142b432b13242b142513251432154ba51ba42a5b1a5a165a6b3b563a6b2b372b432b1324391a2514251a321532154ba51baa3b8a2b8a8b5b1a5b873b563b263b372b3629362a152b132a2b8a3b7a8b57285a194b873b5637563b26376b2b372b362916265326132) = box12112_22_gram746_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb142b432b13242b142513251432154ba51ba42a5b1a5a165a6b3b563a6b2b372b432b1324391a2514251a321532154ba51baa3b8a2b8a8b5b1a5b873b563b263b372b3629362a152b132a2b8a3b7a8b57285a194b873b5637563b26376b2b372b362916265326132 box12112_22_gram746_run0_eq (box12112_22_gram746_run32_eq)

def box12112_22_gram746 : Tree 12 := .close 52 0xb142b432b13242b142513251432154ba51ba42a5b1a5a165a6b3b563a6b2b372b432b1324391a2514251a321532154ba51baa3b8a2b8a8b5b1a5b873b563b263b372b3629362a152b132a2b8a3b7a8b57285a194b873b5637563b26376b2b372b362916265326132
private theorem box12112_22_gram746_checked : box12112_22_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram742_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram746_run (by decide +kernel)

def box12112_22_gram742 : Tree 12 := .split 26 0xb263b372b362b263b372b263b372b362b263b372a7217285a194b263b37291729271752172857521728371838152813251322130 3 6 (77677080496701) box12112_22_gram743 box12112_22_gram746
private theorem box12112_22_gram742_checked : box12112_22_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram741_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram742_run box12112_22_gram742_left_eq box12112_22_gram742_right_eq box12112_22_gram743_checked box12112_22_gram746_checked

private def box12112_22_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram741_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram747_run0 : Option (Grid 12) := box12112_22_gram747_run0Rows.map Grid.ofRows
private theorem box12112_22_gram747_run0_eq : (box12112_22_gram741_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram747_run0 := by decide +kernel

private theorem box12112_22_gram747_run : box12112_22_gram741_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram747_run0 :=
  box12112_22_gram747_run0_eq

def box12112_22_gram747 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram747_checked : box12112_22_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram741_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram747_run (by decide +kernel)

def box12112_22_gram741 : Tree 12 := .split 3 0xb162b263a285 2 3 (64717047700981) box12112_22_gram742 box12112_22_gram747
private theorem box12112_22_gram741_checked : box12112_22_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram740_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram741_run box12112_22_gram741_left_eq box12112_22_gram741_right_eq box12112_22_gram742_checked box12112_22_gram747_checked

private theorem box12112_22_gram748_run : box12112_22_gram740_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram740_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram740_right

private def box12112_22_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram740_right 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram748_left : Option (Grid 12) := box12112_22_gram748_leftRows.map Grid.ofRows
private theorem box12112_22_gram748_left_eq : splitChild? row12112Orientation.signs box12112_22_gram740_right 0 0 2 3 (64717047700981) false = box12112_22_gram748_left := by decide +kernel

private def box12112_22_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram740_right 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram748_right : Option (Grid 12) := box12112_22_gram748_rightRows.map Grid.ofRows
private theorem box12112_22_gram748_right_eq : splitChild? row12112Orientation.signs box12112_22_gram740_right 0 0 2 3 (64717047700981) true = box12112_22_gram748_right := by decide +kernel

private def box12112_22_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram748_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063513260322130))).map Grid.toRows)
private def box12112_22_gram749_run0 : Option (Grid 12) := box12112_22_gram749_run0Rows.map Grid.ofRows
private theorem box12112_22_gram749_run0_eq : (box12112_22_gram748_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063513260322130)) = box12112_22_gram749_run0 := by decide +kernel

private theorem box12112_22_gram749_run : box12112_22_gram748_left.bind (run row12112Orientation.signs 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063513260322130) = box12112_22_gram749_run0 :=
  box12112_22_gram749_run0_eq

private def box12112_22_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram749_run0 0 0 3 6 (77677080496701) false).map Grid.toRows)
private def box12112_22_gram749_left : Option (Grid 12) := box12112_22_gram749_leftRows.map Grid.ofRows
private theorem box12112_22_gram749_left_eq : splitChild? row12112Orientation.signs box12112_22_gram749_run0 0 0 3 6 (77677080496701) false = box12112_22_gram749_left := by decide +kernel

private def box12112_22_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram749_run0 0 0 3 6 (77677080496701) true).map Grid.toRows)
private def box12112_22_gram749_right : Option (Grid 12) := box12112_22_gram749_rightRows.map Grid.ofRows
private theorem box12112_22_gram749_right_eq : splitChild? row12112Orientation.signs box12112_22_gram749_run0 0 0 3 6 (77677080496701) true = box12112_22_gram749_right := by decide +kernel

private def box12112_22_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram749_left.bind (run row12112Orientation.signs 32 0xa152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b362b263b372b362b263b372b36272857563b2637263b372a1947683b362916265326132))).map Grid.toRows)
private def box12112_22_gram750_run0 : Option (Grid 12) := box12112_22_gram750_run0Rows.map Grid.ofRows
private theorem box12112_22_gram750_run0_eq : (box12112_22_gram749_left.bind (run row12112Orientation.signs 32 0xa152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b362b263b372b362b263b372b36272857563b2637263b372a1947683b362916265326132)) = box12112_22_gram750_run0 := by decide +kernel

private def box12112_22_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram750_run0.bind (run row12112Orientation.signs 13 0xa152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563))).map Grid.toRows)
private def box12112_22_gram750_run32 : Option (Grid 12) := box12112_22_gram750_run32Rows.map Grid.ofRows
private theorem box12112_22_gram750_run32_eq : (box12112_22_gram750_run0.bind (run row12112Orientation.signs 13 0xa152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563)) = box12112_22_gram750_run32 := by decide +kernel

private theorem box12112_22_gram750_run : box12112_22_gram749_left.bind (run row12112Orientation.signs 45 0xa152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b362b263b372b362b263b372b36272857563b2637263b372a1947683b362916265326132) = box12112_22_gram750_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b362b263b372b362b263b372b36272857563b2637263b372a1947683b362916265326132 box12112_22_gram750_run0_eq (box12112_22_gram750_run32_eq)

private def box12112_22_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram750_run32 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram750_left : Option (Grid 12) := box12112_22_gram750_leftRows.map Grid.ofRows
private theorem box12112_22_gram750_left_eq : splitChild? row12112Orientation.signs box12112_22_gram750_run32 0 0 2 8 (-128174959840616) false = box12112_22_gram750_left := by decide +kernel

private def box12112_22_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram750_run32 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram750_right : Option (Grid 12) := box12112_22_gram750_rightRows.map Grid.ofRows
private theorem box12112_22_gram750_right_eq : splitChild? row12112Orientation.signs box12112_22_gram750_run32 0 0 2 8 (-128174959840616) true = box12112_22_gram750_right := by decide +kernel

private def box12112_22_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram750_left.bind (run row12112Orientation.signs 32 0xa19491838173a1b271b2b1a2a1528152a2b1a251a94151bab1a5b563a1526532b132a2b1532151bab1a5b563b263b372b3629362a152b132a2b1b1a5b563b263b372a152b132a2b172857283b372a152a2b1))).map Grid.toRows)
private def box12112_22_gram751_run0 : Option (Grid 12) := box12112_22_gram751_run0Rows.map Grid.ofRows
private theorem box12112_22_gram751_run0_eq : (box12112_22_gram750_left.bind (run row12112Orientation.signs 32 0xa19491838173a1b271b2b1a2a1528152a2b1a251a94151bab1a5b563a1526532b132a2b1532151bab1a5b563b263b372b3629362a152b132a2b1b1a5b563b263b372a152b132a2b172857283b372a152a2b1)) = box12112_22_gram751_run0 := by decide +kernel

private def box12112_22_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram751_run0.bind (run row12112Orientation.signs 9 0xa19491838173a1b271b2b1a2a1528152a2b1))).map Grid.toRows)
private def box12112_22_gram751_run32 : Option (Grid 12) := box12112_22_gram751_run32Rows.map Grid.ofRows
private theorem box12112_22_gram751_run32_eq : (box12112_22_gram751_run0.bind (run row12112Orientation.signs 9 0xa19491838173a1b271b2b1a2a1528152a2b1)) = box12112_22_gram751_run32 := by decide +kernel

private theorem box12112_22_gram751_run : box12112_22_gram750_left.bind (run row12112Orientation.signs 41 0xa19491838173a1b271b2b1a2a1528152a2b1a251a94151bab1a5b563a1526532b132a2b1532151bab1a5b563b263b372b3629362a152b132a2b1b1a5b563b263b372a152b132a2b172857283b372a152a2b1) = box12112_22_gram751_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa19491838173a1b271b2b1a2a1528152a2b1a251a94151bab1a5b563a1526532b132a2b1532151bab1a5b563b263b372b3629362a152b132a2b1b1a5b563b263b372a152b132a2b172857283b372a152a2b1 box12112_22_gram751_run0_eq (box12112_22_gram751_run32_eq)

def box12112_22_gram751 : Tree 12 := .close 41 0xa19491838173a1b271b2b1a2a1528152a2b1a251a94151bab1a5b563a1526532b132a2b1532151bab1a5b563b263b372b3629362a152b132a2b1b1a5b563b263b372a152b132a2b172857283b372a152a2b1
private theorem box12112_22_gram751_checked : box12112_22_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram750_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram751_run (by decide +kernel)

private def box12112_22_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram750_right.bind (run row12112Orientation.signs 8 0xb1a5b563b17265327132513272835382))).map Grid.toRows)
private def box12112_22_gram752_run0 : Option (Grid 12) := box12112_22_gram752_run0Rows.map Grid.ofRows
private theorem box12112_22_gram752_run0_eq : (box12112_22_gram750_right.bind (run row12112Orientation.signs 8 0xb1a5b563b17265327132513272835382)) = box12112_22_gram752_run0 := by decide +kernel

private theorem box12112_22_gram752_run : box12112_22_gram750_right.bind (run row12112Orientation.signs 8 0xb1a5b563b17265327132513272835382) = box12112_22_gram752_run0 :=
  box12112_22_gram752_run0_eq

def box12112_22_gram752 : Tree 12 := .close 8 0xb1a5b563b17265327132513272835382
private theorem box12112_22_gram752_checked : box12112_22_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram750_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram752_run (by decide +kernel)

def box12112_22_gram750 : Tree 12 := .split 45 0xa152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362a152b132a2b1b1a5b563b263b372b362b132b263b372b362b263b372b362b263b372b36272857563b2637263b372a1947683b362916265326132 2 8 (-128174959840616) box12112_22_gram751 box12112_22_gram752
private theorem box12112_22_gram750_checked : box12112_22_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram749_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram750_run box12112_22_gram750_left_eq box12112_22_gram750_right_eq box12112_22_gram751_checked box12112_22_gram752_checked

private def box12112_22_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram749_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3627285a19476837563b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_22_gram753_run0 : Option (Grid 12) := box12112_22_gram753_run0Rows.map Grid.ofRows
private theorem box12112_22_gram753_run0_eq : (box12112_22_gram749_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3627285a19476837563b2637263b372b362916265326132)) = box12112_22_gram753_run0 := by decide +kernel

private def box12112_22_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram753_run0.bind (run row12112Orientation.signs 6 0xa1b2b1a2a152b132a25151ba))).map Grid.toRows)
private def box12112_22_gram753_run32 : Option (Grid 12) := box12112_22_gram753_run32Rows.map Grid.ofRows
private theorem box12112_22_gram753_run32_eq : (box12112_22_gram753_run0.bind (run row12112Orientation.signs 6 0xa1b2b1a2a152b132a25151ba)) = box12112_22_gram753_run32 := by decide +kernel

private theorem box12112_22_gram753_run : box12112_22_gram749_right.bind (run row12112Orientation.signs 38 0xa1b2b1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3627285a19476837563b2637263b372b362916265326132) = box12112_22_gram753_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa1b2b1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3627285a19476837563b2637263b372b362916265326132 box12112_22_gram753_run0_eq (box12112_22_gram753_run32_eq)

def box12112_22_gram753 : Tree 12 := .close 38 0xa1b2b1a2a152b132a25151baa2b8a8b5b1a5b873b563b263b372b172b362a1527132a2b8a8b5728572b3b873b5637563b263b372b3627285a19476837563b2637263b372b362916265326132
private theorem box12112_22_gram753_checked : box12112_22_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram749_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram753_run (by decide +kernel)

def box12112_22_gram749 : Tree 12 := .split 16 0xb263b372b263b3729271b263b372b16072857563b2637263b063513260322130 3 6 (77677080496701) box12112_22_gram750 box12112_22_gram753
private theorem box12112_22_gram749_checked : box12112_22_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram748_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram749_run box12112_22_gram749_left_eq box12112_22_gram749_right_eq box12112_22_gram750_checked box12112_22_gram753_checked

private def box12112_22_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram748_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372728592717521b160728572837563b263b06342538152513260322130))).map Grid.toRows)
private def box12112_22_gram754_run0 : Option (Grid 12) := box12112_22_gram754_run0Rows.map Grid.ofRows
private theorem box12112_22_gram754_run0_eq : (box12112_22_gram748_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372728592717521b160728572837563b263b06342538152513260322130)) = box12112_22_gram754_run0 := by decide +kernel

private theorem box12112_22_gram754_run : box12112_22_gram748_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372728592717521b160728572837563b263b06342538152513260322130) = box12112_22_gram754_run0 :=
  box12112_22_gram754_run0_eq

private def box12112_22_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram754_run0 0 0 3 6 (77677080496701) false).map Grid.toRows)
private def box12112_22_gram754_left : Option (Grid 12) := box12112_22_gram754_leftRows.map Grid.ofRows
private theorem box12112_22_gram754_left_eq : splitChild? row12112Orientation.signs box12112_22_gram754_run0 0 0 3 6 (77677080496701) false = box12112_22_gram754_left := by decide +kernel

private def box12112_22_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram754_run0 0 0 3 6 (77677080496701) true).map Grid.toRows)
private def box12112_22_gram754_right : Option (Grid 12) := box12112_22_gram754_rightRows.map Grid.ofRows
private theorem box12112_22_gram754_right_eq : splitChild? row12112Orientation.signs box12112_22_gram754_run0 0 0 3 6 (77677080496701) true = box12112_22_gram754_right := by decide +kernel

private def box12112_22_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram754_left.bind (run row12112Orientation.signs 3 0xa19491626132))).map Grid.toRows)
private def box12112_22_gram755_run0 : Option (Grid 12) := box12112_22_gram755_run0Rows.map Grid.ofRows
private theorem box12112_22_gram755_run0_eq : (box12112_22_gram754_left.bind (run row12112Orientation.signs 3 0xa19491626132)) = box12112_22_gram755_run0 := by decide +kernel

private theorem box12112_22_gram755_run : box12112_22_gram754_left.bind (run row12112Orientation.signs 3 0xa19491626132) = box12112_22_gram755_run0 :=
  box12112_22_gram755_run0_eq

private def box12112_22_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram755_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram755_left : Option (Grid 12) := box12112_22_gram755_leftRows.map Grid.ofRows
private theorem box12112_22_gram755_left_eq : splitChild? row12112Orientation.signs box12112_22_gram755_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram755_left := by decide +kernel

private def box12112_22_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram755_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram755_right : Option (Grid 12) := box12112_22_gram755_rightRows.map Grid.ofRows
private theorem box12112_22_gram755_right_eq : splitChild? row12112Orientation.signs box12112_22_gram755_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram755_right := by decide +kernel

private def box12112_22_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram755_left.bind (run row12112Orientation.signs 23 0x4210b263b372b1724031b263b3724391b263b37293627285b263b37292717521728572837183b263b37281528132))).map Grid.toRows)
private def box12112_22_gram756_run0 : Option (Grid 12) := box12112_22_gram756_run0Rows.map Grid.ofRows
private theorem box12112_22_gram756_run0_eq : (box12112_22_gram755_left.bind (run row12112Orientation.signs 23 0x4210b263b372b1724031b263b3724391b263b37293627285b263b37292717521728572837183b263b37281528132)) = box12112_22_gram756_run0 := by decide +kernel

private theorem box12112_22_gram756_run : box12112_22_gram755_left.bind (run row12112Orientation.signs 23 0x4210b263b372b1724031b263b3724391b263b37293627285b263b37292717521728572837183b263b37281528132) = box12112_22_gram756_run0 :=
  box12112_22_gram756_run0_eq

private def box12112_22_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram756_run0 0 0 2 3 (71253893916962) false).map Grid.toRows)
private def box12112_22_gram756_left : Option (Grid 12) := box12112_22_gram756_leftRows.map Grid.ofRows
private theorem box12112_22_gram756_left_eq : splitChild? row12112Orientation.signs box12112_22_gram756_run0 0 0 2 3 (71253893916962) false = box12112_22_gram756_left := by decide +kernel

private def box12112_22_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram756_run0 0 0 2 3 (71253893916962) true).map Grid.toRows)
private def box12112_22_gram756_right : Option (Grid 12) := box12112_22_gram756_rightRows.map Grid.ofRows
private theorem box12112_22_gram756_right_eq : splitChild? row12112Orientation.signs box12112_22_gram756_run0 0 0 2 3 (71253893916962) true = box12112_22_gram756_right := by decide +kernel

private def box12112_22_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram756_left.bind (run row12112Orientation.signs 14 0x21b7b1a4a1947183b263b3729162a1528152b4325132a2b143212130))).map Grid.toRows)
private def box12112_22_gram757_run0 : Option (Grid 12) := box12112_22_gram757_run0Rows.map Grid.ofRows
private theorem box12112_22_gram757_run0_eq : (box12112_22_gram756_left.bind (run row12112Orientation.signs 14 0x21b7b1a4a1947183b263b3729162a1528152b4325132a2b143212130)) = box12112_22_gram757_run0 := by decide +kernel

private theorem box12112_22_gram757_run : box12112_22_gram756_left.bind (run row12112Orientation.signs 14 0x21b7b1a4a1947183b263b3729162a1528152b4325132a2b143212130) = box12112_22_gram757_run0 :=
  box12112_22_gram757_run0_eq

def box12112_22_gram757 : Tree 12 := .close 14 0x21b7b1a4a1947183b263b3729162a1528152b4325132a2b143212130
private theorem box12112_22_gram757_checked : box12112_22_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram756_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram757_run (by decide +kernel)

private def box12112_22_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram756_right.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab1a5a194b563b26353825182b3729162a1526532b13281325132a2b12130))).map Grid.toRows)
private def box12112_22_gram758_run0 : Option (Grid 12) := box12112_22_gram758_run0Rows.map Grid.ofRows
private theorem box12112_22_gram758_run0_eq : (box12112_22_gram756_right.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab1a5a194b563b26353825182b3729162a1526532b13281325132a2b12130)) = box12112_22_gram758_run0 := by decide +kernel

private theorem box12112_22_gram758_run : box12112_22_gram756_right.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab1a5a194b563b26353825182b3729162a1526532b13281325132a2b12130) = box12112_22_gram758_run0 :=
  box12112_22_gram758_run0_eq

def box12112_22_gram758 : Tree 12 := .close 20 0xb1a2a152a2b1a25151bab1a5a194b563b26353825182b3729162a1526532b13281325132a2b12130
private theorem box12112_22_gram758_checked : box12112_22_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram756_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram758_run (by decide +kernel)

def box12112_22_gram756 : Tree 12 := .split 23 0x4210b263b372b1724031b263b3724391b263b37293627285b263b37292717521728572837183b263b37281528132 2 3 (71253893916962) box12112_22_gram757 box12112_22_gram758
private theorem box12112_22_gram756_checked : box12112_22_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram755_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram756_run box12112_22_gram756_left_eq box12112_22_gram756_right_eq box12112_22_gram757_checked box12112_22_gram758_checked

private def box12112_22_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram755_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285))).map Grid.toRows)
private def box12112_22_gram759_run0 : Option (Grid 12) := box12112_22_gram759_run0Rows.map Grid.ofRows
private theorem box12112_22_gram759_run0_eq : (box12112_22_gram755_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285)) = box12112_22_gram759_run0 := by decide +kernel

private theorem box12112_22_gram759_run : box12112_22_gram755_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285) = box12112_22_gram759_run0 :=
  box12112_22_gram759_run0_eq

private def box12112_22_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram759_run0 0 0 2 3 (71253893916962) false).map Grid.toRows)
private def box12112_22_gram759_left : Option (Grid 12) := box12112_22_gram759_leftRows.map Grid.ofRows
private theorem box12112_22_gram759_left_eq : splitChild? row12112Orientation.signs box12112_22_gram759_run0 0 0 2 3 (71253893916962) false = box12112_22_gram759_left := by decide +kernel

private def box12112_22_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram759_run0 0 0 2 3 (71253893916962) true).map Grid.toRows)
private def box12112_22_gram759_right : Option (Grid 12) := box12112_22_gram759_rightRows.map Grid.ofRows
private theorem box12112_22_gram759_right_eq : splitChild? row12112Orientation.signs box12112_22_gram759_run0 0 0 2 3 (71253893916962) true = box12112_22_gram759_right := by decide +kernel

private def box12112_22_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram759_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b263b37291626532b13251322130))).map Grid.toRows)
private def box12112_22_gram760_run0 : Option (Grid 12) := box12112_22_gram760_run0Rows.map Grid.ofRows
private theorem box12112_22_gram760_run0_eq : (box12112_22_gram759_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b263b37291626532b13251322130)) = box12112_22_gram760_run0 := by decide +kernel

private theorem box12112_22_gram760_run : box12112_22_gram759_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b263b37291626532b13251322130) = box12112_22_gram760_run0 :=
  box12112_22_gram760_run0_eq

def box12112_22_gram760 : Tree 12 := .close 15 0xb1a2a152a2b1a25151bab1a5a194b563b263b37291626532b13251322130
private theorem box12112_22_gram760_checked : box12112_22_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram760_run (by decide +kernel)

private def box12112_22_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram759_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b432a2b19271a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130))).map Grid.toRows)
private def box12112_22_gram761_run0 : Option (Grid 12) := box12112_22_gram761_run0Rows.map Grid.ofRows
private theorem box12112_22_gram761_run0_eq : (box12112_22_gram759_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b432a2b19271a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130)) = box12112_22_gram761_run0 := by decide +kernel

private theorem box12112_22_gram761_run : box12112_22_gram759_right.bind (run row12112Orientation.signs 27 0xb1a4a194a982b172a152b432a2b19271a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130) = box12112_22_gram761_run0 :=
  box12112_22_gram761_run0_eq

def box12112_22_gram761 : Tree 12 := .close 27 0xb1a4a194a982b172a152b432a2b19271a25143214210b1a5a19472837183b563b2634253b372916281526532b1328132613251322130
private theorem box12112_22_gram761_checked : box12112_22_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram761_run (by decide +kernel)

def box12112_22_gram759 : Tree 12 := .split 15 0xb263b372b263b372b263b3724031b263b3724391b263b372936292717285 2 3 (71253893916962) box12112_22_gram760 box12112_22_gram761
private theorem box12112_22_gram759_checked : box12112_22_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram755_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram759_run box12112_22_gram759_left_eq box12112_22_gram759_right_eq box12112_22_gram760_checked box12112_22_gram761_checked

def box12112_22_gram755 : Tree 12 := .split 3 0xa19491626132 2 8 (-128174959840616) box12112_22_gram756 box12112_22_gram759
private theorem box12112_22_gram755_checked : box12112_22_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram754_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram755_run box12112_22_gram755_left_eq box12112_22_gram755_right_eq box12112_22_gram756_checked box12112_22_gram759_checked

private def box12112_22_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram754_right.bind (run row12112Orientation.signs 32 0xb241b4214296645154bab432b13243214296645154bab563b372b362b4324210b263b372b36243914031b263b372b36293624391927172857563b2637263b3729362927176837183b2638163b372b362916265326132))).map Grid.toRows)
private def box12112_22_gram762_run0 : Option (Grid 12) := box12112_22_gram762_run0Rows.map Grid.ofRows
private theorem box12112_22_gram762_run0_eq : (box12112_22_gram754_right.bind (run row12112Orientation.signs 32 0xb241b4214296645154bab432b13243214296645154bab563b372b362b4324210b263b372b36243914031b263b372b36293624391927172857563b2637263b3729362927176837183b2638163b372b362916265326132)) = box12112_22_gram762_run0 := by decide +kernel

private def box12112_22_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram762_run0.bind (run row12112Orientation.signs 11 0xb241b4214296645154bab432b13243214296645154ba))).map Grid.toRows)
private def box12112_22_gram762_run32 : Option (Grid 12) := box12112_22_gram762_run32Rows.map Grid.ofRows
private theorem box12112_22_gram762_run32_eq : (box12112_22_gram762_run0.bind (run row12112Orientation.signs 11 0xb241b4214296645154bab432b13243214296645154ba)) = box12112_22_gram762_run32 := by decide +kernel

private theorem box12112_22_gram762_run : box12112_22_gram754_right.bind (run row12112Orientation.signs 43 0xb241b4214296645154bab432b13243214296645154bab563b372b362b4324210b263b372b36243914031b263b372b36293624391927172857563b2637263b3729362927176837183b2638163b372b362916265326132) = box12112_22_gram762_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb241b4214296645154bab432b13243214296645154bab563b372b362b4324210b263b372b36243914031b263b372b36293624391927172857563b2637263b3729362927176837183b2638163b372b362916265326132 box12112_22_gram762_run0_eq (box12112_22_gram762_run32_eq)

def box12112_22_gram762 : Tree 12 := .close 43 0xb241b4214296645154bab432b13243214296645154bab563b372b362b4324210b263b372b36243914031b263b372b36293624391927172857563b2637263b3729362927176837183b2638163b372b362916265326132
private theorem box12112_22_gram762_checked : box12112_22_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram754_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram762_run (by decide +kernel)

def box12112_22_gram754 : Tree 12 := .split 20 0xb263b372b263b372b263b372728592717521b160728572837563b263b06342538152513260322130 3 6 (77677080496701) box12112_22_gram755 box12112_22_gram762
private theorem box12112_22_gram754_checked : box12112_22_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram748_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram754_run box12112_22_gram754_left_eq box12112_22_gram754_right_eq box12112_22_gram755_checked box12112_22_gram762_checked

def box12112_22_gram748 : Tree 12 := .split 0 0x0 2 3 (64717047700981) box12112_22_gram749 box12112_22_gram754
private theorem box12112_22_gram748_checked : box12112_22_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram740_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram748_run box12112_22_gram748_left_eq box12112_22_gram748_right_eq box12112_22_gram749_checked box12112_22_gram754_checked

def box12112_22_gram740 : Tree 12 := .split 4 0x7683516265326132 2 8 (-139583736444562) box12112_22_gram741 box12112_22_gram748
private theorem box12112_22_gram740_checked : box12112_22_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram739_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram740_run box12112_22_gram740_left_eq box12112_22_gram740_right_eq box12112_22_gram741_checked box12112_22_gram748_checked

private def box12112_22_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram739_right.bind (run row12112Orientation.signs 10 0x756372635132b12051207683b063506365326032))).map Grid.toRows)
private def box12112_22_gram763_run0 : Option (Grid 12) := box12112_22_gram763_run0Rows.map Grid.ofRows
private theorem box12112_22_gram763_run0_eq : (box12112_22_gram739_right.bind (run row12112Orientation.signs 10 0x756372635132b12051207683b063506365326032)) = box12112_22_gram763_run0 := by decide +kernel

private theorem box12112_22_gram763_run : box12112_22_gram739_right.bind (run row12112Orientation.signs 10 0x756372635132b12051207683b063506365326032) = box12112_22_gram763_run0 :=
  box12112_22_gram763_run0_eq

private def box12112_22_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram763_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram763_left : Option (Grid 12) := box12112_22_gram763_leftRows.map Grid.ofRows
private theorem box12112_22_gram763_left_eq : splitChild? row12112Orientation.signs box12112_22_gram763_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram763_left := by decide +kernel

private def box12112_22_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram763_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram763_right : Option (Grid 12) := box12112_22_gram763_rightRows.map Grid.ofRows
private theorem box12112_22_gram763_right_eq : splitChild? row12112Orientation.signs box12112_22_gram763_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram763_right := by decide +kernel

private def box12112_22_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram763_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b37275217285b263b372b362752172857283b263))).map Grid.toRows)
private def box12112_22_gram764_run0 : Option (Grid 12) := box12112_22_gram764_run0Rows.map Grid.ofRows
private theorem box12112_22_gram764_run0_eq : (box12112_22_gram763_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b37275217285b263b372b362752172857283b263)) = box12112_22_gram764_run0 := by decide +kernel

private theorem box12112_22_gram764_run : box12112_22_gram763_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b37275217285b263b372b362752172857283b263) = box12112_22_gram764_run0 :=
  box12112_22_gram764_run0_eq

private def box12112_22_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram764_run0 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram764_left : Option (Grid 12) := box12112_22_gram764_leftRows.map Grid.ofRows
private theorem box12112_22_gram764_left_eq : splitChild? row12112Orientation.signs box12112_22_gram764_run0 0 0 2 3 (64717047700981) false = box12112_22_gram764_left := by decide +kernel

private def box12112_22_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram764_run0 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram764_right : Option (Grid 12) := box12112_22_gram764_rightRows.map Grid.ofRows
private theorem box12112_22_gram764_right_eq : splitChild? row12112Orientation.signs box12112_22_gram764_run0 0 0 2 3 (64717047700981) true = box12112_22_gram764_right := by decide +kernel

private def box12112_22_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram764_left.bind (run row12112Orientation.signs 32 0x51bab1a4a152b532b432b132439142515321421051baa2b893b6a8b5a194b583b183b873b263b3729172b362a152b532b13271325132b98053b8a2b8a8b5728572b3b583b873b563b263b063b372b3627521728572837183b263b372b3629062815280527532653281325132b0326032503292712130))).map Grid.toRows)
private def box12112_22_gram765_run0 : Option (Grid 12) := box12112_22_gram765_run0Rows.map Grid.ofRows
private theorem box12112_22_gram765_run0_eq : (box12112_22_gram764_left.bind (run row12112Orientation.signs 32 0x51bab1a4a152b532b432b132439142515321421051baa2b893b6a8b5a194b583b183b873b263b3729172b362a152b532b13271325132b98053b8a2b8a8b5728572b3b583b873b563b263b063b372b3627521728572837183b263b372b3629062815280527532653281325132b0326032503292712130)) = box12112_22_gram765_run0 := by decide +kernel

private def box12112_22_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram765_run0.bind (run row12112Orientation.signs 27 0x51bab1a4a152b532b432b132439142515321421051baa2b893b6a8b5a194b583b183b873b263b3729172b362a152b532b13271325132))).map Grid.toRows)
private def box12112_22_gram765_run32 : Option (Grid 12) := box12112_22_gram765_run32Rows.map Grid.ofRows
private theorem box12112_22_gram765_run32_eq : (box12112_22_gram765_run0.bind (run row12112Orientation.signs 27 0x51bab1a4a152b532b432b132439142515321421051baa2b893b6a8b5a194b583b183b873b263b3729172b362a152b532b13271325132)) = box12112_22_gram765_run32 := by decide +kernel

private theorem box12112_22_gram765_run : box12112_22_gram764_left.bind (run row12112Orientation.signs 59 0x51bab1a4a152b532b432b132439142515321421051baa2b893b6a8b5a194b583b183b873b263b3729172b362a152b532b13271325132b98053b8a2b8a8b5728572b3b583b873b563b263b063b372b3627521728572837183b263b372b3629062815280527532653281325132b0326032503292712130) = box12112_22_gram765_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x51bab1a4a152b532b432b132439142515321421051baa2b893b6a8b5a194b583b183b873b263b3729172b362a152b532b13271325132b98053b8a2b8a8b5728572b3b583b873b563b263b063b372b3627521728572837183b263b372b3629062815280527532653281325132b0326032503292712130 box12112_22_gram765_run0_eq (box12112_22_gram765_run32_eq)

def box12112_22_gram765 : Tree 12 := .close 59 0x51bab1a4a152b532b432b132439142515321421051baa2b893b6a8b5a194b583b183b873b263b3729172b362a152b532b13271325132b98053b8a2b8a8b5728572b3b583b873b563b263b063b372b3627521728572837183b263b372b3629062815280527532653281325132b0326032503292712130
private theorem box12112_22_gram765_checked : box12112_22_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram764_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram765_run (by decide +kernel)

private def box12112_22_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram764_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram766_run0 : Option (Grid 12) := box12112_22_gram766_run0Rows.map Grid.ofRows
private theorem box12112_22_gram766_run0_eq : (box12112_22_gram764_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram766_run0 := by decide +kernel

private theorem box12112_22_gram766_run : box12112_22_gram764_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram766_run0 :=
  box12112_22_gram766_run0_eq

def box12112_22_gram766 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram766_checked : box12112_22_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram766_run (by decide +kernel)

def box12112_22_gram764 : Tree 12 := .split 32 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263b372b36275217285b263b37275217285b263b372b362752172857283b263 2 3 (64717047700981) box12112_22_gram765 box12112_22_gram766
private theorem box12112_22_gram764_checked : box12112_22_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram763_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram764_run box12112_22_gram764_left_eq box12112_22_gram764_right_eq box12112_22_gram765_checked box12112_22_gram766_checked

private def box12112_22_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram763_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b362b2637285))).map Grid.toRows)
private def box12112_22_gram767_run0 : Option (Grid 12) := box12112_22_gram767_run0Rows.map Grid.ofRows
private theorem box12112_22_gram767_run0_eq : (box12112_22_gram763_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b362b2637285)) = box12112_22_gram767_run0 := by decide +kernel

private theorem box12112_22_gram767_run : box12112_22_gram763_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b362b2637285) = box12112_22_gram767_run0 :=
  box12112_22_gram767_run0_eq

private def box12112_22_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram767_run0 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram767_left : Option (Grid 12) := box12112_22_gram767_leftRows.map Grid.ofRows
private theorem box12112_22_gram767_left_eq : splitChild? row12112Orientation.signs box12112_22_gram767_run0 0 0 2 3 (64717047700981) false = box12112_22_gram767_left := by decide +kernel

private def box12112_22_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram767_run0 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram767_right : Option (Grid 12) := box12112_22_gram767_rightRows.map Grid.ofRows
private theorem box12112_22_gram767_right_eq : splitChild? row12112Orientation.signs box12112_22_gram767_run0 0 0 2 3 (64717047700981) true = box12112_22_gram767_right := by decide +kernel

private def box12112_22_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram767_left.bind (run row12112Orientation.signs 30 0x51bab1a5a194b583b873b372b1729172b362a1527132513253b8a2b8a8b5728572b3b583b873b563b263b372b362753272b3b263b372b36265322130))).map Grid.toRows)
private def box12112_22_gram768_run0 : Option (Grid 12) := box12112_22_gram768_run0Rows.map Grid.ofRows
private theorem box12112_22_gram768_run0_eq : (box12112_22_gram767_left.bind (run row12112Orientation.signs 30 0x51bab1a5a194b583b873b372b1729172b362a1527132513253b8a2b8a8b5728572b3b583b873b563b263b372b362753272b3b263b372b36265322130)) = box12112_22_gram768_run0 := by decide +kernel

private theorem box12112_22_gram768_run : box12112_22_gram767_left.bind (run row12112Orientation.signs 30 0x51bab1a5a194b583b873b372b1729172b362a1527132513253b8a2b8a8b5728572b3b583b873b563b263b372b362753272b3b263b372b36265322130) = box12112_22_gram768_run0 :=
  box12112_22_gram768_run0_eq

def box12112_22_gram768 : Tree 12 := .close 30 0x51bab1a5a194b583b873b372b1729172b362a1527132513253b8a2b8a8b5728572b3b583b873b563b263b372b362753272b3b263b372b36265322130
private theorem box12112_22_gram768_checked : box12112_22_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram767_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram768_run (by decide +kernel)

private def box12112_22_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram767_right.bind (run row12112Orientation.signs 32 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3b263b372b362a152b1327132a2b1b98072b3b873b263b372b362a152b132a2b172b3b263b372b362b13272b3b263b372b36272b3b263b372b362728572b3b263b372b362752172b3b263b063b372b3627285b263b372b36275217285a19471837563b2637263b372b3629162b062906281526532813261325132603292712130))).map Grid.toRows)
private def box12112_22_gram769_run0 : Option (Grid 12) := box12112_22_gram769_run0Rows.map Grid.ofRows
private theorem box12112_22_gram769_run0_eq : (box12112_22_gram767_right.bind (run row12112Orientation.signs 32 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3b263b372b362a152b1327132a2b1b98072b3b873b263b372b362a152b132a2b172b3b263b372b362b13272b3b263b372b36272b3b263b372b362728572b3b263b372b362752172b3b263b063b372b3627285b263b372b36275217285a19471837563b2637263b372b3629162b062906281526532813261325132603292712130)) = box12112_22_gram769_run0 := by decide +kernel

private def box12112_22_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram769_run0.bind (run row12112Orientation.signs 32 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3b263b372b362a152b1327132a2b1b98072b3b873b263b372b362a152b132a2b172b3b263b372b362b13272b3b263b372b36272b3b263b372b362728572b3b263))).map Grid.toRows)
private def box12112_22_gram769_run32 : Option (Grid 12) := box12112_22_gram769_run32Rows.map Grid.ofRows
private theorem box12112_22_gram769_run32_eq : (box12112_22_gram769_run0.bind (run row12112Orientation.signs 32 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3b263b372b362a152b1327132a2b1b98072b3b873b263b372b362a152b132a2b172b3b263b372b362b13272b3b263b372b36272b3b263b372b362728572b3b263)) = box12112_22_gram769_run32 := by decide +kernel

private def box12112_22_gram769_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram769_run32.bind (run row12112Orientation.signs 22 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3))).map Grid.toRows)
private def box12112_22_gram769_run64 : Option (Grid 12) := box12112_22_gram769_run64Rows.map Grid.ofRows
private theorem box12112_22_gram769_run64_eq : (box12112_22_gram769_run32.bind (run row12112Orientation.signs 22 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3)) = box12112_22_gram769_run64 := by decide +kernel

private theorem box12112_22_gram769_run : box12112_22_gram767_right.bind (run row12112Orientation.signs 86 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3b263b372b362a152b1327132a2b1b98072b3b873b263b372b362a152b132a2b172b3b263b372b362b13272b3b263b372b36272b3b263b372b362728572b3b263b372b362752172b3b263b063b372b3627285b263b372b36275217285a19471837563b2637263b372b3629162b062906281526532813261325132603292712130) = box12112_22_gram769_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3b263b372b362a152b1327132a2b1b98072b3b873b263b372b362a152b132a2b172b3b263b372b362b13272b3b263b372b36272b3b263b372b362728572b3b263b372b362752172b3b263b063b372b3627285b263b372b36275217285a19471837563b2637263b372b3629162b062906281526532813261325132603292712130 box12112_22_gram769_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3b263b372b362a152b1327132a2b1b98072b3b873b263b372b362a152b132a2b172b3b263b372b362b13272b3b263b372b36272b3b263b372b362728572b3b263 box12112_22_gram769_run32_eq (box12112_22_gram769_run64_eq))

private def box12112_22_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram769_run64 0 0 3 6 (101378774236981) false).map Grid.toRows)
private def box12112_22_gram769_left : Option (Grid 12) := box12112_22_gram769_leftRows.map Grid.ofRows
private theorem box12112_22_gram769_left_eq : splitChild? row12112Orientation.signs box12112_22_gram769_run64 0 0 3 6 (101378774236981) false = box12112_22_gram769_left := by decide +kernel

private def box12112_22_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram769_run64 0 0 3 6 (101378774236981) true).map Grid.toRows)
private def box12112_22_gram769_right : Option (Grid 12) := box12112_22_gram769_rightRows.map Grid.ofRows
private theorem box12112_22_gram769_right_eq : splitChild? row12112Orientation.signs box12112_22_gram769_run64 0 0 3 6 (101378774236981) true = box12112_22_gram769_right := by decide +kernel

private def box12112_22_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram769_left.bind (run row12112Orientation.signs 22 0xb1a4a194b172a152b432a9414321421042a5a194a2b372b37183b2638163b3729162a1526132a2b14031a321))).map Grid.toRows)
private def box12112_22_gram770_run0 : Option (Grid 12) := box12112_22_gram770_run0Rows.map Grid.ofRows
private theorem box12112_22_gram770_run0_eq : (box12112_22_gram769_left.bind (run row12112Orientation.signs 22 0xb1a4a194b172a152b432a9414321421042a5a194a2b372b37183b2638163b3729162a1526132a2b14031a321)) = box12112_22_gram770_run0 := by decide +kernel

private theorem box12112_22_gram770_run : box12112_22_gram769_left.bind (run row12112Orientation.signs 22 0xb1a4a194b172a152b432a9414321421042a5a194a2b372b37183b2638163b3729162a1526132a2b14031a321) = box12112_22_gram770_run0 :=
  box12112_22_gram770_run0_eq

def box12112_22_gram770 : Tree 12 := .close 22 0xb1a4a194b172a152b432a9414321421042a5a194a2b372b37183b2638163b3729162a1526132a2b14031a321
private theorem box12112_22_gram770_checked : box12112_22_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram769_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram770_run (by decide +kernel)

private def box12112_22_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram769_right.bind (run row12112Orientation.signs 15 0xb1a2a152a25151baa2b8a8b5a194b583b183b873b563b263b36291626132))).map Grid.toRows)
private def box12112_22_gram771_run0 : Option (Grid 12) := box12112_22_gram771_run0Rows.map Grid.ofRows
private theorem box12112_22_gram771_run0_eq : (box12112_22_gram769_right.bind (run row12112Orientation.signs 15 0xb1a2a152a25151baa2b8a8b5a194b583b183b873b563b263b36291626132)) = box12112_22_gram771_run0 := by decide +kernel

private theorem box12112_22_gram771_run : box12112_22_gram769_right.bind (run row12112Orientation.signs 15 0xb1a2a152a25151baa2b8a8b5a194b583b183b873b563b263b36291626132) = box12112_22_gram771_run0 :=
  box12112_22_gram771_run0_eq

def box12112_22_gram771 : Tree 12 := .close 15 0xb1a2a152a25151baa2b8a8b5a194b583b183b873b563b263b36291626132
private theorem box12112_22_gram771_checked : box12112_22_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram769_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram771_run (by decide +kernel)

def box12112_22_gram769 : Tree 12 := .split 86 0xa3b772b3b372b362a152b132a2b14391a251a721b263b372b3629362a152b132a2b19271a251a3b893b672b3b263b372b362a152b1327132a2b1b98072b3b873b263b372b362a152b132a2b172b3b263b372b362b13272b3b263b372b36272b3b263b372b362728572b3b263b372b362752172b3b263b063b372b3627285b263b372b36275217285a19471837563b2637263b372b3629162b062906281526532813261325132603292712130 3 6 (101378774236981) box12112_22_gram770 box12112_22_gram771
private theorem box12112_22_gram769_checked : box12112_22_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram767_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram769_run box12112_22_gram769_left_eq box12112_22_gram769_right_eq box12112_22_gram770_checked box12112_22_gram771_checked

def box12112_22_gram767 : Tree 12 := .split 9 0xb263b372b263b372b263b372b362b2637285 2 3 (64717047700981) box12112_22_gram768 box12112_22_gram769
private theorem box12112_22_gram767_checked : box12112_22_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram763_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram767_run box12112_22_gram767_left_eq box12112_22_gram767_right_eq box12112_22_gram768_checked box12112_22_gram769_checked

def box12112_22_gram763 : Tree 12 := .split 10 0x756372635132b12051207683b063506365326032 2 8 (-139583736444562) box12112_22_gram764 box12112_22_gram767
private theorem box12112_22_gram763_checked : box12112_22_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram739_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram763_run box12112_22_gram763_left_eq box12112_22_gram763_right_eq box12112_22_gram764_checked box12112_22_gram767_checked

def box12112_22_gram739 : Tree 12 := .split 1 0x2130 3 6 (89527927366841) box12112_22_gram740 box12112_22_gram763
theorem box12112_22_gram739_checked : box12112_22_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram729_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram739_run box12112_22_gram739_left_eq box12112_22_gram739_right_eq box12112_22_gram740_checked box12112_22_gram763_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
