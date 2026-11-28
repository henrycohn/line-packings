module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box14.Bounds

/-! # Gram checks for row 30129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
private def box30129_14_gram123_run0 : Option (Grid 12) := box30129_14_gram123_run0Rows.map Grid.ofRows
private theorem box30129_14_gram123_run0_eq : (box30129_14_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_14_gram123_run0 := by decide +kernel

private theorem box30129_14_gram123_run : box30129_14_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_14_gram123_run0 :=
  box30129_14_gram123_run0_eq

private def box30129_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram123_run0 0 0 2 8 (-141226945713247) false).map Grid.toRows)
private def box30129_14_gram123_left : Option (Grid 12) := box30129_14_gram123_leftRows.map Grid.ofRows
private theorem box30129_14_gram123_left_eq : splitChild? row30129Orientation.signs box30129_14_gram123_run0 0 0 2 8 (-141226945713247) false = box30129_14_gram123_left := by decide +kernel

private def box30129_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram123_run0 0 0 2 8 (-141226945713247) true).map Grid.toRows)
private def box30129_14_gram123_right : Option (Grid 12) := box30129_14_gram123_rightRows.map Grid.ofRows
private theorem box30129_14_gram123_right_eq : splitChild? row30129Orientation.signs box30129_14_gram123_run0 0 0 2 8 (-141226945713247) true = box30129_14_gram123_right := by decide +kernel

private theorem box30129_14_gram124_run : box30129_14_gram123_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram123_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram123_left

private def box30129_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram123_left 0 0 5 8 (-87143645002853) false).map Grid.toRows)
private def box30129_14_gram124_left : Option (Grid 12) := box30129_14_gram124_leftRows.map Grid.ofRows
private theorem box30129_14_gram124_left_eq : splitChild? row30129Orientation.signs box30129_14_gram123_left 0 0 5 8 (-87143645002853) false = box30129_14_gram124_left := by decide +kernel

private def box30129_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram123_left 0 0 5 8 (-87143645002853) true).map Grid.toRows)
private def box30129_14_gram124_right : Option (Grid 12) := box30129_14_gram124_rightRows.map Grid.ofRows
private theorem box30129_14_gram124_right_eq : splitChild? row30129Orientation.signs box30129_14_gram123_left 0 0 5 8 (-87143645002853) true = box30129_14_gram124_right := by decide +kernel

private def box30129_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram124_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram125_run0 : Option (Grid 12) := box30129_14_gram125_run0Rows.map Grid.ofRows
private theorem box30129_14_gram125_run0_eq : (box30129_14_gram124_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram125_run0 := by decide +kernel

private theorem box30129_14_gram125_run : box30129_14_gram124_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram125_run0 :=
  box30129_14_gram125_run0_eq

def box30129_14_gram125 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram125_checked : box30129_14_gram125.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram124_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram125_run (by decide +kernel)

private theorem box30129_14_gram126_run : box30129_14_gram124_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram124_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram124_right

private def box30129_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram124_right 0 0 4 5 (159515914551832) false).map Grid.toRows)
private def box30129_14_gram126_left : Option (Grid 12) := box30129_14_gram126_leftRows.map Grid.ofRows
private theorem box30129_14_gram126_left_eq : splitChild? row30129Orientation.signs box30129_14_gram124_right 0 0 4 5 (159515914551832) false = box30129_14_gram126_left := by decide +kernel

private def box30129_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram124_right 0 0 4 5 (159515914551832) true).map Grid.toRows)
private def box30129_14_gram126_right : Option (Grid 12) := box30129_14_gram126_rightRows.map Grid.ofRows
private theorem box30129_14_gram126_right_eq : splitChild? row30129Orientation.signs box30129_14_gram124_right 0 0 4 5 (159515914551832) true = box30129_14_gram126_right := by decide +kernel

private theorem box30129_14_gram127_run : box30129_14_gram126_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram126_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram126_left

private def box30129_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram126_left 0 0 2 8 (-175278183727877) false).map Grid.toRows)
private def box30129_14_gram127_left : Option (Grid 12) := box30129_14_gram127_leftRows.map Grid.ofRows
private theorem box30129_14_gram127_left_eq : splitChild? row30129Orientation.signs box30129_14_gram126_left 0 0 2 8 (-175278183727877) false = box30129_14_gram127_left := by decide +kernel

private def box30129_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram126_left 0 0 2 8 (-175278183727877) true).map Grid.toRows)
private def box30129_14_gram127_right : Option (Grid 12) := box30129_14_gram127_rightRows.map Grid.ofRows
private theorem box30129_14_gram127_right_eq : splitChild? row30129Orientation.signs box30129_14_gram126_left 0 0 2 8 (-175278183727877) true = box30129_14_gram127_right := by decide +kernel

private def box30129_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram127_left.bind (run row30129Orientation.signs 1 0x8562))).map Grid.toRows)
private def box30129_14_gram128_run0 : Option (Grid 12) := box30129_14_gram128_run0Rows.map Grid.ofRows
private theorem box30129_14_gram128_run0_eq : (box30129_14_gram127_left.bind (run row30129Orientation.signs 1 0x8562)) = box30129_14_gram128_run0 := by decide +kernel

private theorem box30129_14_gram128_run : box30129_14_gram127_left.bind (run row30129Orientation.signs 1 0x8562) = box30129_14_gram128_run0 :=
  box30129_14_gram128_run0_eq

private def box30129_14_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram128_run0 0 0 4 5 (138382848598305) false).map Grid.toRows)
private def box30129_14_gram128_left : Option (Grid 12) := box30129_14_gram128_leftRows.map Grid.ofRows
private theorem box30129_14_gram128_left_eq : splitChild? row30129Orientation.signs box30129_14_gram128_run0 0 0 4 5 (138382848598305) false = box30129_14_gram128_left := by decide +kernel

private def box30129_14_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram128_run0 0 0 4 5 (138382848598305) true).map Grid.toRows)
private def box30129_14_gram128_right : Option (Grid 12) := box30129_14_gram128_rightRows.map Grid.ofRows
private theorem box30129_14_gram128_right_eq : splitChild? row30129Orientation.signs box30129_14_gram128_run0 0 0 4 5 (138382848598305) true = box30129_14_gram128_right := by decide +kernel

private theorem box30129_14_gram129_run : box30129_14_gram128_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram128_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram128_left

private def box30129_14_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram128_left 0 0 5 8 (-68683582195074) false).map Grid.toRows)
private def box30129_14_gram129_left : Option (Grid 12) := box30129_14_gram129_leftRows.map Grid.ofRows
private theorem box30129_14_gram129_left_eq : splitChild? row30129Orientation.signs box30129_14_gram128_left 0 0 5 8 (-68683582195074) false = box30129_14_gram129_left := by decide +kernel

private def box30129_14_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram128_left 0 0 5 8 (-68683582195074) true).map Grid.toRows)
private def box30129_14_gram129_right : Option (Grid 12) := box30129_14_gram129_rightRows.map Grid.ofRows
private theorem box30129_14_gram129_right_eq : splitChild? row30129Orientation.signs box30129_14_gram128_left 0 0 5 8 (-68683582195074) true = box30129_14_gram129_right := by decide +kernel

private def box30129_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram129_left.bind (run row30129Orientation.signs 5 0x86526582865265828652))).map Grid.toRows)
private def box30129_14_gram130_run0 : Option (Grid 12) := box30129_14_gram130_run0Rows.map Grid.ofRows
private theorem box30129_14_gram130_run0_eq : (box30129_14_gram129_left.bind (run row30129Orientation.signs 5 0x86526582865265828652)) = box30129_14_gram130_run0 := by decide +kernel

private theorem box30129_14_gram130_run : box30129_14_gram129_left.bind (run row30129Orientation.signs 5 0x86526582865265828652) = box30129_14_gram130_run0 :=
  box30129_14_gram130_run0_eq

private def box30129_14_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram130_run0 0 0 2 8 (-192303802735192) false).map Grid.toRows)
private def box30129_14_gram130_left : Option (Grid 12) := box30129_14_gram130_leftRows.map Grid.ofRows
private theorem box30129_14_gram130_left_eq : splitChild? row30129Orientation.signs box30129_14_gram130_run0 0 0 2 8 (-192303802735192) false = box30129_14_gram130_left := by decide +kernel

private def box30129_14_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram130_run0 0 0 2 8 (-192303802735192) true).map Grid.toRows)
private def box30129_14_gram130_right : Option (Grid 12) := box30129_14_gram130_rightRows.map Grid.ofRows
private theorem box30129_14_gram130_right_eq : splitChild? row30129Orientation.signs box30129_14_gram130_run0 0 0 2 8 (-192303802735192) true = box30129_14_gram130_right := by decide +kernel

private def box30129_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram130_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_14_gram131_run0 : Option (Grid 12) := box30129_14_gram131_run0Rows.map Grid.ofRows
private theorem box30129_14_gram131_run0_eq : (box30129_14_gram130_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_14_gram131_run0 := by decide +kernel

private theorem box30129_14_gram131_run : box30129_14_gram130_left.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_14_gram131_run0 :=
  box30129_14_gram131_run0_eq

def box30129_14_gram131 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_14_gram131_checked : box30129_14_gram131.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram130_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram131_run (by decide +kernel)

private def box30129_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram130_right.bind (run row30129Orientation.signs 4 0x856265b886b56582))).map Grid.toRows)
private def box30129_14_gram132_run0 : Option (Grid 12) := box30129_14_gram132_run0Rows.map Grid.ofRows
private theorem box30129_14_gram132_run0_eq : (box30129_14_gram130_right.bind (run row30129Orientation.signs 4 0x856265b886b56582)) = box30129_14_gram132_run0 := by decide +kernel

private theorem box30129_14_gram132_run : box30129_14_gram130_right.bind (run row30129Orientation.signs 4 0x856265b886b56582) = box30129_14_gram132_run0 :=
  box30129_14_gram132_run0_eq

def box30129_14_gram132 : Tree 12 := .close 4 0x856265b886b56582
private theorem box30129_14_gram132_checked : box30129_14_gram132.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram130_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram132_run (by decide +kernel)

def box30129_14_gram130 : Tree 12 := .split 5 0x86526582865265828652 2 8 (-192303802735192) box30129_14_gram131 box30129_14_gram132
private theorem box30129_14_gram130_checked : box30129_14_gram130.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram129_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram130_run box30129_14_gram130_left_eq box30129_14_gram130_right_eq box30129_14_gram131_checked box30129_14_gram132_checked

private def box30129_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram129_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_14_gram133_run0 : Option (Grid 12) := box30129_14_gram133_run0Rows.map Grid.ofRows
private theorem box30129_14_gram133_run0_eq : (box30129_14_gram129_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_14_gram133_run0 := by decide +kernel

private theorem box30129_14_gram133_run : box30129_14_gram129_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_14_gram133_run0 :=
  box30129_14_gram133_run0_eq

def box30129_14_gram133 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_14_gram133_checked : box30129_14_gram133.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram129_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram133_run (by decide +kernel)

def box30129_14_gram129 : Tree 12 := .split 0 0x0 5 8 (-68683582195074) box30129_14_gram130 box30129_14_gram133
private theorem box30129_14_gram129_checked : box30129_14_gram129.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram128_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram129_run box30129_14_gram129_left_eq box30129_14_gram129_right_eq box30129_14_gram130_checked box30129_14_gram133_checked

private theorem box30129_14_gram134_run : box30129_14_gram128_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram128_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram128_right

private def box30129_14_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram128_right 0 0 5 8 (-68683582195074) false).map Grid.toRows)
private def box30129_14_gram134_left : Option (Grid 12) := box30129_14_gram134_leftRows.map Grid.ofRows
private theorem box30129_14_gram134_left_eq : splitChild? row30129Orientation.signs box30129_14_gram128_right 0 0 5 8 (-68683582195074) false = box30129_14_gram134_left := by decide +kernel

private def box30129_14_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram128_right 0 0 5 8 (-68683582195074) true).map Grid.toRows)
private def box30129_14_gram134_right : Option (Grid 12) := box30129_14_gram134_rightRows.map Grid.ofRows
private theorem box30129_14_gram134_right_eq : splitChild? row30129Orientation.signs box30129_14_gram128_right 0 0 5 8 (-68683582195074) true = box30129_14_gram134_right := by decide +kernel

private def box30129_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram134_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram135_run0 : Option (Grid 12) := box30129_14_gram135_run0Rows.map Grid.ofRows
private theorem box30129_14_gram135_run0_eq : (box30129_14_gram134_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram135_run0 := by decide +kernel

private theorem box30129_14_gram135_run : box30129_14_gram134_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram135_run0 :=
  box30129_14_gram135_run0_eq

def box30129_14_gram135 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram135_checked : box30129_14_gram135.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram134_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram135_run (by decide +kernel)

private def box30129_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram134_right.bind (run row30129Orientation.signs 3 0x856265b88652))).map Grid.toRows)
private def box30129_14_gram136_run0 : Option (Grid 12) := box30129_14_gram136_run0Rows.map Grid.ofRows
private theorem box30129_14_gram136_run0_eq : (box30129_14_gram134_right.bind (run row30129Orientation.signs 3 0x856265b88652)) = box30129_14_gram136_run0 := by decide +kernel

private theorem box30129_14_gram136_run : box30129_14_gram134_right.bind (run row30129Orientation.signs 3 0x856265b88652) = box30129_14_gram136_run0 :=
  box30129_14_gram136_run0_eq

def box30129_14_gram136 : Tree 12 := .close 3 0x856265b88652
private theorem box30129_14_gram136_checked : box30129_14_gram136.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram134_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram136_run (by decide +kernel)

def box30129_14_gram134 : Tree 12 := .split 0 0x0 5 8 (-68683582195074) box30129_14_gram135 box30129_14_gram136
private theorem box30129_14_gram134_checked : box30129_14_gram134.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram128_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram134_run box30129_14_gram134_left_eq box30129_14_gram134_right_eq box30129_14_gram135_checked box30129_14_gram136_checked

def box30129_14_gram128 : Tree 12 := .split 1 0x8562 4 5 (138382848598305) box30129_14_gram129 box30129_14_gram134
private theorem box30129_14_gram128_checked : box30129_14_gram128.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram127_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram128_run box30129_14_gram128_left_eq box30129_14_gram128_right_eq box30129_14_gram129_checked box30129_14_gram134_checked

private def box30129_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram127_right.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_14_gram137_run0 : Option (Grid 12) := box30129_14_gram137_run0Rows.map Grid.ofRows
private theorem box30129_14_gram137_run0_eq : (box30129_14_gram127_right.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_14_gram137_run0 := by decide +kernel

private theorem box30129_14_gram137_run : box30129_14_gram127_right.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_14_gram137_run0 :=
  box30129_14_gram137_run0_eq

private def box30129_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram137_run0 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram137_left : Option (Grid 12) := box30129_14_gram137_leftRows.map Grid.ofRows
private theorem box30129_14_gram137_left_eq : splitChild? row30129Orientation.signs box30129_14_gram137_run0 0 0 5 8 (-57961003630782) false = box30129_14_gram137_left := by decide +kernel

private def box30129_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram137_run0 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram137_right : Option (Grid 12) := box30129_14_gram137_rightRows.map Grid.ofRows
private theorem box30129_14_gram137_right_eq : splitChild? row30129Orientation.signs box30129_14_gram137_run0 0 0 5 8 (-57961003630782) true = box30129_14_gram137_right := by decide +kernel

private def box30129_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram137_left.bind (run row30129Orientation.signs 3 0xba85b485b185))).map Grid.toRows)
private def box30129_14_gram138_run0 : Option (Grid 12) := box30129_14_gram138_run0Rows.map Grid.ofRows
private theorem box30129_14_gram138_run0_eq : (box30129_14_gram137_left.bind (run row30129Orientation.signs 3 0xba85b485b185)) = box30129_14_gram138_run0 := by decide +kernel

private theorem box30129_14_gram138_run : box30129_14_gram137_left.bind (run row30129Orientation.signs 3 0xba85b485b185) = box30129_14_gram138_run0 :=
  box30129_14_gram138_run0_eq

private def box30129_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram138_run0 0 0 4 5 (138382848598305) false).map Grid.toRows)
private def box30129_14_gram138_left : Option (Grid 12) := box30129_14_gram138_leftRows.map Grid.ofRows
private theorem box30129_14_gram138_left_eq : splitChild? row30129Orientation.signs box30129_14_gram138_run0 0 0 4 5 (138382848598305) false = box30129_14_gram138_left := by decide +kernel

private def box30129_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram138_run0 0 0 4 5 (138382848598305) true).map Grid.toRows)
private def box30129_14_gram138_right : Option (Grid 12) := box30129_14_gram138_rightRows.map Grid.ofRows
private theorem box30129_14_gram138_right_eq : splitChild? row30129Orientation.signs box30129_14_gram138_run0 0 0 4 5 (138382848598305) true = box30129_14_gram138_right := by decide +kernel

private def box30129_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram138_left.bind (run row30129Orientation.signs 10 0x86b521946582865242b886b5b265b19491546582))).map Grid.toRows)
private def box30129_14_gram139_run0 : Option (Grid 12) := box30129_14_gram139_run0Rows.map Grid.ofRows
private theorem box30129_14_gram139_run0_eq : (box30129_14_gram138_left.bind (run row30129Orientation.signs 10 0x86b521946582865242b886b5b265b19491546582)) = box30129_14_gram139_run0 := by decide +kernel

private theorem box30129_14_gram139_run : box30129_14_gram138_left.bind (run row30129Orientation.signs 10 0x86b521946582865242b886b5b265b19491546582) = box30129_14_gram139_run0 :=
  box30129_14_gram139_run0_eq

private def box30129_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram139_run0 0 0 2 8 (-158252564720562) false).map Grid.toRows)
private def box30129_14_gram139_left : Option (Grid 12) := box30129_14_gram139_leftRows.map Grid.ofRows
private theorem box30129_14_gram139_left_eq : splitChild? row30129Orientation.signs box30129_14_gram139_run0 0 0 2 8 (-158252564720562) false = box30129_14_gram139_left := by decide +kernel

private def box30129_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram139_run0 0 0 2 8 (-158252564720562) true).map Grid.toRows)
private def box30129_14_gram139_right : Option (Grid 12) := box30129_14_gram139_rightRows.map Grid.ofRows
private theorem box30129_14_gram139_right_eq : splitChild? row30129Orientation.signs box30129_14_gram139_run0 0 0 2 8 (-158252564720562) true = box30129_14_gram139_right := by decide +kernel

private def box30129_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram139_left.bind (run row30129Orientation.signs 12 0x54b9b58686b5b48565828562865286b5658286b565828652))).map Grid.toRows)
private def box30129_14_gram140_run0 : Option (Grid 12) := box30129_14_gram140_run0Rows.map Grid.ofRows
private theorem box30129_14_gram140_run0_eq : (box30129_14_gram139_left.bind (run row30129Orientation.signs 12 0x54b9b58686b5b48565828562865286b5658286b565828652)) = box30129_14_gram140_run0 := by decide +kernel

private theorem box30129_14_gram140_run : box30129_14_gram139_left.bind (run row30129Orientation.signs 12 0x54b9b58686b5b48565828562865286b5658286b565828652) = box30129_14_gram140_run0 :=
  box30129_14_gram140_run0_eq

def box30129_14_gram140 : Tree 12 := .close 12 0x54b9b58686b5b48565828562865286b5658286b565828652
private theorem box30129_14_gram140_checked : box30129_14_gram140.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram139_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram140_run (by decide +kernel)

private def box30129_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram139_right.bind (run row30129Orientation.signs 28 0xb165b56461526451654161ba64b8b1a686b5a6856582865261526142425164b886b52194a6826582865242b886b5b285a285b26565824251))).map Grid.toRows)
private def box30129_14_gram141_run0 : Option (Grid 12) := box30129_14_gram141_run0Rows.map Grid.ofRows
private theorem box30129_14_gram141_run0_eq : (box30129_14_gram139_right.bind (run row30129Orientation.signs 28 0xb165b56461526451654161ba64b8b1a686b5a6856582865261526142425164b886b52194a6826582865242b886b5b285a285b26565824251)) = box30129_14_gram141_run0 := by decide +kernel

private theorem box30129_14_gram141_run : box30129_14_gram139_right.bind (run row30129Orientation.signs 28 0xb165b56461526451654161ba64b8b1a686b5a6856582865261526142425164b886b52194a6826582865242b886b5b285a285b26565824251) = box30129_14_gram141_run0 :=
  box30129_14_gram141_run0_eq

def box30129_14_gram141 : Tree 12 := .close 28 0xb165b56461526451654161ba64b8b1a686b5a6856582865261526142425164b886b52194a6826582865242b886b5b285a285b26565824251
private theorem box30129_14_gram141_checked : box30129_14_gram141.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram141_run (by decide +kernel)

def box30129_14_gram139 : Tree 12 := .split 10 0x86b521946582865242b886b5b265b19491546582 2 8 (-158252564720562) box30129_14_gram140 box30129_14_gram141
private theorem box30129_14_gram139_checked : box30129_14_gram139.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram139_run box30129_14_gram139_left_eq box30129_14_gram139_right_eq box30129_14_gram140_checked box30129_14_gram141_checked

private def box30129_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram138_right.bind (run row30129Orientation.signs 20 0x86b561b46582615264b886b56582865286b56582865286b5658286b5b5946582b485b19491548154))).map Grid.toRows)
private def box30129_14_gram142_run0 : Option (Grid 12) := box30129_14_gram142_run0Rows.map Grid.ofRows
private theorem box30129_14_gram142_run0_eq : (box30129_14_gram138_right.bind (run row30129Orientation.signs 20 0x86b561b46582615264b886b56582865286b56582865286b5658286b5b5946582b485b19491548154)) = box30129_14_gram142_run0 := by decide +kernel

private theorem box30129_14_gram142_run : box30129_14_gram138_right.bind (run row30129Orientation.signs 20 0x86b561b46582615264b886b56582865286b56582865286b5658286b5b5946582b485b19491548154) = box30129_14_gram142_run0 :=
  box30129_14_gram142_run0_eq

private def box30129_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram142_run0 0 0 2 8 (-158252564720562) false).map Grid.toRows)
private def box30129_14_gram142_left : Option (Grid 12) := box30129_14_gram142_leftRows.map Grid.ofRows
private theorem box30129_14_gram142_left_eq : splitChild? row30129Orientation.signs box30129_14_gram142_run0 0 0 2 8 (-158252564720562) false = box30129_14_gram142_left := by decide +kernel

private def box30129_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram142_run0 0 0 2 8 (-158252564720562) true).map Grid.toRows)
private def box30129_14_gram142_right : Option (Grid 12) := box30129_14_gram142_rightRows.map Grid.ofRows
private theorem box30129_14_gram142_right_eq : splitChild? row30129Orientation.signs box30129_14_gram142_run0 0 0 2 8 (-158252564720562) true = box30129_14_gram142_right := by decide +kernel

private def box30129_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram142_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_14_gram143_run0 : Option (Grid 12) := box30129_14_gram143_run0Rows.map Grid.ofRows
private theorem box30129_14_gram143_run0_eq : (box30129_14_gram142_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_14_gram143_run0 := by decide +kernel

private theorem box30129_14_gram143_run : box30129_14_gram142_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_14_gram143_run0 :=
  box30129_14_gram143_run0_eq

def box30129_14_gram143 : Tree 12 := .close 2 0x80548562
private theorem box30129_14_gram143_checked : box30129_14_gram143.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram143_run (by decide +kernel)

private def box30129_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram142_right.bind (run row30129Orientation.signs 13 0x8651654164b861b881b686b561b5b16561546582865261526451))).map Grid.toRows)
private def box30129_14_gram144_run0 : Option (Grid 12) := box30129_14_gram144_run0Rows.map Grid.ofRows
private theorem box30129_14_gram144_run0_eq : (box30129_14_gram142_right.bind (run row30129Orientation.signs 13 0x8651654164b861b881b686b561b5b16561546582865261526451)) = box30129_14_gram144_run0 := by decide +kernel

private theorem box30129_14_gram144_run : box30129_14_gram142_right.bind (run row30129Orientation.signs 13 0x8651654164b861b881b686b561b5b16561546582865261526451) = box30129_14_gram144_run0 :=
  box30129_14_gram144_run0_eq

def box30129_14_gram144 : Tree 12 := .close 13 0x8651654164b861b881b686b561b5b16561546582865261526451
private theorem box30129_14_gram144_checked : box30129_14_gram144.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram144_run (by decide +kernel)

def box30129_14_gram142 : Tree 12 := .split 20 0x86b561b46582615264b886b56582865286b56582865286b5658286b5b5946582b485b19491548154 2 8 (-158252564720562) box30129_14_gram143 box30129_14_gram144
private theorem box30129_14_gram142_checked : box30129_14_gram142.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram142_run box30129_14_gram142_left_eq box30129_14_gram142_right_eq box30129_14_gram143_checked box30129_14_gram144_checked

def box30129_14_gram138 : Tree 12 := .split 3 0xba85b485b185 4 5 (138382848598305) box30129_14_gram139 box30129_14_gram142
private theorem box30129_14_gram138_checked : box30129_14_gram138.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram137_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram138_run box30129_14_gram138_left_eq box30129_14_gram138_right_eq box30129_14_gram139_checked box30129_14_gram142_checked

private def box30129_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram137_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652))).map Grid.toRows)
private def box30129_14_gram145_run0 : Option (Grid 12) := box30129_14_gram145_run0Rows.map Grid.ofRows
private theorem box30129_14_gram145_run0_eq : (box30129_14_gram137_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652)) = box30129_14_gram145_run0 := by decide +kernel

private theorem box30129_14_gram145_run : box30129_14_gram137_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652) = box30129_14_gram145_run0 :=
  box30129_14_gram145_run0_eq

def box30129_14_gram145 : Tree 12 := .close 5 0x856265b886b565828652
private theorem box30129_14_gram145_checked : box30129_14_gram145.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram137_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram145_run (by decide +kernel)

def box30129_14_gram137 : Tree 12 := .split 4 0x6582865265828652 5 8 (-57961003630782) box30129_14_gram138 box30129_14_gram145
private theorem box30129_14_gram137_checked : box30129_14_gram137.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram127_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram137_run box30129_14_gram137_left_eq box30129_14_gram137_right_eq box30129_14_gram138_checked box30129_14_gram145_checked

def box30129_14_gram127 : Tree 12 := .split 0 0x0 2 8 (-175278183727877) box30129_14_gram128 box30129_14_gram137
private theorem box30129_14_gram127_checked : box30129_14_gram127.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram127_run box30129_14_gram127_left_eq box30129_14_gram127_right_eq box30129_14_gram128_checked box30129_14_gram137_checked

private theorem box30129_14_gram146_run : box30129_14_gram126_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram126_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram126_right

private def box30129_14_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram126_right 0 0 2 8 (-175278183727877) false).map Grid.toRows)
private def box30129_14_gram146_left : Option (Grid 12) := box30129_14_gram146_leftRows.map Grid.ofRows
private theorem box30129_14_gram146_left_eq : splitChild? row30129Orientation.signs box30129_14_gram126_right 0 0 2 8 (-175278183727877) false = box30129_14_gram146_left := by decide +kernel

private def box30129_14_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram126_right 0 0 2 8 (-175278183727877) true).map Grid.toRows)
private def box30129_14_gram146_right : Option (Grid 12) := box30129_14_gram146_rightRows.map Grid.ofRows
private theorem box30129_14_gram146_right_eq : splitChild? row30129Orientation.signs box30129_14_gram126_right 0 0 2 8 (-175278183727877) true = box30129_14_gram146_right := by decide +kernel

private def box30129_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram146_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_14_gram147_run0 : Option (Grid 12) := box30129_14_gram147_run0Rows.map Grid.ofRows
private theorem box30129_14_gram147_run0_eq : (box30129_14_gram146_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_14_gram147_run0 := by decide +kernel

private theorem box30129_14_gram147_run : box30129_14_gram146_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_14_gram147_run0 :=
  box30129_14_gram147_run0_eq

def box30129_14_gram147 : Tree 12 := .close 2 0x80548562
private theorem box30129_14_gram147_checked : box30129_14_gram147.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram146_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram147_run (by decide +kernel)

private def box30129_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram146_right.bind (run row30129Orientation.signs 4 0x6582865265828652))).map Grid.toRows)
private def box30129_14_gram148_run0 : Option (Grid 12) := box30129_14_gram148_run0Rows.map Grid.ofRows
private theorem box30129_14_gram148_run0_eq : (box30129_14_gram146_right.bind (run row30129Orientation.signs 4 0x6582865265828652)) = box30129_14_gram148_run0 := by decide +kernel

private theorem box30129_14_gram148_run : box30129_14_gram146_right.bind (run row30129Orientation.signs 4 0x6582865265828652) = box30129_14_gram148_run0 :=
  box30129_14_gram148_run0_eq

private def box30129_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram148_run0 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram148_left : Option (Grid 12) := box30129_14_gram148_leftRows.map Grid.ofRows
private theorem box30129_14_gram148_left_eq : splitChild? row30129Orientation.signs box30129_14_gram148_run0 0 0 5 8 (-57961003630782) false = box30129_14_gram148_left := by decide +kernel

private def box30129_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram148_run0 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram148_right : Option (Grid 12) := box30129_14_gram148_rightRows.map Grid.ofRows
private theorem box30129_14_gram148_right_eq : splitChild? row30129Orientation.signs box30129_14_gram148_run0 0 0 5 8 (-57961003630782) true = box30129_14_gram148_right := by decide +kernel

private def box30129_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram148_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram149_run0 : Option (Grid 12) := box30129_14_gram149_run0Rows.map Grid.ofRows
private theorem box30129_14_gram149_run0_eq : (box30129_14_gram148_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram149_run0 := by decide +kernel

private theorem box30129_14_gram149_run : box30129_14_gram148_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram149_run0 :=
  box30129_14_gram149_run0_eq

def box30129_14_gram149 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram149_checked : box30129_14_gram149.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram148_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram149_run (by decide +kernel)

private def box30129_14_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram148_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652))).map Grid.toRows)
private def box30129_14_gram150_run0 : Option (Grid 12) := box30129_14_gram150_run0Rows.map Grid.ofRows
private theorem box30129_14_gram150_run0_eq : (box30129_14_gram148_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652)) = box30129_14_gram150_run0 := by decide +kernel

private theorem box30129_14_gram150_run : box30129_14_gram148_right.bind (run row30129Orientation.signs 5 0x856265b886b565828652) = box30129_14_gram150_run0 :=
  box30129_14_gram150_run0_eq

def box30129_14_gram150 : Tree 12 := .close 5 0x856265b886b565828652
private theorem box30129_14_gram150_checked : box30129_14_gram150.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram148_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram150_run (by decide +kernel)

def box30129_14_gram148 : Tree 12 := .split 4 0x6582865265828652 5 8 (-57961003630782) box30129_14_gram149 box30129_14_gram150
private theorem box30129_14_gram148_checked : box30129_14_gram148.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram146_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram148_run box30129_14_gram148_left_eq box30129_14_gram148_right_eq box30129_14_gram149_checked box30129_14_gram150_checked

def box30129_14_gram146 : Tree 12 := .split 0 0x0 2 8 (-175278183727877) box30129_14_gram147 box30129_14_gram148
private theorem box30129_14_gram146_checked : box30129_14_gram146.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram126_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram146_run box30129_14_gram146_left_eq box30129_14_gram146_right_eq box30129_14_gram147_checked box30129_14_gram148_checked

def box30129_14_gram126 : Tree 12 := .split 0 0x0 4 5 (159515914551832) box30129_14_gram127 box30129_14_gram146
private theorem box30129_14_gram126_checked : box30129_14_gram126.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram124_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram126_run box30129_14_gram126_left_eq box30129_14_gram126_right_eq box30129_14_gram127_checked box30129_14_gram146_checked

def box30129_14_gram124 : Tree 12 := .split 0 0x0 5 8 (-87143645002853) box30129_14_gram125 box30129_14_gram126
private theorem box30129_14_gram124_checked : box30129_14_gram124.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram123_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram124_run box30129_14_gram124_left_eq box30129_14_gram124_right_eq box30129_14_gram125_checked box30129_14_gram126_checked

private theorem box30129_14_gram151_run : box30129_14_gram123_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram123_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram123_right

private def box30129_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram123_right 0 0 5 8 (-87143645002853) false).map Grid.toRows)
private def box30129_14_gram151_left : Option (Grid 12) := box30129_14_gram151_leftRows.map Grid.ofRows
private theorem box30129_14_gram151_left_eq : splitChild? row30129Orientation.signs box30129_14_gram123_right 0 0 5 8 (-87143645002853) false = box30129_14_gram151_left := by decide +kernel

private def box30129_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram123_right 0 0 5 8 (-87143645002853) true).map Grid.toRows)
private def box30129_14_gram151_right : Option (Grid 12) := box30129_14_gram151_rightRows.map Grid.ofRows
private theorem box30129_14_gram151_right_eq : splitChild? row30129Orientation.signs box30129_14_gram123_right 0 0 5 8 (-87143645002853) true = box30129_14_gram151_right := by decide +kernel

private def box30129_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram151_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram152_run0 : Option (Grid 12) := box30129_14_gram152_run0Rows.map Grid.ofRows
private theorem box30129_14_gram152_run0_eq : (box30129_14_gram151_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram152_run0 := by decide +kernel

private theorem box30129_14_gram152_run : box30129_14_gram151_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram152_run0 :=
  box30129_14_gram152_run0_eq

def box30129_14_gram152 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram152_checked : box30129_14_gram152.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram151_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram152_run (by decide +kernel)

private theorem box30129_14_gram153_run : box30129_14_gram151_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram151_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram151_right

private def box30129_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram151_right 0 0 4 5 (159515914551832) false).map Grid.toRows)
private def box30129_14_gram153_left : Option (Grid 12) := box30129_14_gram153_leftRows.map Grid.ofRows
private theorem box30129_14_gram153_left_eq : splitChild? row30129Orientation.signs box30129_14_gram151_right 0 0 4 5 (159515914551832) false = box30129_14_gram153_left := by decide +kernel

private def box30129_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram151_right 0 0 4 5 (159515914551832) true).map Grid.toRows)
private def box30129_14_gram153_right : Option (Grid 12) := box30129_14_gram153_rightRows.map Grid.ofRows
private theorem box30129_14_gram153_right_eq : splitChild? row30129Orientation.signs box30129_14_gram151_right 0 0 4 5 (159515914551832) true = box30129_14_gram153_right := by decide +kernel

private def box30129_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram153_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_14_gram154_run0 : Option (Grid 12) := box30129_14_gram154_run0Rows.map Grid.ofRows
private theorem box30129_14_gram154_run0_eq : (box30129_14_gram153_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_14_gram154_run0 := by decide +kernel

private theorem box30129_14_gram154_run : box30129_14_gram153_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_14_gram154_run0 :=
  box30129_14_gram154_run0_eq

private def box30129_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram154_run0 0 0 2 8 (-107175707698617) false).map Grid.toRows)
private def box30129_14_gram154_left : Option (Grid 12) := box30129_14_gram154_leftRows.map Grid.ofRows
private theorem box30129_14_gram154_left_eq : splitChild? row30129Orientation.signs box30129_14_gram154_run0 0 0 2 8 (-107175707698617) false = box30129_14_gram154_left := by decide +kernel

private def box30129_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram154_run0 0 0 2 8 (-107175707698617) true).map Grid.toRows)
private def box30129_14_gram154_right : Option (Grid 12) := box30129_14_gram154_rightRows.map Grid.ofRows
private theorem box30129_14_gram154_right_eq : splitChild? row30129Orientation.signs box30129_14_gram154_run0 0 0 2 8 (-107175707698617) true = box30129_14_gram154_right := by decide +kernel

private def box30129_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram154_left.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_14_gram155_run0 : Option (Grid 12) := box30129_14_gram155_run0Rows.map Grid.ofRows
private theorem box30129_14_gram155_run0_eq : (box30129_14_gram154_left.bind (run row30129Orientation.signs 1 0x8652)) = box30129_14_gram155_run0 := by decide +kernel

private theorem box30129_14_gram155_run : box30129_14_gram154_left.bind (run row30129Orientation.signs 1 0x8652) = box30129_14_gram155_run0 :=
  box30129_14_gram155_run0_eq

private def box30129_14_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram155_run0 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram155_left : Option (Grid 12) := box30129_14_gram155_leftRows.map Grid.ofRows
private theorem box30129_14_gram155_left_eq : splitChild? row30129Orientation.signs box30129_14_gram155_run0 0 0 5 8 (-57961003630782) false = box30129_14_gram155_left := by decide +kernel

private def box30129_14_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram155_run0 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram155_right : Option (Grid 12) := box30129_14_gram155_rightRows.map Grid.ofRows
private theorem box30129_14_gram155_right_eq : splitChild? row30129Orientation.signs box30129_14_gram155_run0 0 0 5 8 (-57961003630782) true = box30129_14_gram155_right := by decide +kernel

private def box30129_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram155_left.bind (run row30129Orientation.signs 20 0x86b52194658242b886b5b2656582425186b52194658242b886b5b265658286b5b485b285a2856582))).map Grid.toRows)
private def box30129_14_gram156_run0 : Option (Grid 12) := box30129_14_gram156_run0Rows.map Grid.ofRows
private theorem box30129_14_gram156_run0_eq : (box30129_14_gram155_left.bind (run row30129Orientation.signs 20 0x86b52194658242b886b5b2656582425186b52194658242b886b5b265658286b5b485b285a2856582)) = box30129_14_gram156_run0 := by decide +kernel

private theorem box30129_14_gram156_run : box30129_14_gram155_left.bind (run row30129Orientation.signs 20 0x86b52194658242b886b5b2656582425186b52194658242b886b5b265658286b5b485b285a2856582) = box30129_14_gram156_run0 :=
  box30129_14_gram156_run0_eq

private def box30129_14_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram156_run0 0 0 4 5 (138382848598305) false).map Grid.toRows)
private def box30129_14_gram156_left : Option (Grid 12) := box30129_14_gram156_leftRows.map Grid.ofRows
private theorem box30129_14_gram156_left_eq : splitChild? row30129Orientation.signs box30129_14_gram156_run0 0 0 4 5 (138382848598305) false = box30129_14_gram156_left := by decide +kernel

private def box30129_14_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram156_run0 0 0 4 5 (138382848598305) true).map Grid.toRows)
private def box30129_14_gram156_right : Option (Grid 12) := box30129_14_gram156_rightRows.map Grid.ofRows
private theorem box30129_14_gram156_right_eq : splitChild? row30129Orientation.signs box30129_14_gram156_run0 0 0 4 5 (138382848598305) true = box30129_14_gram156_right := by decide +kernel

private def box30129_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram156_left.bind (run row30129Orientation.signs 13 0x86b5b2946582405142b886b5b265658286b59154658250424251))).map Grid.toRows)
private def box30129_14_gram157_run0 : Option (Grid 12) := box30129_14_gram157_run0Rows.map Grid.ofRows
private theorem box30129_14_gram157_run0_eq : (box30129_14_gram156_left.bind (run row30129Orientation.signs 13 0x86b5b2946582405142b886b5b265658286b59154658250424251)) = box30129_14_gram157_run0 := by decide +kernel

private theorem box30129_14_gram157_run : box30129_14_gram156_left.bind (run row30129Orientation.signs 13 0x86b5b2946582405142b886b5b265658286b59154658250424251) = box30129_14_gram157_run0 :=
  box30129_14_gram157_run0_eq

private def box30129_14_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram157_run0 0 0 2 8 (-124201326705932) false).map Grid.toRows)
private def box30129_14_gram157_left : Option (Grid 12) := box30129_14_gram157_leftRows.map Grid.ofRows
private theorem box30129_14_gram157_left_eq : splitChild? row30129Orientation.signs box30129_14_gram157_run0 0 0 2 8 (-124201326705932) false = box30129_14_gram157_left := by decide +kernel

private def box30129_14_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram157_run0 0 0 2 8 (-124201326705932) true).map Grid.toRows)
private def box30129_14_gram157_right : Option (Grid 12) := box30129_14_gram157_rightRows.map Grid.ofRows
private theorem box30129_14_gram157_right_eq : splitChild? row30129Orientation.signs box30129_14_gram157_run0 0 0 2 8 (-124201326705932) true = box30129_14_gram157_right := by decide +kernel

private def box30129_14_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram157_left.bind (run row30129Orientation.signs 25 0xb195b165b194b56461546582b4826451612064b886b5b294219460546582406286526052504264b842b886b5b26565828652))).map Grid.toRows)
private def box30129_14_gram158_run0 : Option (Grid 12) := box30129_14_gram158_run0Rows.map Grid.ofRows
private theorem box30129_14_gram158_run0_eq : (box30129_14_gram157_left.bind (run row30129Orientation.signs 25 0xb195b165b194b56461546582b4826451612064b886b5b294219460546582406286526052504264b842b886b5b26565828652)) = box30129_14_gram158_run0 := by decide +kernel

private theorem box30129_14_gram158_run : box30129_14_gram157_left.bind (run row30129Orientation.signs 25 0xb195b165b194b56461546582b4826451612064b886b5b294219460546582406286526052504264b842b886b5b26565828652) = box30129_14_gram158_run0 :=
  box30129_14_gram158_run0_eq

def box30129_14_gram158 : Tree 12 := .close 25 0xb195b165b194b56461546582b4826451612064b886b5b294219460546582406286526052504264b842b886b5b26565828652
private theorem box30129_14_gram158_checked : box30129_14_gram158.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram157_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram158_run (by decide +kernel)

private def box30129_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram157_right.bind (run row30129Orientation.signs 21 0x65416420612064b560b52154b0546582b482b562b0624062b0526052504264b842b886b5b265b2846582))).map Grid.toRows)
private def box30129_14_gram159_run0 : Option (Grid 12) := box30129_14_gram159_run0Rows.map Grid.ofRows
private theorem box30129_14_gram159_run0_eq : (box30129_14_gram157_right.bind (run row30129Orientation.signs 21 0x65416420612064b560b52154b0546582b482b562b0624062b0526052504264b842b886b5b265b2846582)) = box30129_14_gram159_run0 := by decide +kernel

private theorem box30129_14_gram159_run : box30129_14_gram157_right.bind (run row30129Orientation.signs 21 0x65416420612064b560b52154b0546582b482b562b0624062b0526052504264b842b886b5b265b2846582) = box30129_14_gram159_run0 :=
  box30129_14_gram159_run0_eq

def box30129_14_gram159 : Tree 12 := .close 21 0x65416420612064b560b52154b0546582b482b562b0624062b0526052504264b842b886b5b265b2846582
private theorem box30129_14_gram159_checked : box30129_14_gram159.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram157_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram159_run (by decide +kernel)

def box30129_14_gram157 : Tree 12 := .split 13 0x86b5b2946582405142b886b5b265658286b59154658250424251 2 8 (-124201326705932) box30129_14_gram158 box30129_14_gram159
private theorem box30129_14_gram157_checked : box30129_14_gram157.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram156_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram157_run box30129_14_gram157_left_eq box30129_14_gram157_right_eq box30129_14_gram158_checked box30129_14_gram159_checked

private def box30129_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram156_right.bind (run row30129Orientation.signs 32 0x6541615061206042504250b1642042b864b560b56485b265b05460546582b06240625042405142b886b564b5b265b0a4b2946054b0926582a042904250424251405142b886b564b5ba85b265b594b2942154658250424251905164b842b886b5b485a485b185b265b19481949854915421546582a052504242515041))).map Grid.toRows)
private def box30129_14_gram160_run0 : Option (Grid 12) := box30129_14_gram160_run0Rows.map Grid.ofRows
private theorem box30129_14_gram160_run0_eq : (box30129_14_gram156_right.bind (run row30129Orientation.signs 32 0x6541615061206042504250b1642042b864b560b56485b265b05460546582b06240625042405142b886b564b5b265b0a4b2946054b0926582a042904250424251405142b886b564b5ba85b265b594b2942154658250424251905164b842b886b5b485a485b185b265b19481949854915421546582a052504242515041)) = box30129_14_gram160_run0 := by decide +kernel

private def box30129_14_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram160_run0.bind (run row30129Orientation.signs 30 0x6541615061206042504250b1642042b864b560b56485b265b05460546582b06240625042405142b886b564b5b265b0a4b2946054b0926582a0429042))).map Grid.toRows)
private def box30129_14_gram160_run32 : Option (Grid 12) := box30129_14_gram160_run32Rows.map Grid.ofRows
private theorem box30129_14_gram160_run32_eq : (box30129_14_gram160_run0.bind (run row30129Orientation.signs 30 0x6541615061206042504250b1642042b864b560b56485b265b05460546582b06240625042405142b886b564b5b265b0a4b2946054b0926582a0429042)) = box30129_14_gram160_run32 := by decide +kernel

private theorem box30129_14_gram160_run : box30129_14_gram156_right.bind (run row30129Orientation.signs 62 0x6541615061206042504250b1642042b864b560b56485b265b05460546582b06240625042405142b886b564b5b265b0a4b2946054b0926582a042904250424251405142b886b564b5ba85b265b594b2942154658250424251905164b842b886b5b485a485b185b265b19481949854915421546582a052504242515041) = box30129_14_gram160_run32 :=
  run_from_eq row30129Orientation.signs 32 30 0x6541615061206042504250b1642042b864b560b56485b265b05460546582b06240625042405142b886b564b5b265b0a4b2946054b0926582a042904250424251405142b886b564b5ba85b265b594b2942154658250424251905164b842b886b5b485a485b185b265b19481949854915421546582a052504242515041 box30129_14_gram160_run0_eq (box30129_14_gram160_run32_eq)

def box30129_14_gram160 : Tree 12 := .close 62 0x6541615061206042504250b1642042b864b560b56485b265b05460546582b06240625042405142b886b564b5b265b0a4b2946054b0926582a042904250424251405142b886b564b5ba85b265b594b2942154658250424251905164b842b886b5b485a485b185b265b19481949854915421546582a052504242515041
private theorem box30129_14_gram160_checked : box30129_14_gram160.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram156_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram160_run (by decide +kernel)

def box30129_14_gram156 : Tree 12 := .split 20 0x86b52194658242b886b5b2656582425186b52194658242b886b5b265658286b5b485b285a2856582 4 5 (138382848598305) box30129_14_gram157 box30129_14_gram160
private theorem box30129_14_gram156_checked : box30129_14_gram156.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram155_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram156_run box30129_14_gram156_left_eq box30129_14_gram156_right_eq box30129_14_gram157_checked box30129_14_gram160_checked

private def box30129_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram155_right.bind (run row30129Orientation.signs 27 0x42b886b5b26521946582865286b56582865242b886b5b26565828652425186b52194658242b886b5b2656582865286b5b28565828652))).map Grid.toRows)
private def box30129_14_gram161_run0 : Option (Grid 12) := box30129_14_gram161_run0Rows.map Grid.ofRows
private theorem box30129_14_gram161_run0_eq : (box30129_14_gram155_right.bind (run row30129Orientation.signs 27 0x42b886b5b26521946582865286b56582865242b886b5b26565828652425186b52194658242b886b5b2656582865286b5b28565828652)) = box30129_14_gram161_run0 := by decide +kernel

private theorem box30129_14_gram161_run : box30129_14_gram155_right.bind (run row30129Orientation.signs 27 0x42b886b5b26521946582865286b56582865242b886b5b26565828652425186b52194658242b886b5b2656582865286b5b28565828652) = box30129_14_gram161_run0 :=
  box30129_14_gram161_run0_eq

private def box30129_14_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram161_run0 0 0 4 5 (138382848598305) false).map Grid.toRows)
private def box30129_14_gram161_left : Option (Grid 12) := box30129_14_gram161_leftRows.map Grid.ofRows
private theorem box30129_14_gram161_left_eq : splitChild? row30129Orientation.signs box30129_14_gram161_run0 0 0 4 5 (138382848598305) false = box30129_14_gram161_left := by decide +kernel

private def box30129_14_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram161_run0 0 0 4 5 (138382848598305) true).map Grid.toRows)
private def box30129_14_gram161_right : Option (Grid 12) := box30129_14_gram161_rightRows.map Grid.ofRows
private theorem box30129_14_gram161_right_eq : splitChild? row30129Orientation.signs box30129_14_gram161_run0 0 0 4 5 (138382848598305) true = box30129_14_gram161_right := by decide +kernel

private def box30129_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram161_left.bind (run row30129Orientation.signs 19 0x20b66085b084b0628062406280526052405250425041406260545042405164b8645250424251))).map Grid.toRows)
private def box30129_14_gram162_run0 : Option (Grid 12) := box30129_14_gram162_run0Rows.map Grid.ofRows
private theorem box30129_14_gram162_run0_eq : (box30129_14_gram161_left.bind (run row30129Orientation.signs 19 0x20b66085b084b0628062406280526052405250425041406260545042405164b8645250424251)) = box30129_14_gram162_run0 := by decide +kernel

private theorem box30129_14_gram162_run : box30129_14_gram161_left.bind (run row30129Orientation.signs 19 0x20b66085b084b0628062406280526052405250425041406260545042405164b8645250424251) = box30129_14_gram162_run0 :=
  box30129_14_gram162_run0_eq

def box30129_14_gram162 : Tree 12 := .close 19 0x20b66085b084b0628062406280526052405250425041406260545042405164b8645250424251
private theorem box30129_14_gram162_checked : box30129_14_gram162.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram161_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram162_run (by decide +kernel)

private def box30129_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram161_right.bind (run row30129Orientation.signs 31 0x405254616451425150412140612064b886b52154605465824062865250424251405164b842b886b5b48564856085b2652154658286528052504242515041))).map Grid.toRows)
private def box30129_14_gram163_run0 : Option (Grid 12) := box30129_14_gram163_run0Rows.map Grid.ofRows
private theorem box30129_14_gram163_run0_eq : (box30129_14_gram161_right.bind (run row30129Orientation.signs 31 0x405254616451425150412140612064b886b52154605465824062865250424251405164b842b886b5b48564856085b2652154658286528052504242515041)) = box30129_14_gram163_run0 := by decide +kernel

private theorem box30129_14_gram163_run : box30129_14_gram161_right.bind (run row30129Orientation.signs 31 0x405254616451425150412140612064b886b52154605465824062865250424251405164b842b886b5b48564856085b2652154658286528052504242515041) = box30129_14_gram163_run0 :=
  box30129_14_gram163_run0_eq

def box30129_14_gram163 : Tree 12 := .close 31 0x405254616451425150412140612064b886b52154605465824062865250424251405164b842b886b5b48564856085b2652154658286528052504242515041
private theorem box30129_14_gram163_checked : box30129_14_gram163.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram161_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram163_run (by decide +kernel)

def box30129_14_gram161 : Tree 12 := .split 27 0x42b886b5b26521946582865286b56582865242b886b5b26565828652425186b52194658242b886b5b2656582865286b5b28565828652 4 5 (138382848598305) box30129_14_gram162 box30129_14_gram163
private theorem box30129_14_gram161_checked : box30129_14_gram161.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram155_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram161_run box30129_14_gram161_left_eq box30129_14_gram161_right_eq box30129_14_gram162_checked box30129_14_gram163_checked

def box30129_14_gram155 : Tree 12 := .split 1 0x8652 5 8 (-57961003630782) box30129_14_gram156 box30129_14_gram161
private theorem box30129_14_gram155_checked : box30129_14_gram155.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram154_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram155_run box30129_14_gram155_left_eq box30129_14_gram155_right_eq box30129_14_gram156_checked box30129_14_gram161_checked

private def box30129_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram154_right.bind (run row30129Orientation.signs 1 0x4251))).map Grid.toRows)
private def box30129_14_gram164_run0 : Option (Grid 12) := box30129_14_gram164_run0Rows.map Grid.ofRows
private theorem box30129_14_gram164_run0_eq : (box30129_14_gram154_right.bind (run row30129Orientation.signs 1 0x4251)) = box30129_14_gram164_run0 := by decide +kernel

private theorem box30129_14_gram164_run : box30129_14_gram154_right.bind (run row30129Orientation.signs 1 0x4251) = box30129_14_gram164_run0 :=
  box30129_14_gram164_run0_eq

private def box30129_14_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram164_run0 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram164_left : Option (Grid 12) := box30129_14_gram164_leftRows.map Grid.ofRows
private theorem box30129_14_gram164_left_eq : splitChild? row30129Orientation.signs box30129_14_gram164_run0 0 0 5 8 (-57961003630782) false = box30129_14_gram164_left := by decide +kernel

private def box30129_14_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram164_run0 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram164_right : Option (Grid 12) := box30129_14_gram164_rightRows.map Grid.ofRows
private theorem box30129_14_gram164_right_eq : splitChild? row30129Orientation.signs box30129_14_gram164_run0 0 0 5 8 (-57961003630782) true = box30129_14_gram164_right := by decide +kernel

private def box30129_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram164_left.bind (run row30129Orientation.signs 32 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b581b5ba85a685b185b265b194b284215486b296826582b482b5628152984261425042425164b842b8b265b284215486b26582b562425142b8b265b284215486b2a6826582b562425142b8b265b284215486b2658242b8b26586b26582b5622194b28486b242b8b28442512194425121ba42b886b5b2a5ba85b485a285b1859854))).map Grid.toRows)
private def box30129_14_gram165_run0 : Option (Grid 12) := box30129_14_gram165_run0Rows.map Grid.ofRows
private theorem box30129_14_gram165_run0_eq : (box30129_14_gram164_left.bind (run row30129Orientation.signs 32 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b581b5ba85a685b185b265b194b284215486b296826582b482b5628152984261425042425164b842b8b265b284215486b26582b562425142b8b265b284215486b2a6826582b562425142b8b265b284215486b2658242b8b26586b26582b5622194b28486b242b8b28442512194425121ba42b886b5b2a5ba85b485a285b1859854)) = box30129_14_gram165_run0 := by decide +kernel

private def box30129_14_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram165_run0.bind (run row30129Orientation.signs 32 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b581b5ba85a685b185b265b194b284215486b296826582b482b5628152984261425042425164b842b8b265b284215486b26582b562425142b8b265b284215486b2))).map Grid.toRows)
private def box30129_14_gram165_run32 : Option (Grid 12) := box30129_14_gram165_run32Rows.map Grid.ofRows
private theorem box30129_14_gram165_run32_eq : (box30129_14_gram165_run0.bind (run row30129Orientation.signs 32 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b581b5ba85a685b185b265b194b284215486b296826582b482b5628152984261425042425164b842b8b265b284215486b26582b562425142b8b265b284215486b2)) = box30129_14_gram165_run32 := by decide +kernel

private def box30129_14_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram165_run32.bind (run row30129Orientation.signs 28 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b5))).map Grid.toRows)
private def box30129_14_gram165_run64 : Option (Grid 12) := box30129_14_gram165_run64Rows.map Grid.ofRows
private theorem box30129_14_gram165_run64_eq : (box30129_14_gram165_run32.bind (run row30129Orientation.signs 28 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b5)) = box30129_14_gram165_run64 := by decide +kernel

private theorem box30129_14_gram165_run : box30129_14_gram164_left.bind (run row30129Orientation.signs 92 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b581b5ba85a685b185b265b194b284215486b296826582b482b5628152984261425042425164b842b8b265b284215486b26582b562425142b8b265b284215486b2a6826582b562425142b8b265b284215486b2658242b8b26586b26582b5622194b28486b242b8b28442512194425121ba42b886b5b2a5ba85b485a285b1859854) = box30129_14_gram165_run64 :=
  run_from_eq row30129Orientation.signs 32 60 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b581b5ba85a685b185b265b194b284215486b296826582b482b5628152984261425042425164b842b8b265b284215486b26582b562425142b8b265b284215486b2a6826582b562425142b8b265b284215486b2658242b8b26586b26582b5622194b28486b242b8b28442512194425121ba42b886b5b2a5ba85b485a285b1859854 box30129_14_gram165_run0_eq (run_from_eq row30129Orientation.signs 32 28 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b581b5ba85a685b185b265b194b284215486b296826582b482b5628152984261425042425164b842b8b265b284215486b26582b562425142b8b265b284215486b2 box30129_14_gram165_run32_eq (box30129_14_gram165_run64_eq))

def box30129_14_gram165 : Tree 12 := .close 92 0x6541612064b560b26582b562b052605250b1b265b165b194b28486b26582b482b562b0626152605250424251405161ba42b86198a6b596b581b5ba85a685b185b265b194b284215486b296826582b482b5628152984261425042425164b842b8b265b284215486b26582b562425142b8b265b284215486b2a6826582b562425142b8b265b284215486b2658242b8b26586b26582b5622194b28486b242b8b28442512194425121ba42b886b5b2a5ba85b485a285b1859854
private theorem box30129_14_gram165_checked : box30129_14_gram165.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram164_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram165_run (by decide +kernel)

private def box30129_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram164_right.bind (run row30129Orientation.signs 32 0x6541612064b521b560b26582b482b562b152b052605250b1b284b184b562b062b1528152b052605250424251405164b842b886b5b26581a4b28421546582b5625042425142b886b5b265b28421546582b56242b886b5b284b45142b8b185b265219465828152425186b521946582425142b886b5b2652194658242b886b5a485b28565828652))).map Grid.toRows)
private def box30129_14_gram166_run0 : Option (Grid 12) := box30129_14_gram166_run0Rows.map Grid.ofRows
private theorem box30129_14_gram166_run0_eq : (box30129_14_gram164_right.bind (run row30129Orientation.signs 32 0x6541612064b521b560b26582b482b562b152b052605250b1b284b184b562b062b1528152b052605250424251405164b842b886b5b26581a4b28421546582b5625042425142b886b5b265b28421546582b56242b886b5b284b45142b8b185b265219465828152425186b521946582425142b886b5b2652194658242b886b5a485b28565828652)) = box30129_14_gram166_run0 := by decide +kernel

private def box30129_14_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram166_run0.bind (run row30129Orientation.signs 32 0x6541612064b521b560b26582b482b562b152b052605250b1b284b184b562b062b1528152b052605250424251405164b842b886b5b26581a4b28421546582b5625042425142b8))).map Grid.toRows)
private def box30129_14_gram166_run32 : Option (Grid 12) := box30129_14_gram166_run32Rows.map Grid.ofRows
private theorem box30129_14_gram166_run32_eq : (box30129_14_gram166_run0.bind (run row30129Orientation.signs 32 0x6541612064b521b560b26582b482b562b152b052605250b1b284b184b562b062b1528152b052605250424251405164b842b886b5b26581a4b28421546582b5625042425142b8)) = box30129_14_gram166_run32 := by decide +kernel

private def box30129_14_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram166_run32.bind (run row30129Orientation.signs 3 0x6541612064b5))).map Grid.toRows)
private def box30129_14_gram166_run64 : Option (Grid 12) := box30129_14_gram166_run64Rows.map Grid.ofRows
private theorem box30129_14_gram166_run64_eq : (box30129_14_gram166_run32.bind (run row30129Orientation.signs 3 0x6541612064b5)) = box30129_14_gram166_run64 := by decide +kernel

private theorem box30129_14_gram166_run : box30129_14_gram164_right.bind (run row30129Orientation.signs 67 0x6541612064b521b560b26582b482b562b152b052605250b1b284b184b562b062b1528152b052605250424251405164b842b886b5b26581a4b28421546582b5625042425142b886b5b265b28421546582b56242b886b5b284b45142b8b185b265219465828152425186b521946582425142b886b5b2652194658242b886b5a485b28565828652) = box30129_14_gram166_run64 :=
  run_from_eq row30129Orientation.signs 32 35 0x6541612064b521b560b26582b482b562b152b052605250b1b284b184b562b062b1528152b052605250424251405164b842b886b5b26581a4b28421546582b5625042425142b886b5b265b28421546582b56242b886b5b284b45142b8b185b265219465828152425186b521946582425142b886b5b2652194658242b886b5a485b28565828652 box30129_14_gram166_run0_eq (run_from_eq row30129Orientation.signs 32 3 0x6541612064b521b560b26582b482b562b152b052605250b1b284b184b562b062b1528152b052605250424251405164b842b886b5b26581a4b28421546582b5625042425142b8 box30129_14_gram166_run32_eq (box30129_14_gram166_run64_eq))

def box30129_14_gram166 : Tree 12 := .close 67 0x6541612064b521b560b26582b482b562b152b052605250b1b284b184b562b062b1528152b052605250424251405164b842b886b5b26581a4b28421546582b5625042425142b886b5b265b28421546582b56242b886b5b284b45142b8b185b265219465828152425186b521946582425142b886b5b2652194658242b886b5a485b28565828652
private theorem box30129_14_gram166_checked : box30129_14_gram166.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram164_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram166_run (by decide +kernel)

def box30129_14_gram164 : Tree 12 := .split 1 0x4251 5 8 (-57961003630782) box30129_14_gram165 box30129_14_gram166
private theorem box30129_14_gram164_checked : box30129_14_gram164.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram154_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram164_run box30129_14_gram164_left_eq box30129_14_gram164_right_eq box30129_14_gram165_checked box30129_14_gram166_checked

def box30129_14_gram154 : Tree 12 := .split 2 0xb1949154 2 8 (-107175707698617) box30129_14_gram155 box30129_14_gram164
private theorem box30129_14_gram154_checked : box30129_14_gram154.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram153_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram154_run box30129_14_gram154_left_eq box30129_14_gram154_right_eq box30129_14_gram155_checked box30129_14_gram164_checked

private def box30129_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram153_right.bind (run row30129Orientation.signs 7 0x2195b48575a481a471a49154a451))).map Grid.toRows)
private def box30129_14_gram167_run0 : Option (Grid 12) := box30129_14_gram167_run0Rows.map Grid.ofRows
private theorem box30129_14_gram167_run0_eq : (box30129_14_gram153_right.bind (run row30129Orientation.signs 7 0x2195b48575a481a471a49154a451)) = box30129_14_gram167_run0 := by decide +kernel

private theorem box30129_14_gram167_run : box30129_14_gram153_right.bind (run row30129Orientation.signs 7 0x2195b48575a481a471a49154a451) = box30129_14_gram167_run0 :=
  box30129_14_gram167_run0_eq

private def box30129_14_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram167_run0 0 0 2 8 (-107175707698617) false).map Grid.toRows)
private def box30129_14_gram167_left : Option (Grid 12) := box30129_14_gram167_leftRows.map Grid.ofRows
private theorem box30129_14_gram167_left_eq : splitChild? row30129Orientation.signs box30129_14_gram167_run0 0 0 2 8 (-107175707698617) false = box30129_14_gram167_left := by decide +kernel

private def box30129_14_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram167_run0 0 0 2 8 (-107175707698617) true).map Grid.toRows)
private def box30129_14_gram167_right : Option (Grid 12) := box30129_14_gram167_rightRows.map Grid.ofRows
private theorem box30129_14_gram167_right_eq : splitChild? row30129Orientation.signs box30129_14_gram167_run0 0 0 2 8 (-107175707698617) true = box30129_14_gram167_right := by decide +kernel

private theorem box30129_14_gram168_run : box30129_14_gram167_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram167_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram167_left

private def box30129_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram167_left 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram168_left : Option (Grid 12) := box30129_14_gram168_leftRows.map Grid.ofRows
private theorem box30129_14_gram168_left_eq : splitChild? row30129Orientation.signs box30129_14_gram167_left 0 0 5 8 (-57961003630782) false = box30129_14_gram168_left := by decide +kernel

private def box30129_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram167_left 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram168_right : Option (Grid 12) := box30129_14_gram168_rightRows.map Grid.ofRows
private theorem box30129_14_gram168_right_eq : splitChild? row30129Orientation.signs box30129_14_gram167_left 0 0 5 8 (-57961003630782) true = box30129_14_gram168_right := by decide +kernel

private def box30129_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram168_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram169_run0 : Option (Grid 12) := box30129_14_gram169_run0Rows.map Grid.ofRows
private theorem box30129_14_gram169_run0_eq : (box30129_14_gram168_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram169_run0 := by decide +kernel

private theorem box30129_14_gram169_run : box30129_14_gram168_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram169_run0 :=
  box30129_14_gram169_run0_eq

def box30129_14_gram169 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram169_checked : box30129_14_gram169.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram168_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram169_run (by decide +kernel)

private def box30129_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram168_right.bind (run row30129Orientation.signs 32 0x64b842b886b56085b265217465825082806286528052504142b886b56085b265805240515041658250828062865286b5608565828062865280524051504186b5608565824051504186b5658286b572a5b285a2856582806286528052))).map Grid.toRows)
private def box30129_14_gram170_run0 : Option (Grid 12) := box30129_14_gram170_run0Rows.map Grid.ofRows
private theorem box30129_14_gram170_run0_eq : (box30129_14_gram168_right.bind (run row30129Orientation.signs 32 0x64b842b886b56085b265217465825082806286528052504142b886b56085b265805240515041658250828062865286b5608565828062865280524051504186b5608565824051504186b5658286b572a5b285a2856582806286528052)) = box30129_14_gram170_run0 := by decide +kernel

private def box30129_14_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram170_run0.bind (run row30129Orientation.signs 14 0x64b842b886b56085b265217465825082806286528052504142b886b5))).map Grid.toRows)
private def box30129_14_gram170_run32 : Option (Grid 12) := box30129_14_gram170_run32Rows.map Grid.ofRows
private theorem box30129_14_gram170_run32_eq : (box30129_14_gram170_run0.bind (run row30129Orientation.signs 14 0x64b842b886b56085b265217465825082806286528052504142b886b5)) = box30129_14_gram170_run32 := by decide +kernel

private theorem box30129_14_gram170_run : box30129_14_gram168_right.bind (run row30129Orientation.signs 46 0x64b842b886b56085b265217465825082806286528052504142b886b56085b265805240515041658250828062865286b5608565828062865280524051504186b5608565824051504186b5658286b572a5b285a2856582806286528052) = box30129_14_gram170_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0x64b842b886b56085b265217465825082806286528052504142b886b56085b265805240515041658250828062865286b5608565828062865280524051504186b5608565824051504186b5658286b572a5b285a2856582806286528052 box30129_14_gram170_run0_eq (box30129_14_gram170_run32_eq)

private def box30129_14_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram170_run32 0 0 4 5 (180648980505358) false).map Grid.toRows)
private def box30129_14_gram170_left : Option (Grid 12) := box30129_14_gram170_leftRows.map Grid.ofRows
private theorem box30129_14_gram170_left_eq : splitChild? row30129Orientation.signs box30129_14_gram170_run32 0 0 4 5 (180648980505358) false = box30129_14_gram170_left := by decide +kernel

private def box30129_14_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram170_run32 0 0 4 5 (180648980505358) true).map Grid.toRows)
private def box30129_14_gram170_right : Option (Grid 12) := box30129_14_gram170_rightRows.map Grid.ofRows
private theorem box30129_14_gram170_right_eq : splitChild? row30129Orientation.signs box30129_14_gram170_run32 0 0 4 5 (180648980505358) true = box30129_14_gram170_right := by decide +kernel

private def box30129_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram170_left.bind (run row30129Orientation.signs 32 0x5420421040b850b6b06580652194b08465825082b0628062406280526042425140515041642064b842b886b5b265219491546582508280624062865242514051))).map Grid.toRows)
private def box30129_14_gram171_run0 : Option (Grid 12) := box30129_14_gram171_run0Rows.map Grid.ofRows
private theorem box30129_14_gram171_run0_eq : (box30129_14_gram170_left.bind (run row30129Orientation.signs 32 0x5420421040b850b6b06580652194b08465825082b0628062406280526042425140515041642064b842b886b5b265219491546582508280624062865242514051)) = box30129_14_gram171_run0 := by decide +kernel

private theorem box30129_14_gram171_run : box30129_14_gram170_left.bind (run row30129Orientation.signs 32 0x5420421040b850b6b06580652194b08465825082b0628062406280526042425140515041642064b842b886b5b265219491546582508280624062865242514051) = box30129_14_gram171_run0 :=
  box30129_14_gram171_run0_eq

def box30129_14_gram171 : Tree 12 := .close 32 0x5420421040b850b6b06580652194b08465825082b0628062406280526042425140515041642064b842b886b5b265219491546582508280624062865242514051
private theorem box30129_14_gram171_checked : box30129_14_gram171.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram170_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram171_run (by decide +kernel)

private def box30129_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram170_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram172_run0 : Option (Grid 12) := box30129_14_gram172_run0Rows.map Grid.ofRows
private theorem box30129_14_gram172_run0_eq : (box30129_14_gram170_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram172_run0 := by decide +kernel

private theorem box30129_14_gram172_run : box30129_14_gram170_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram172_run0 :=
  box30129_14_gram172_run0_eq

def box30129_14_gram172 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram172_checked : box30129_14_gram172.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram170_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram172_run (by decide +kernel)

def box30129_14_gram170 : Tree 12 := .split 46 0x64b842b886b56085b265217465825082806286528052504142b886b56085b265805240515041658250828062865286b5608565828062865280524051504186b5608565824051504186b5658286b572a5b285a2856582806286528052 4 5 (180648980505358) box30129_14_gram171 box30129_14_gram172
private theorem box30129_14_gram170_checked : box30129_14_gram170.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram168_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram170_run box30129_14_gram170_left_eq box30129_14_gram170_right_eq box30129_14_gram171_checked box30129_14_gram172_checked

def box30129_14_gram168 : Tree 12 := .split 0 0x0 5 8 (-57961003630782) box30129_14_gram169 box30129_14_gram170
private theorem box30129_14_gram168_checked : box30129_14_gram168.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram167_left = true :=
  Tree.checkToFrom_split_eq box30129_14_gram168_run box30129_14_gram168_left_eq box30129_14_gram168_right_eq box30129_14_gram169_checked box30129_14_gram170_checked

private theorem box30129_14_gram173_run : box30129_14_gram167_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram167_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram167_right

private def box30129_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram167_right 0 0 5 8 (-57961003630782) false).map Grid.toRows)
private def box30129_14_gram173_left : Option (Grid 12) := box30129_14_gram173_leftRows.map Grid.ofRows
private theorem box30129_14_gram173_left_eq : splitChild? row30129Orientation.signs box30129_14_gram167_right 0 0 5 8 (-57961003630782) false = box30129_14_gram173_left := by decide +kernel

private def box30129_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram167_right 0 0 5 8 (-57961003630782) true).map Grid.toRows)
private def box30129_14_gram173_right : Option (Grid 12) := box30129_14_gram173_rightRows.map Grid.ofRows
private theorem box30129_14_gram173_right_eq : splitChild? row30129Orientation.signs box30129_14_gram167_right 0 0 5 8 (-57961003630782) true = box30129_14_gram173_right := by decide +kernel

private def box30129_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram173_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram174_run0 : Option (Grid 12) := box30129_14_gram174_run0Rows.map Grid.ofRows
private theorem box30129_14_gram174_run0_eq : (box30129_14_gram173_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram174_run0 := by decide +kernel

private theorem box30129_14_gram174_run : box30129_14_gram173_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram174_run0 :=
  box30129_14_gram174_run0_eq

def box30129_14_gram174 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram174_checked : box30129_14_gram174.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram173_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram174_run (by decide +kernel)

private def box30129_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram173_right.bind (run row30129Orientation.signs 21 0x86b521746582425142b886b5b26521746582425186b5658286b5658286b572a5ba85a285428565828652))).map Grid.toRows)
private def box30129_14_gram175_run0 : Option (Grid 12) := box30129_14_gram175_run0Rows.map Grid.ofRows
private theorem box30129_14_gram175_run0_eq : (box30129_14_gram173_right.bind (run row30129Orientation.signs 21 0x86b521746582425142b886b5b26521746582425186b5658286b5658286b572a5ba85a285428565828652)) = box30129_14_gram175_run0 := by decide +kernel

private theorem box30129_14_gram175_run : box30129_14_gram173_right.bind (run row30129Orientation.signs 21 0x86b521746582425142b886b5b26521746582425186b5658286b5658286b572a5ba85a285428565828652) = box30129_14_gram175_run0 :=
  box30129_14_gram175_run0_eq

private def box30129_14_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram175_run0 0 0 4 5 (180648980505358) false).map Grid.toRows)
private def box30129_14_gram175_left : Option (Grid 12) := box30129_14_gram175_leftRows.map Grid.ofRows
private theorem box30129_14_gram175_left_eq : splitChild? row30129Orientation.signs box30129_14_gram175_run0 0 0 4 5 (180648980505358) false = box30129_14_gram175_left := by decide +kernel

private def box30129_14_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram175_run0 0 0 4 5 (180648980505358) true).map Grid.toRows)
private def box30129_14_gram175_right : Option (Grid 12) := box30129_14_gram175_rightRows.map Grid.ofRows
private theorem box30129_14_gram175_right_eq : splitChild? row30129Orientation.signs box30129_14_gram175_run0 0 0 4 5 (180648980505358) true = box30129_14_gram175_right := by decide +kernel

private def box30129_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram175_left.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b1206120b08561548052604250b16451425140512150612064b842b886b56085b0546582b0628052605250b1405186b5b185b0a4b284b0846582b062806281526052a042504242514051504142b886b52185b26581a4b284a2546582a0528052504242514051504142b886b5a4852185b265b19421949154658281524251))).map Grid.toRows)
private def box30129_14_gram176_run0 : Option (Grid 12) := box30129_14_gram176_run0Rows.map Grid.ofRows
private theorem box30129_14_gram176_run0_eq : (box30129_14_gram175_left.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b1206120b08561548052604250b16451425140512150612064b842b886b56085b0546582b0628052605250b1405186b5b185b0a4b284b0846582b062806281526052a042504242514051504142b886b52185b26581a4b284a2546582a0528052504242514051504142b886b5a4852185b265b19421949154658281524251)) = box30129_14_gram176_run0 := by decide +kernel

private def box30129_14_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram176_run0.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b1206120b08561548052604250b16451425140512150612064b842b886b56085b0546582b0628052605250b1405186b5b185b0a4b284b0846582b0628062))).map Grid.toRows)
private def box30129_14_gram176_run32 : Option (Grid 12) := box30129_14_gram176_run32Rows.map Grid.ofRows
private theorem box30129_14_gram176_run32_eq : (box30129_14_gram176_run0.bind (run row30129Orientation.signs 32 0x81b661b5b16586546154658286b16451b1206120b08561548052604250b16451425140512150612064b842b886b56085b0546582b0628052605250b1405186b5b185b0a4b284b0846582b0628062)) = box30129_14_gram176_run32 := by decide +kernel

private def box30129_14_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram176_run32.bind (run row30129Orientation.signs 7 0x81b661b5b16586546154658286b1))).map Grid.toRows)
private def box30129_14_gram176_run64 : Option (Grid 12) := box30129_14_gram176_run64Rows.map Grid.ofRows
private theorem box30129_14_gram176_run64_eq : (box30129_14_gram176_run32.bind (run row30129Orientation.signs 7 0x81b661b5b16586546154658286b1)) = box30129_14_gram176_run64 := by decide +kernel

private theorem box30129_14_gram176_run : box30129_14_gram175_left.bind (run row30129Orientation.signs 71 0x81b661b5b16586546154658286b16451b1206120b08561548052604250b16451425140512150612064b842b886b56085b0546582b0628052605250b1405186b5b185b0a4b284b0846582b062806281526052a042504242514051504142b886b52185b26581a4b284a2546582a0528052504242514051504142b886b5a4852185b265b19421949154658281524251) = box30129_14_gram176_run64 :=
  run_from_eq row30129Orientation.signs 32 39 0x81b661b5b16586546154658286b16451b1206120b08561548052604250b16451425140512150612064b842b886b56085b0546582b0628052605250b1405186b5b185b0a4b284b0846582b062806281526052a042504242514051504142b886b52185b26581a4b284a2546582a0528052504242514051504142b886b5a4852185b265b19421949154658281524251 box30129_14_gram176_run0_eq (run_from_eq row30129Orientation.signs 32 7 0x81b661b5b16586546154658286b16451b1206120b08561548052604250b16451425140512150612064b842b886b56085b0546582b0628052605250b1405186b5b185b0a4b284b0846582b0628062 box30129_14_gram176_run32_eq (box30129_14_gram176_run64_eq))

def box30129_14_gram176 : Tree 12 := .close 71 0x81b661b5b16586546154658286b16451b1206120b08561548052604250b16451425140512150612064b842b886b56085b0546582b0628052605250b1405186b5b185b0a4b284b0846582b062806281526052a042504242514051504142b886b52185b26581a4b284a2546582a0528052504242514051504142b886b5a4852185b265b19421949154658281524251
private theorem box30129_14_gram176_checked : box30129_14_gram176.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram175_left = true :=
  Tree.checkToFrom_close_eq box30129_14_gram176_run (by decide +kernel)

private def box30129_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram175_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_14_gram177_run0 : Option (Grid 12) := box30129_14_gram177_run0Rows.map Grid.ofRows
private theorem box30129_14_gram177_run0_eq : (box30129_14_gram175_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_14_gram177_run0 := by decide +kernel

private theorem box30129_14_gram177_run : box30129_14_gram175_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_14_gram177_run0 :=
  box30129_14_gram177_run0_eq

def box30129_14_gram177 : Tree 12 := .close 1 0x8054
private theorem box30129_14_gram177_checked : box30129_14_gram177.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram175_right = true :=
  Tree.checkToFrom_close_eq box30129_14_gram177_run (by decide +kernel)

def box30129_14_gram175 : Tree 12 := .split 21 0x86b521746582425142b886b5b26521746582425186b5658286b5658286b572a5ba85a285428565828652 4 5 (180648980505358) box30129_14_gram176 box30129_14_gram177
private theorem box30129_14_gram175_checked : box30129_14_gram175.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram173_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram175_run box30129_14_gram175_left_eq box30129_14_gram175_right_eq box30129_14_gram176_checked box30129_14_gram177_checked

def box30129_14_gram173 : Tree 12 := .split 0 0x0 5 8 (-57961003630782) box30129_14_gram174 box30129_14_gram175
private theorem box30129_14_gram173_checked : box30129_14_gram173.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram167_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram173_run box30129_14_gram173_left_eq box30129_14_gram173_right_eq box30129_14_gram174_checked box30129_14_gram175_checked

def box30129_14_gram167 : Tree 12 := .split 7 0x2195b48575a481a471a49154a451 2 8 (-107175707698617) box30129_14_gram168 box30129_14_gram173
private theorem box30129_14_gram167_checked : box30129_14_gram167.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram153_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram167_run box30129_14_gram167_left_eq box30129_14_gram167_right_eq box30129_14_gram168_checked box30129_14_gram173_checked

def box30129_14_gram153 : Tree 12 := .split 0 0x0 4 5 (159515914551832) box30129_14_gram154 box30129_14_gram167
private theorem box30129_14_gram153_checked : box30129_14_gram153.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram151_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram153_run box30129_14_gram153_left_eq box30129_14_gram153_right_eq box30129_14_gram154_checked box30129_14_gram167_checked

def box30129_14_gram151 : Tree 12 := .split 0 0x0 5 8 (-87143645002853) box30129_14_gram152 box30129_14_gram153
private theorem box30129_14_gram151_checked : box30129_14_gram151.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram123_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram151_run box30129_14_gram151_left_eq box30129_14_gram151_right_eq box30129_14_gram152_checked box30129_14_gram153_checked

def box30129_14_gram123 : Tree 12 := .split 2 0xb4855041 2 8 (-141226945713247) box30129_14_gram124 box30129_14_gram151
theorem box30129_14_gram123_checked : box30129_14_gram123.checkToFrom row30129Orientation.signs (fun _ => false) box30129_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_14_gram123_run box30129_14_gram123_left_eq box30129_14_gram123_right_eq box30129_14_gram124_checked box30129_14_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
