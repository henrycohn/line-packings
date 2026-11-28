module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram525_run : box27686_9_gram524_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram524_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram524_left

private def box27686_9_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram524_left 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram525_left : Option (Grid 12) := box27686_9_gram525_leftRows.map Grid.ofRows
private theorem box27686_9_gram525_left_eq : splitChild? row27686Orientation.signs box27686_9_gram524_left 0 0 1 10 (65241769148657) false = box27686_9_gram525_left := by decide +kernel

private def box27686_9_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram524_left 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram525_right : Option (Grid 12) := box27686_9_gram525_rightRows.map Grid.ofRows
private theorem box27686_9_gram525_right_eq : splitChild? row27686Orientation.signs box27686_9_gram524_left 0 0 1 10 (65241769148657) true = box27686_9_gram525_right := by decide +kernel

private theorem box27686_9_gram526_run : box27686_9_gram525_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram525_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram525_left

private def box27686_9_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram525_left 0 0 3 7 (85280263787593) false).map Grid.toRows)
private def box27686_9_gram526_left : Option (Grid 12) := box27686_9_gram526_leftRows.map Grid.ofRows
private theorem box27686_9_gram526_left_eq : splitChild? row27686Orientation.signs box27686_9_gram525_left 0 0 3 7 (85280263787593) false = box27686_9_gram526_left := by decide +kernel

private def box27686_9_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram525_left 0 0 3 7 (85280263787593) true).map Grid.toRows)
private def box27686_9_gram526_right : Option (Grid 12) := box27686_9_gram526_rightRows.map Grid.ofRows
private theorem box27686_9_gram526_right_eq : splitChild? row27686Orientation.signs box27686_9_gram525_left 0 0 3 7 (85280263787593) true = box27686_9_gram526_right := by decide +kernel

private theorem box27686_9_gram527_run : box27686_9_gram526_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram526_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram526_left

private def box27686_9_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram526_left 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram527_left : Option (Grid 12) := box27686_9_gram527_leftRows.map Grid.ofRows
private theorem box27686_9_gram527_left_eq : splitChild? row27686Orientation.signs box27686_9_gram526_left 0 0 1 7 (-88640651402745) false = box27686_9_gram527_left := by decide +kernel

private def box27686_9_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram526_left 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram527_right : Option (Grid 12) := box27686_9_gram527_rightRows.map Grid.ofRows
private theorem box27686_9_gram527_right_eq : splitChild? row27686Orientation.signs box27686_9_gram526_left 0 0 1 7 (-88640651402745) true = box27686_9_gram527_right := by decide +kernel

private def box27686_9_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram527_left.bind (run row27686Orientation.signs 4 0x3210213032717031))).map Grid.toRows)
private def box27686_9_gram528_run0 : Option (Grid 12) := box27686_9_gram528_run0Rows.map Grid.ofRows
private theorem box27686_9_gram528_run0_eq : (box27686_9_gram527_left.bind (run row27686Orientation.signs 4 0x3210213032717031)) = box27686_9_gram528_run0 := by decide +kernel

private theorem box27686_9_gram528_run : box27686_9_gram527_left.bind (run row27686Orientation.signs 4 0x3210213032717031) = box27686_9_gram528_run0 :=
  box27686_9_gram528_run0_eq

private def box27686_9_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram528_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram528_left : Option (Grid 12) := box27686_9_gram528_leftRows.map Grid.ofRows
private theorem box27686_9_gram528_left_eq : splitChild? row27686Orientation.signs box27686_9_gram528_run0 0 0 1 10 (41842886894570) false = box27686_9_gram528_left := by decide +kernel

private def box27686_9_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram528_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram528_right : Option (Grid 12) := box27686_9_gram528_rightRows.map Grid.ofRows
private theorem box27686_9_gram528_right_eq : splitChild? row27686Orientation.signs box27686_9_gram528_run0 0 0 1 10 (41842886894570) true = box27686_9_gram528_right := by decide +kernel

private def box27686_9_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram528_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_9_gram529_run0 : Option (Grid 12) := box27686_9_gram529_run0Rows.map Grid.ofRows
private theorem box27686_9_gram529_run0_eq : (box27686_9_gram528_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_9_gram529_run0 := by decide +kernel

private theorem box27686_9_gram529_run : box27686_9_gram528_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_9_gram529_run0 :=
  box27686_9_gram529_run0_eq

def box27686_9_gram529 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_9_gram529_checked : box27686_9_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram529_run (by decide +kernel)

private def box27686_9_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram528_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_9_gram530_run0 : Option (Grid 12) := box27686_9_gram530_run0Rows.map Grid.ofRows
private theorem box27686_9_gram530_run0_eq : (box27686_9_gram528_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_9_gram530_run0 := by decide +kernel

private theorem box27686_9_gram530_run : box27686_9_gram528_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_9_gram530_run0 :=
  box27686_9_gram530_run0_eq

private def box27686_9_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram530_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram530_left : Option (Grid 12) := box27686_9_gram530_leftRows.map Grid.ofRows
private theorem box27686_9_gram530_left_eq : splitChild? row27686Orientation.signs box27686_9_gram530_run0 0 0 3 7 (73244783899034) false = box27686_9_gram530_left := by decide +kernel

private def box27686_9_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram530_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram530_right : Option (Grid 12) := box27686_9_gram530_rightRows.map Grid.ofRows
private theorem box27686_9_gram530_right_eq : splitChild? row27686Orientation.signs box27686_9_gram530_run0 0 0 3 7 (73244783899034) true = box27686_9_gram530_right := by decide +kernel

private theorem box27686_9_gram531_run : box27686_9_gram530_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram530_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram530_left

private def box27686_9_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram530_left 0 0 1 10 (53542328021613) false).map Grid.toRows)
private def box27686_9_gram531_left : Option (Grid 12) := box27686_9_gram531_leftRows.map Grid.ofRows
private theorem box27686_9_gram531_left_eq : splitChild? row27686Orientation.signs box27686_9_gram530_left 0 0 1 10 (53542328021613) false = box27686_9_gram531_left := by decide +kernel

private def box27686_9_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram530_left 0 0 1 10 (53542328021613) true).map Grid.toRows)
private def box27686_9_gram531_right : Option (Grid 12) := box27686_9_gram531_rightRows.map Grid.ofRows
private theorem box27686_9_gram531_right_eq : splitChild? row27686Orientation.signs box27686_9_gram530_left 0 0 1 10 (53542328021613) true = box27686_9_gram531_right := by decide +kernel

private def box27686_9_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram531_left.bind (run row27686Orientation.signs 5 0x8490983084a7807387a1))).map Grid.toRows)
private def box27686_9_gram532_run0 : Option (Grid 12) := box27686_9_gram532_run0Rows.map Grid.ofRows
private theorem box27686_9_gram532_run0_eq : (box27686_9_gram531_left.bind (run row27686Orientation.signs 5 0x8490983084a7807387a1)) = box27686_9_gram532_run0 := by decide +kernel

private theorem box27686_9_gram532_run : box27686_9_gram531_left.bind (run row27686Orientation.signs 5 0x8490983084a7807387a1) = box27686_9_gram532_run0 :=
  box27686_9_gram532_run0_eq

def box27686_9_gram532 : Tree 12 := .close 5 0x8490983084a7807387a1
private theorem box27686_9_gram532_checked : box27686_9_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram531_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram532_run (by decide +kernel)

private def box27686_9_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram531_right.bind (run row27686Orientation.signs 6 0x8490983084a79083807387a1))).map Grid.toRows)
private def box27686_9_gram533_run0 : Option (Grid 12) := box27686_9_gram533_run0Rows.map Grid.ofRows
private theorem box27686_9_gram533_run0_eq : (box27686_9_gram531_right.bind (run row27686Orientation.signs 6 0x8490983084a79083807387a1)) = box27686_9_gram533_run0 := by decide +kernel

private theorem box27686_9_gram533_run : box27686_9_gram531_right.bind (run row27686Orientation.signs 6 0x8490983084a79083807387a1) = box27686_9_gram533_run0 :=
  box27686_9_gram533_run0_eq

def box27686_9_gram533 : Tree 12 := .close 6 0x8490983084a79083807387a1
private theorem box27686_9_gram533_checked : box27686_9_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram531_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram533_run (by decide +kernel)

def box27686_9_gram531 : Tree 12 := .split 0 0x0 1 10 (53542328021613) box27686_9_gram532 box27686_9_gram533
private theorem box27686_9_gram531_checked : box27686_9_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram530_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram531_run box27686_9_gram531_left_eq box27686_9_gram531_right_eq box27686_9_gram532_checked box27686_9_gram533_checked

private def box27686_9_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram530_right.bind (run row27686Orientation.signs 24 0x847287a184a18490983081a78493807387a282a142a1a2719830823021303210a2738273217380734371327187317031))).map Grid.toRows)
private def box27686_9_gram534_run0 : Option (Grid 12) := box27686_9_gram534_run0Rows.map Grid.ofRows
private theorem box27686_9_gram534_run0_eq : (box27686_9_gram530_right.bind (run row27686Orientation.signs 24 0x847287a184a18490983081a78493807387a282a142a1a2719830823021303210a2738273217380734371327187317031)) = box27686_9_gram534_run0 := by decide +kernel

private theorem box27686_9_gram534_run : box27686_9_gram530_right.bind (run row27686Orientation.signs 24 0x847287a184a18490983081a78493807387a282a142a1a2719830823021303210a2738273217380734371327187317031) = box27686_9_gram534_run0 :=
  box27686_9_gram534_run0_eq

def box27686_9_gram534 : Tree 12 := .close 24 0x847287a184a18490983081a78493807387a282a142a1a2719830823021303210a2738273217380734371327187317031
private theorem box27686_9_gram534_checked : box27686_9_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram530_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram534_run (by decide +kernel)

def box27686_9_gram530 : Tree 12 := .split 1 0xa471 3 7 (73244783899034) box27686_9_gram531 box27686_9_gram534
private theorem box27686_9_gram530_checked : box27686_9_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram528_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram530_run box27686_9_gram530_left_eq box27686_9_gram530_right_eq box27686_9_gram531_checked box27686_9_gram534_checked

def box27686_9_gram528 : Tree 12 := .split 4 0x3210213032717031 1 10 (41842886894570) box27686_9_gram529 box27686_9_gram530
private theorem box27686_9_gram528_checked : box27686_9_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram527_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram528_run box27686_9_gram528_left_eq box27686_9_gram528_right_eq box27686_9_gram529_checked box27686_9_gram530_checked

private def box27686_9_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram527_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_9_gram535_run0 : Option (Grid 12) := box27686_9_gram535_run0Rows.map Grid.ofRows
private theorem box27686_9_gram535_run0_eq : (box27686_9_gram527_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_9_gram535_run0 := by decide +kernel

private theorem box27686_9_gram535_run : box27686_9_gram527_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_9_gram535_run0 :=
  box27686_9_gram535_run0_eq

def box27686_9_gram535 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_9_gram535_checked : box27686_9_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram527_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram535_run (by decide +kernel)

def box27686_9_gram527 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram528 box27686_9_gram535
private theorem box27686_9_gram527_checked : box27686_9_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram527_run box27686_9_gram527_left_eq box27686_9_gram527_right_eq box27686_9_gram528_checked box27686_9_gram535_checked

private theorem box27686_9_gram536_run : box27686_9_gram526_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram526_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram526_right

private def box27686_9_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram526_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram536_left : Option (Grid 12) := box27686_9_gram536_leftRows.map Grid.ofRows
private theorem box27686_9_gram536_left_eq : splitChild? row27686Orientation.signs box27686_9_gram526_right 0 0 1 7 (-88640651402745) false = box27686_9_gram536_left := by decide +kernel

private def box27686_9_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram526_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram536_right : Option (Grid 12) := box27686_9_gram536_rightRows.map Grid.ofRows
private theorem box27686_9_gram536_right_eq : splitChild? row27686Orientation.signs box27686_9_gram526_right 0 0 1 7 (-88640651402745) true = box27686_9_gram536_right := by decide +kernel

private def box27686_9_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram536_left.bind (run row27686Orientation.signs 3 0xa18787a18731))).map Grid.toRows)
private def box27686_9_gram537_run0 : Option (Grid 12) := box27686_9_gram537_run0Rows.map Grid.ofRows
private theorem box27686_9_gram537_run0_eq : (box27686_9_gram536_left.bind (run row27686Orientation.signs 3 0xa18787a18731)) = box27686_9_gram537_run0 := by decide +kernel

private theorem box27686_9_gram537_run : box27686_9_gram536_left.bind (run row27686Orientation.signs 3 0xa18787a18731) = box27686_9_gram537_run0 :=
  box27686_9_gram537_run0_eq

def box27686_9_gram537 : Tree 12 := .close 3 0xa18787a18731
private theorem box27686_9_gram537_checked : box27686_9_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram536_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram537_run (by decide +kernel)

private def box27686_9_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram536_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371))).map Grid.toRows)
private def box27686_9_gram538_run0 : Option (Grid 12) := box27686_9_gram538_run0Rows.map Grid.ofRows
private theorem box27686_9_gram538_run0_eq : (box27686_9_gram536_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371)) = box27686_9_gram538_run0 := by decide +kernel

private theorem box27686_9_gram538_run : box27686_9_gram536_right.bind (run row27686Orientation.signs 10 0x87418490984084a784938173807387a1a4714371) = box27686_9_gram538_run0 :=
  box27686_9_gram538_run0_eq

def box27686_9_gram538 : Tree 12 := .close 10 0x87418490984084a784938173807387a1a4714371
private theorem box27686_9_gram538_checked : box27686_9_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram536_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram538_run (by decide +kernel)

def box27686_9_gram536 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram537 box27686_9_gram538
private theorem box27686_9_gram536_checked : box27686_9_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram536_run box27686_9_gram536_left_eq box27686_9_gram536_right_eq box27686_9_gram537_checked box27686_9_gram538_checked

def box27686_9_gram526 : Tree 12 := .split 0 0x0 3 7 (85280263787593) box27686_9_gram527 box27686_9_gram536
private theorem box27686_9_gram526_checked : box27686_9_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram525_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram526_run box27686_9_gram526_left_eq box27686_9_gram526_right_eq box27686_9_gram527_checked box27686_9_gram536_checked

private theorem box27686_9_gram539_run : box27686_9_gram525_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram525_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram525_right

private def box27686_9_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram525_right 0 0 3 7 (85280263787593) false).map Grid.toRows)
private def box27686_9_gram539_left : Option (Grid 12) := box27686_9_gram539_leftRows.map Grid.ofRows
private theorem box27686_9_gram539_left_eq : splitChild? row27686Orientation.signs box27686_9_gram525_right 0 0 3 7 (85280263787593) false = box27686_9_gram539_left := by decide +kernel

private def box27686_9_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram525_right 0 0 3 7 (85280263787593) true).map Grid.toRows)
private def box27686_9_gram539_right : Option (Grid 12) := box27686_9_gram539_rightRows.map Grid.ofRows
private theorem box27686_9_gram539_right_eq : splitChild? row27686Orientation.signs box27686_9_gram525_right 0 0 3 7 (85280263787593) true = box27686_9_gram539_right := by decide +kernel

private theorem box27686_9_gram540_run : box27686_9_gram539_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram539_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram539_left

private def box27686_9_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram539_left 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram540_left : Option (Grid 12) := box27686_9_gram540_leftRows.map Grid.ofRows
private theorem box27686_9_gram540_left_eq : splitChild? row27686Orientation.signs box27686_9_gram539_left 0 0 1 7 (-88640651402745) false = box27686_9_gram540_left := by decide +kernel

private def box27686_9_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram539_left 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram540_right : Option (Grid 12) := box27686_9_gram540_rightRows.map Grid.ofRows
private theorem box27686_9_gram540_right_eq : splitChild? row27686Orientation.signs box27686_9_gram539_left 0 0 1 7 (-88640651402745) true = box27686_9_gram540_right := by decide +kernel

private def box27686_9_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram540_left.bind (run row27686Orientation.signs 3 0x973187317031))).map Grid.toRows)
private def box27686_9_gram541_run0 : Option (Grid 12) := box27686_9_gram541_run0Rows.map Grid.ofRows
private theorem box27686_9_gram541_run0_eq : (box27686_9_gram540_left.bind (run row27686Orientation.signs 3 0x973187317031)) = box27686_9_gram541_run0 := by decide +kernel

private theorem box27686_9_gram541_run : box27686_9_gram540_left.bind (run row27686Orientation.signs 3 0x973187317031) = box27686_9_gram541_run0 :=
  box27686_9_gram541_run0_eq

private def box27686_9_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram541_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram541_left : Option (Grid 12) := box27686_9_gram541_leftRows.map Grid.ofRows
private theorem box27686_9_gram541_left_eq : splitChild? row27686Orientation.signs box27686_9_gram541_run0 0 0 1 10 (88640651402743) false = box27686_9_gram541_left := by decide +kernel

private def box27686_9_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram541_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram541_right : Option (Grid 12) := box27686_9_gram541_rightRows.map Grid.ofRows
private theorem box27686_9_gram541_right_eq : splitChild? row27686Orientation.signs box27686_9_gram541_run0 0 0 1 10 (88640651402743) true = box27686_9_gram541_right := by decide +kernel

private def box27686_9_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram541_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051a941507375a154a1a471))).map Grid.toRows)
private def box27686_9_gram542_run0 : Option (Grid 12) := box27686_9_gram542_run0Rows.map Grid.ofRows
private theorem box27686_9_gram542_run0_eq : (box27686_9_gram541_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051a941507375a154a1a471)) = box27686_9_gram542_run0 := by decide +kernel

private theorem box27686_9_gram542_run : box27686_9_gram541_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051a941507375a154a1a471) = box27686_9_gram542_run0 :=
  box27686_9_gram542_run0_eq

private def box27686_9_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram542_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram542_left : Option (Grid 12) := box27686_9_gram542_leftRows.map Grid.ofRows
private theorem box27686_9_gram542_left_eq : splitChild? row27686Orientation.signs box27686_9_gram542_run0 0 0 3 7 (73244783899034) false = box27686_9_gram542_left := by decide +kernel

private def box27686_9_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram542_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram542_right : Option (Grid 12) := box27686_9_gram542_rightRows.map Grid.ofRows
private theorem box27686_9_gram542_right_eq : splitChild? row27686Orientation.signs box27686_9_gram542_run0 0 0 3 7 (73244783899034) true = box27686_9_gram542_right := by decide +kernel

private def box27686_9_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram542_left.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a940984084a787a38493a0738073a3714371))).map Grid.toRows)
private def box27686_9_gram543_run0 : Option (Grid 12) := box27686_9_gram543_run0Rows.map Grid.ofRows
private theorem box27686_9_gram543_run0_eq : (box27686_9_gram542_left.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a940984084a787a38493a0738073a3714371)) = box27686_9_gram543_run0 := by decide +kernel

private theorem box27686_9_gram543_run : box27686_9_gram542_left.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a940984084a787a38493a0738073a3714371) = box27686_9_gram543_run0 :=
  box27686_9_gram543_run0_eq

def box27686_9_gram543 : Tree 12 := .close 13 0x90a8a983807387a1a940984084a787a38493a0738073a3714371
private theorem box27686_9_gram543_checked : box27686_9_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram542_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram543_run (by decide +kernel)

private def box27686_9_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram542_right.bind (run row27686Orientation.signs 17 0x81979187917497837183817387a187a09840974084a78493a0738073437187317031))).map Grid.toRows)
private def box27686_9_gram544_run0 : Option (Grid 12) := box27686_9_gram544_run0Rows.map Grid.ofRows
private theorem box27686_9_gram544_run0_eq : (box27686_9_gram542_right.bind (run row27686Orientation.signs 17 0x81979187917497837183817387a187a09840974084a78493a0738073437187317031)) = box27686_9_gram544_run0 := by decide +kernel

private theorem box27686_9_gram544_run : box27686_9_gram542_right.bind (run row27686Orientation.signs 17 0x81979187917497837183817387a187a09840974084a78493a0738073437187317031) = box27686_9_gram544_run0 :=
  box27686_9_gram544_run0_eq

def box27686_9_gram544 : Tree 12 := .close 17 0x81979187917497837183817387a187a09840974084a78493a0738073437187317031
private theorem box27686_9_gram544_checked : box27686_9_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram542_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram544_run (by decide +kernel)

def box27686_9_gram542 : Tree 12 := .split 10 0xa341403143714351a051a941507375a154a1a471 3 7 (73244783899034) box27686_9_gram543 box27686_9_gram544
private theorem box27686_9_gram542_checked : box27686_9_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram542_run box27686_9_gram542_left_eq box27686_9_gram542_right_eq box27686_9_gram543_checked box27686_9_gram544_checked

private def box27686_9_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram541_right.bind (run row27686Orientation.signs 7 0xa3414351a051507375a154a1a471))).map Grid.toRows)
private def box27686_9_gram545_run0 : Option (Grid 12) := box27686_9_gram545_run0Rows.map Grid.ofRows
private theorem box27686_9_gram545_run0_eq : (box27686_9_gram541_right.bind (run row27686Orientation.signs 7 0xa3414351a051507375a154a1a471)) = box27686_9_gram545_run0 := by decide +kernel

private theorem box27686_9_gram545_run : box27686_9_gram541_right.bind (run row27686Orientation.signs 7 0xa3414351a051507375a154a1a471) = box27686_9_gram545_run0 :=
  box27686_9_gram545_run0_eq

private def box27686_9_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram545_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram545_left : Option (Grid 12) := box27686_9_gram545_leftRows.map Grid.ofRows
private theorem box27686_9_gram545_left_eq : splitChild? row27686Orientation.signs box27686_9_gram545_run0 0 0 3 7 (73244783899034) false = box27686_9_gram545_left := by decide +kernel

private def box27686_9_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram545_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram545_right : Option (Grid 12) := box27686_9_gram545_rightRows.map Grid.ofRows
private theorem box27686_9_gram545_right_eq : splitChild? row27686Orientation.signs box27686_9_gram545_run0 0 0 3 7 (73244783899034) true = box27686_9_gram545_right := by decide +kernel

private def box27686_9_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram545_left.bind (run row27686Orientation.signs 22 0x90749783987387a1874187a084a084909840849380739840974084a787a38493a0738073a341403143717031))).map Grid.toRows)
private def box27686_9_gram546_run0 : Option (Grid 12) := box27686_9_gram546_run0Rows.map Grid.ofRows
private theorem box27686_9_gram546_run0_eq : (box27686_9_gram545_left.bind (run row27686Orientation.signs 22 0x90749783987387a1874187a084a084909840849380739840974084a787a38493a0738073a341403143717031)) = box27686_9_gram546_run0 := by decide +kernel

private theorem box27686_9_gram546_run : box27686_9_gram545_left.bind (run row27686Orientation.signs 22 0x90749783987387a1874187a084a084909840849380739840974084a787a38493a0738073a341403143717031) = box27686_9_gram546_run0 :=
  box27686_9_gram546_run0_eq

def box27686_9_gram546 : Tree 12 := .close 22 0x90749783987387a1874187a084a084909840849380739840974084a787a38493a0738073a341403143717031
private theorem box27686_9_gram546_checked : box27686_9_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram546_run (by decide +kernel)

private def box27686_9_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram545_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_9_gram547_run0 : Option (Grid 12) := box27686_9_gram547_run0Rows.map Grid.ofRows
private theorem box27686_9_gram547_run0_eq : (box27686_9_gram545_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031)) = box27686_9_gram547_run0 := by decide +kernel

private theorem box27686_9_gram547_run : box27686_9_gram545_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031) = box27686_9_gram547_run0 :=
  box27686_9_gram547_run0_eq

def box27686_9_gram547 : Tree 12 := .close 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031
private theorem box27686_9_gram547_checked : box27686_9_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram545_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram547_run (by decide +kernel)

def box27686_9_gram545 : Tree 12 := .split 7 0xa3414351a051507375a154a1a471 3 7 (73244783899034) box27686_9_gram546 box27686_9_gram547
private theorem box27686_9_gram545_checked : box27686_9_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram545_run box27686_9_gram545_left_eq box27686_9_gram545_right_eq box27686_9_gram546_checked box27686_9_gram547_checked

def box27686_9_gram541 : Tree 12 := .split 3 0x973187317031 1 10 (88640651402743) box27686_9_gram542 box27686_9_gram545
private theorem box27686_9_gram541_checked : box27686_9_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram541_run box27686_9_gram541_left_eq box27686_9_gram541_right_eq box27686_9_gram542_checked box27686_9_gram545_checked

private def box27686_9_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram540_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_9_gram548_run0 : Option (Grid 12) := box27686_9_gram548_run0Rows.map Grid.ofRows
private theorem box27686_9_gram548_run0_eq : (box27686_9_gram540_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_9_gram548_run0 := by decide +kernel

private theorem box27686_9_gram548_run : box27686_9_gram540_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_9_gram548_run0 :=
  box27686_9_gram548_run0_eq

private def box27686_9_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram548_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram548_left : Option (Grid 12) := box27686_9_gram548_leftRows.map Grid.ofRows
private theorem box27686_9_gram548_left_eq : splitChild? row27686Orientation.signs box27686_9_gram548_run0 0 0 1 10 (88640651402743) false = box27686_9_gram548_left := by decide +kernel

private def box27686_9_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram548_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram548_right : Option (Grid 12) := box27686_9_gram548_rightRows.map Grid.ofRows
private theorem box27686_9_gram548_right_eq : splitChild? row27686Orientation.signs box27686_9_gram548_run0 0 0 1 10 (88640651402743) true = box27686_9_gram548_right := by decide +kernel

private def box27686_9_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram548_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a187a3a34184934371435154a1a471))).map Grid.toRows)
private def box27686_9_gram549_run0 : Option (Grid 12) := box27686_9_gram549_run0Rows.map Grid.ofRows
private theorem box27686_9_gram549_run0_eq : (box27686_9_gram548_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a187a3a34184934371435154a1a471)) = box27686_9_gram549_run0 := by decide +kernel

private theorem box27686_9_gram549_run : box27686_9_gram548_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a187a3a34184934371435154a1a471) = box27686_9_gram549_run0 :=
  box27686_9_gram549_run0_eq

def box27686_9_gram549 : Tree 12 := .close 13 0x81748490984084a7807387a187a3a34184934371435154a1a471
private theorem box27686_9_gram549_checked : box27686_9_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram548_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram549_run (by decide +kernel)

private def box27686_9_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram548_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_9_gram550_run0 : Option (Grid 12) := box27686_9_gram550_run0Rows.map Grid.ofRows
private theorem box27686_9_gram550_run0_eq : (box27686_9_gram548_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_9_gram550_run0 := by decide +kernel

private theorem box27686_9_gram550_run : box27686_9_gram548_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_9_gram550_run0 :=
  box27686_9_gram550_run0_eq

private def box27686_9_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram550_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram550_left : Option (Grid 12) := box27686_9_gram550_leftRows.map Grid.ofRows
private theorem box27686_9_gram550_left_eq : splitChild? row27686Orientation.signs box27686_9_gram550_run0 0 0 3 7 (73244783899034) false = box27686_9_gram550_left := by decide +kernel

private def box27686_9_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram550_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram550_right : Option (Grid 12) := box27686_9_gram550_rightRows.map Grid.ofRows
private theorem box27686_9_gram550_right_eq : splitChild? row27686Orientation.signs box27686_9_gram550_run0 0 0 3 7 (73244783899034) true = box27686_9_gram550_right := by decide +kernel

private def box27686_9_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram550_left.bind (run row27686Orientation.signs 16 0xa1848174a48184718741849098308430807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_9_gram551_run0 : Option (Grid 12) := box27686_9_gram551_run0Rows.map Grid.ofRows
private theorem box27686_9_gram551_run0_eq : (box27686_9_gram550_left.bind (run row27686Orientation.signs 16 0xa1848174a48184718741849098308430807387a1403187a38493a37143717031)) = box27686_9_gram551_run0 := by decide +kernel

private theorem box27686_9_gram551_run : box27686_9_gram550_left.bind (run row27686Orientation.signs 16 0xa1848174a48184718741849098308430807387a1403187a38493a37143717031) = box27686_9_gram551_run0 :=
  box27686_9_gram551_run0_eq

def box27686_9_gram551 : Tree 12 := .close 16 0xa1848174a48184718741849098308430807387a1403187a38493a37143717031
private theorem box27686_9_gram551_checked : box27686_9_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram550_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram551_run (by decide +kernel)

private def box27686_9_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram550_right.bind (run row27686Orientation.signs 4 0x403187a3a3714371))).map Grid.toRows)
private def box27686_9_gram552_run0 : Option (Grid 12) := box27686_9_gram552_run0Rows.map Grid.ofRows
private theorem box27686_9_gram552_run0_eq : (box27686_9_gram550_right.bind (run row27686Orientation.signs 4 0x403187a3a3714371)) = box27686_9_gram552_run0 := by decide +kernel

private theorem box27686_9_gram552_run : box27686_9_gram550_right.bind (run row27686Orientation.signs 4 0x403187a3a3714371) = box27686_9_gram552_run0 :=
  box27686_9_gram552_run0_eq

private def box27686_9_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram552_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram552_left : Option (Grid 12) := box27686_9_gram552_leftRows.map Grid.ofRows
private theorem box27686_9_gram552_left_eq : splitChild? row27686Orientation.signs box27686_9_gram552_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram552_left := by decide +kernel

private def box27686_9_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram552_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram552_right : Option (Grid 12) := box27686_9_gram552_rightRows.map Grid.ofRows
private theorem box27686_9_gram552_right_eq : splitChild? row27686Orientation.signs box27686_9_gram552_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram552_right := by decide +kernel

private def box27686_9_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram552_left.bind (run row27686Orientation.signs 13 0x9074978387a14031984084a787a384938073a371437187317031))).map Grid.toRows)
private def box27686_9_gram553_run0 : Option (Grid 12) := box27686_9_gram553_run0Rows.map Grid.ofRows
private theorem box27686_9_gram553_run0_eq : (box27686_9_gram552_left.bind (run row27686Orientation.signs 13 0x9074978387a14031984084a787a384938073a371437187317031)) = box27686_9_gram553_run0 := by decide +kernel

private theorem box27686_9_gram553_run : box27686_9_gram552_left.bind (run row27686Orientation.signs 13 0x9074978387a14031984084a787a384938073a371437187317031) = box27686_9_gram553_run0 :=
  box27686_9_gram553_run0_eq

def box27686_9_gram553 : Tree 12 := .close 13 0x9074978387a14031984084a787a384938073a371437187317031
private theorem box27686_9_gram553_checked : box27686_9_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram553_run (by decide +kernel)

private def box27686_9_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram552_right.bind (run row27686Orientation.signs 9 0x81748490984084938473807387a143717031))).map Grid.toRows)
private def box27686_9_gram554_run0 : Option (Grid 12) := box27686_9_gram554_run0Rows.map Grid.ofRows
private theorem box27686_9_gram554_run0_eq : (box27686_9_gram552_right.bind (run row27686Orientation.signs 9 0x81748490984084938473807387a143717031)) = box27686_9_gram554_run0 := by decide +kernel

private theorem box27686_9_gram554_run : box27686_9_gram552_right.bind (run row27686Orientation.signs 9 0x81748490984084938473807387a143717031) = box27686_9_gram554_run0 :=
  box27686_9_gram554_run0_eq

def box27686_9_gram554 : Tree 12 := .close 9 0x81748490984084938473807387a143717031
private theorem box27686_9_gram554_checked : box27686_9_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram554_run (by decide +kernel)

def box27686_9_gram552 : Tree 12 := .split 4 0x403187a3a3714371 1 7 (-76941210275702) box27686_9_gram553 box27686_9_gram554
private theorem box27686_9_gram552_checked : box27686_9_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram552_run box27686_9_gram552_left_eq box27686_9_gram552_right_eq box27686_9_gram553_checked box27686_9_gram554_checked

def box27686_9_gram550 : Tree 12 := .split 3 0x435154a1a471 3 7 (73244783899034) box27686_9_gram551 box27686_9_gram552
private theorem box27686_9_gram550_checked : box27686_9_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram548_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram550_run box27686_9_gram550_left_eq box27686_9_gram550_right_eq box27686_9_gram551_checked box27686_9_gram552_checked

def box27686_9_gram548 : Tree 12 := .split 1 0x7031 1 10 (88640651402743) box27686_9_gram549 box27686_9_gram550
private theorem box27686_9_gram548_checked : box27686_9_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram540_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram548_run box27686_9_gram548_left_eq box27686_9_gram548_right_eq box27686_9_gram549_checked box27686_9_gram550_checked

def box27686_9_gram540 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram541 box27686_9_gram548
private theorem box27686_9_gram540_checked : box27686_9_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram539_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram540_run box27686_9_gram540_left_eq box27686_9_gram540_right_eq box27686_9_gram541_checked box27686_9_gram548_checked

private theorem box27686_9_gram555_run : box27686_9_gram539_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram539_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram539_right

private def box27686_9_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram539_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram555_left : Option (Grid 12) := box27686_9_gram555_leftRows.map Grid.ofRows
private theorem box27686_9_gram555_left_eq : splitChild? row27686Orientation.signs box27686_9_gram539_right 0 0 1 7 (-88640651402745) false = box27686_9_gram555_left := by decide +kernel

private def box27686_9_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram539_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram555_right : Option (Grid 12) := box27686_9_gram555_rightRows.map Grid.ofRows
private theorem box27686_9_gram555_right_eq : splitChild? row27686Orientation.signs box27686_9_gram539_right 0 0 1 7 (-88640651402745) true = box27686_9_gram555_right := by decide +kernel

private def box27686_9_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram555_left.bind (run row27686Orientation.signs 32 0xa980a940984090a880a4a084a983807387a282a184a08490a94084a78273a07380737032a2714031a32198a087a021303210a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_9_gram556_run0 : Option (Grid 12) := box27686_9_gram556_run0Rows.map Grid.ofRows
private theorem box27686_9_gram556_run0_eq : (box27686_9_gram555_left.bind (run row27686Orientation.signs 32 0xa980a940984090a880a4a084a983807387a282a184a08490a94084a78273a07380737032a2714031a32198a087a021303210a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031)) = box27686_9_gram556_run0 := by decide +kernel

private def box27686_9_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram556_run0.bind (run row27686Orientation.signs 21 0xa980a940984090a880a4a084a983807387a282a184a08490a94084a78273a07380737032a2714031a321))).map Grid.toRows)
private def box27686_9_gram556_run32 : Option (Grid 12) := box27686_9_gram556_run32Rows.map Grid.ofRows
private theorem box27686_9_gram556_run32_eq : (box27686_9_gram556_run0.bind (run row27686Orientation.signs 21 0xa980a940984090a880a4a084a983807387a282a184a08490a94084a78273a07380737032a2714031a321)) = box27686_9_gram556_run32 := by decide +kernel

private theorem box27686_9_gram556_run : box27686_9_gram555_left.bind (run row27686Orientation.signs 53 0xa980a940984090a880a4a084a983807387a282a184a08490a94084a78273a07380737032a2714031a32198a087a021303210a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031) = box27686_9_gram556_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa980a940984090a880a4a084a983807387a282a184a08490a94084a78273a07380737032a2714031a32198a087a021303210a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031 box27686_9_gram556_run0_eq (box27686_9_gram556_run32_eq)

def box27686_9_gram556 : Tree 12 := .close 53 0xa980a940984090a880a4a084a983807387a282a184a08490a94084a78273a07380737032a2714031a32198a087a021303210a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031
private theorem box27686_9_gram556_checked : box27686_9_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram556_run (by decide +kernel)

private def box27686_9_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram555_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_9_gram557_run0 : Option (Grid 12) := box27686_9_gram557_run0Rows.map Grid.ofRows
private theorem box27686_9_gram557_run0_eq : (box27686_9_gram555_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_9_gram557_run0 := by decide +kernel

private theorem box27686_9_gram557_run : box27686_9_gram555_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_9_gram557_run0 :=
  box27686_9_gram557_run0_eq

private def box27686_9_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram557_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram557_left : Option (Grid 12) := box27686_9_gram557_leftRows.map Grid.ofRows
private theorem box27686_9_gram557_left_eq : splitChild? row27686Orientation.signs box27686_9_gram557_run0 0 0 1 10 (88640651402743) false = box27686_9_gram557_left := by decide +kernel

private def box27686_9_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram557_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram557_right : Option (Grid 12) := box27686_9_gram557_rightRows.map Grid.ofRows
private theorem box27686_9_gram557_right_eq : splitChild? row27686Orientation.signs box27686_9_gram557_run0 0 0 1 10 (88640651402743) true = box27686_9_gram557_right := by decide +kernel

private def box27686_9_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram557_left.bind (run row27686Orientation.signs 14 0x98408493a3414031984084934351a051a94184a7507375a154a1a471))).map Grid.toRows)
private def box27686_9_gram558_run0 : Option (Grid 12) := box27686_9_gram558_run0Rows.map Grid.ofRows
private theorem box27686_9_gram558_run0_eq : (box27686_9_gram557_left.bind (run row27686Orientation.signs 14 0x98408493a3414031984084934351a051a94184a7507375a154a1a471)) = box27686_9_gram558_run0 := by decide +kernel

private theorem box27686_9_gram558_run : box27686_9_gram557_left.bind (run row27686Orientation.signs 14 0x98408493a3414031984084934351a051a94184a7507375a154a1a471) = box27686_9_gram558_run0 :=
  box27686_9_gram558_run0_eq

private def box27686_9_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram558_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram558_left : Option (Grid 12) := box27686_9_gram558_leftRows.map Grid.ofRows
private theorem box27686_9_gram558_left_eq : splitChild? row27686Orientation.signs box27686_9_gram558_run0 0 0 3 7 (97315743676151) false = box27686_9_gram558_left := by decide +kernel

private def box27686_9_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram558_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram558_right : Option (Grid 12) := box27686_9_gram558_rightRows.map Grid.ofRows
private theorem box27686_9_gram558_right_eq : splitChild? row27686Orientation.signs box27686_9_gram558_run0 0 0 3 7 (97315743676151) true = box27686_9_gram558_right := by decide +kernel

private def box27686_9_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram558_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031))).map Grid.toRows)
private def box27686_9_gram559_run0 : Option (Grid 12) := box27686_9_gram559_run0Rows.map Grid.ofRows
private theorem box27686_9_gram559_run0_eq : (box27686_9_gram558_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031)) = box27686_9_gram559_run0 := by decide +kernel

private theorem box27686_9_gram559_run : box27686_9_gram558_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031) = box27686_9_gram559_run0 :=
  box27686_9_gram559_run0_eq

def box27686_9_gram559 : Tree 12 := .close 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031
private theorem box27686_9_gram559_checked : box27686_9_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram558_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram559_run (by decide +kernel)

private def box27686_9_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram558_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a084908493a0738073a37143717031))).map Grid.toRows)
private def box27686_9_gram560_run0 : Option (Grid 12) := box27686_9_gram560_run0Rows.map Grid.ofRows
private theorem box27686_9_gram560_run0_eq : (box27686_9_gram558_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a084908493a0738073a37143717031)) = box27686_9_gram560_run0 := by decide +kernel

private theorem box27686_9_gram560_run : box27686_9_gram558_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a084908493a0738073a37143717031) = box27686_9_gram560_run0 :=
  box27686_9_gram560_run0_eq

def box27686_9_gram560 : Tree 12 := .close 12 0x8174817387a187a084a084908493a0738073a37143717031
private theorem box27686_9_gram560_checked : box27686_9_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram558_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram560_run (by decide +kernel)

def box27686_9_gram558 : Tree 12 := .split 14 0x98408493a3414031984084934351a051a94184a7507375a154a1a471 3 7 (97315743676151) box27686_9_gram559 box27686_9_gram560
private theorem box27686_9_gram558_checked : box27686_9_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram557_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram558_run box27686_9_gram558_left_eq box27686_9_gram558_right_eq box27686_9_gram559_checked box27686_9_gram560_checked

private def box27686_9_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram557_right.bind (run row27686Orientation.signs 12 0x98408493a051a34140314351a94184a7507375a154a1a471))).map Grid.toRows)
private def box27686_9_gram561_run0 : Option (Grid 12) := box27686_9_gram561_run0Rows.map Grid.ofRows
private theorem box27686_9_gram561_run0_eq : (box27686_9_gram557_right.bind (run row27686Orientation.signs 12 0x98408493a051a34140314351a94184a7507375a154a1a471)) = box27686_9_gram561_run0 := by decide +kernel

private theorem box27686_9_gram561_run : box27686_9_gram557_right.bind (run row27686Orientation.signs 12 0x98408493a051a34140314351a94184a7507375a154a1a471) = box27686_9_gram561_run0 :=
  box27686_9_gram561_run0_eq

private def box27686_9_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram561_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram561_left : Option (Grid 12) := box27686_9_gram561_leftRows.map Grid.ofRows
private theorem box27686_9_gram561_left_eq : splitChild? row27686Orientation.signs box27686_9_gram561_run0 0 0 3 7 (97315743676151) false = box27686_9_gram561_left := by decide +kernel

private def box27686_9_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram561_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram561_right : Option (Grid 12) := box27686_9_gram561_rightRows.map Grid.ofRows
private theorem box27686_9_gram561_right_eq : splitChild? row27686Orientation.signs box27686_9_gram561_run0 0 0 3 7 (97315743676151) true = box27686_9_gram561_right := by decide +kernel

private def box27686_9_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram561_left.bind (run row27686Orientation.signs 13 0xa490a983403198a084a0a9409840a983a0738073a37143717031))).map Grid.toRows)
private def box27686_9_gram562_run0 : Option (Grid 12) := box27686_9_gram562_run0Rows.map Grid.ofRows
private theorem box27686_9_gram562_run0_eq : (box27686_9_gram561_left.bind (run row27686Orientation.signs 13 0xa490a983403198a084a0a9409840a983a0738073a37143717031)) = box27686_9_gram562_run0 := by decide +kernel

private theorem box27686_9_gram562_run : box27686_9_gram561_left.bind (run row27686Orientation.signs 13 0xa490a983403198a084a0a9409840a983a0738073a37143717031) = box27686_9_gram562_run0 :=
  box27686_9_gram562_run0_eq

private def box27686_9_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram562_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram562_left : Option (Grid 12) := box27686_9_gram562_leftRows.map Grid.ofRows
private theorem box27686_9_gram562_left_eq : splitChild? row27686Orientation.signs box27686_9_gram562_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram562_left := by decide +kernel

private def box27686_9_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram562_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram562_right : Option (Grid 12) := box27686_9_gram562_rightRows.map Grid.ofRows
private theorem box27686_9_gram562_right_eq : splitChild? row27686Orientation.signs box27686_9_gram562_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram562_right := by decide +kernel

private def box27686_9_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram562_left.bind (run row27686Orientation.signs 8 0x10a550a4a094a983a073a4715471a371))).map Grid.toRows)
private def box27686_9_gram563_run0 : Option (Grid 12) := box27686_9_gram563_run0Rows.map Grid.ofRows
private theorem box27686_9_gram563_run0_eq : (box27686_9_gram562_left.bind (run row27686Orientation.signs 8 0x10a550a4a094a983a073a4715471a371)) = box27686_9_gram563_run0 := by decide +kernel

private theorem box27686_9_gram563_run : box27686_9_gram562_left.bind (run row27686Orientation.signs 8 0x10a550a4a094a983a073a4715471a371) = box27686_9_gram563_run0 :=
  box27686_9_gram563_run0_eq

def box27686_9_gram563 : Tree 12 := .close 8 0x10a550a4a094a983a073a4715471a371
private theorem box27686_9_gram563_checked : box27686_9_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram562_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram563_run (by decide +kernel)

private def box27686_9_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram562_right.bind (run row27686Orientation.signs 13 0x80a1a08180a4a094a08484938193a98391438043a471a3714371))).map Grid.toRows)
private def box27686_9_gram564_run0 : Option (Grid 12) := box27686_9_gram564_run0Rows.map Grid.ofRows
private theorem box27686_9_gram564_run0_eq : (box27686_9_gram562_right.bind (run row27686Orientation.signs 13 0x80a1a08180a4a094a08484938193a98391438043a471a3714371)) = box27686_9_gram564_run0 := by decide +kernel

private theorem box27686_9_gram564_run : box27686_9_gram562_right.bind (run row27686Orientation.signs 13 0x80a1a08180a4a094a08484938193a98391438043a471a3714371) = box27686_9_gram564_run0 :=
  box27686_9_gram564_run0_eq

def box27686_9_gram564 : Tree 12 := .close 13 0x80a1a08180a4a094a08484938193a98391438043a471a3714371
private theorem box27686_9_gram564_checked : box27686_9_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram562_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram564_run (by decide +kernel)

def box27686_9_gram562 : Tree 12 := .split 13 0xa490a983403198a084a0a9409840a983a0738073a37143717031 1 7 (-76941210275702) box27686_9_gram563 box27686_9_gram564
private theorem box27686_9_gram562_checked : box27686_9_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram561_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram562_run box27686_9_gram562_left_eq box27686_9_gram562_right_eq box27686_9_gram563_checked box27686_9_gram564_checked

private def box27686_9_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram561_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_9_gram565_run0 : Option (Grid 12) := box27686_9_gram565_run0Rows.map Grid.ofRows
private theorem box27686_9_gram565_run0_eq : (box27686_9_gram561_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031)) = box27686_9_gram565_run0 := by decide +kernel

private theorem box27686_9_gram565_run : box27686_9_gram561_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031) = box27686_9_gram565_run0 :=
  box27686_9_gram565_run0_eq

def box27686_9_gram565 : Tree 12 := .close 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031
private theorem box27686_9_gram565_checked : box27686_9_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram561_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram565_run (by decide +kernel)

def box27686_9_gram561 : Tree 12 := .split 12 0x98408493a051a34140314351a94184a7507375a154a1a471 3 7 (97315743676151) box27686_9_gram562 box27686_9_gram565
private theorem box27686_9_gram561_checked : box27686_9_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram557_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram561_run box27686_9_gram561_left_eq box27686_9_gram561_right_eq box27686_9_gram562_checked box27686_9_gram565_checked

def box27686_9_gram557 : Tree 12 := .split 4 0x8073437187317031 1 10 (88640651402743) box27686_9_gram558 box27686_9_gram561
private theorem box27686_9_gram557_checked : box27686_9_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram555_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram557_run box27686_9_gram557_left_eq box27686_9_gram557_right_eq box27686_9_gram558_checked box27686_9_gram561_checked

def box27686_9_gram555 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram556 box27686_9_gram557
private theorem box27686_9_gram555_checked : box27686_9_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram539_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram555_run box27686_9_gram555_left_eq box27686_9_gram555_right_eq box27686_9_gram556_checked box27686_9_gram557_checked

def box27686_9_gram539 : Tree 12 := .split 0 0x0 3 7 (85280263787593) box27686_9_gram540 box27686_9_gram555
private theorem box27686_9_gram539_checked : box27686_9_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram525_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram539_run box27686_9_gram539_left_eq box27686_9_gram539_right_eq box27686_9_gram540_checked box27686_9_gram555_checked

def box27686_9_gram525 : Tree 12 := .split 0 0x0 1 10 (65241769148657) box27686_9_gram526 box27686_9_gram539
theorem box27686_9_gram525_checked : box27686_9_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram524_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram525_run box27686_9_gram525_left_eq box27686_9_gram525_right_eq box27686_9_gram526_checked box27686_9_gram539_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
