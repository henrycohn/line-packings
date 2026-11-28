module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram402_right.bind (run row12112Orientation.signs 22 0x3210728321303210823121303210927121303210613021303210728342536582813251326032823172302130))).map Grid.toRows)
private def box12112_14_gram530_run0 : Option (Grid 12) := box12112_14_gram530_run0Rows.map Grid.ofRows
private theorem box12112_14_gram530_run0_eq : (box12112_14_gram402_right.bind (run row12112Orientation.signs 22 0x3210728321303210823121303210927121303210613021303210728342536582813251326032823172302130)) = box12112_14_gram530_run0 := by decide +kernel

private theorem box12112_14_gram530_run : box12112_14_gram402_right.bind (run row12112Orientation.signs 22 0x3210728321303210823121303210927121303210613021303210728342536582813251326032823172302130) = box12112_14_gram530_run0 :=
  box12112_14_gram530_run0_eq

private def box12112_14_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram530_run0 0 0 3 6 (62969043803326) false).map Grid.toRows)
private def box12112_14_gram530_left : Option (Grid 12) := box12112_14_gram530_leftRows.map Grid.ofRows
private theorem box12112_14_gram530_left_eq : splitChild? row12112Orientation.signs box12112_14_gram530_run0 0 0 3 6 (62969043803326) false = box12112_14_gram530_left := by decide +kernel

private def box12112_14_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram530_run0 0 0 3 6 (62969043803326) true).map Grid.toRows)
private def box12112_14_gram530_right : Option (Grid 12) := box12112_14_gram530_rightRows.map Grid.ofRows
private theorem box12112_14_gram530_right_eq : splitChild? row12112Orientation.signs box12112_14_gram530_run0 0 0 3 6 (62969043803326) true = box12112_14_gram530_right := by decide +kernel

private theorem box12112_14_gram531_run : box12112_14_gram530_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram530_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram530_left

private def box12112_14_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram530_left 0 0 3 6 (39037442363796) false).map Grid.toRows)
private def box12112_14_gram531_left : Option (Grid 12) := box12112_14_gram531_leftRows.map Grid.ofRows
private theorem box12112_14_gram531_left_eq : splitChild? row12112Orientation.signs box12112_14_gram530_left 0 0 3 6 (39037442363796) false = box12112_14_gram531_left := by decide +kernel

private def box12112_14_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram530_left 0 0 3 6 (39037442363796) true).map Grid.toRows)
private def box12112_14_gram531_right : Option (Grid 12) := box12112_14_gram531_rightRows.map Grid.ofRows
private theorem box12112_14_gram531_right_eq : splitChild? row12112Orientation.signs box12112_14_gram530_left 0 0 3 6 (39037442363796) true = box12112_14_gram531_right := by decide +kernel

private def box12112_14_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram531_left.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_14_gram532_run0 : Option (Grid 12) := box12112_14_gram532_run0Rows.map Grid.ofRows
private theorem box12112_14_gram532_run0_eq : (box12112_14_gram531_left.bind (run row12112Orientation.signs 1 0x9362)) = box12112_14_gram532_run0 := by decide +kernel

private theorem box12112_14_gram532_run : box12112_14_gram531_left.bind (run row12112Orientation.signs 1 0x9362) = box12112_14_gram532_run0 :=
  box12112_14_gram532_run0_eq

private def box12112_14_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram532_run0 0 0 2 8 (-133209956502482) false).map Grid.toRows)
private def box12112_14_gram532_left : Option (Grid 12) := box12112_14_gram532_leftRows.map Grid.ofRows
private theorem box12112_14_gram532_left_eq : splitChild? row12112Orientation.signs box12112_14_gram532_run0 0 0 2 8 (-133209956502482) false = box12112_14_gram532_left := by decide +kernel

private def box12112_14_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram532_run0 0 0 2 8 (-133209956502482) true).map Grid.toRows)
private def box12112_14_gram532_right : Option (Grid 12) := box12112_14_gram532_rightRows.map Grid.ofRows
private theorem box12112_14_gram532_right_eq : splitChild? row12112Orientation.signs box12112_14_gram532_run0 0 0 2 8 (-133209956502482) true = box12112_14_gram532_right := by decide +kernel

private def box12112_14_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram532_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram533_run0 : Option (Grid 12) := box12112_14_gram533_run0Rows.map Grid.ofRows
private theorem box12112_14_gram533_run0_eq : (box12112_14_gram532_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram533_run0 := by decide +kernel

private theorem box12112_14_gram533_run : box12112_14_gram532_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram533_run0 :=
  box12112_14_gram533_run0_eq

def box12112_14_gram533 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram533_checked : box12112_14_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram532_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram533_run (by decide +kernel)

private def box12112_14_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram532_right.bind (run row12112Orientation.signs 2 0x91838132))).map Grid.toRows)
private def box12112_14_gram534_run0 : Option (Grid 12) := box12112_14_gram534_run0Rows.map Grid.ofRows
private theorem box12112_14_gram534_run0_eq : (box12112_14_gram532_right.bind (run row12112Orientation.signs 2 0x91838132)) = box12112_14_gram534_run0 := by decide +kernel

private theorem box12112_14_gram534_run : box12112_14_gram532_right.bind (run row12112Orientation.signs 2 0x91838132) = box12112_14_gram534_run0 :=
  box12112_14_gram534_run0_eq

private def box12112_14_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram534_run0 0 0 2 3 (90060543648682) false).map Grid.toRows)
private def box12112_14_gram534_left : Option (Grid 12) := box12112_14_gram534_leftRows.map Grid.ofRows
private theorem box12112_14_gram534_left_eq : splitChild? row12112Orientation.signs box12112_14_gram534_run0 0 0 2 3 (90060543648682) false = box12112_14_gram534_left := by decide +kernel

private def box12112_14_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram534_run0 0 0 2 3 (90060543648682) true).map Grid.toRows)
private def box12112_14_gram534_right : Option (Grid 12) := box12112_14_gram534_rightRows.map Grid.ofRows
private theorem box12112_14_gram534_right_eq : splitChild? row12112Orientation.signs box12112_14_gram534_run0 0 0 2 3 (90060543648682) true = box12112_14_gram534_right := by decide +kernel

private def box12112_14_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram534_left.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130))).map Grid.toRows)
private def box12112_14_gram535_run0 : Option (Grid 12) := box12112_14_gram535_run0Rows.map Grid.ofRows
private theorem box12112_14_gram535_run0_eq : (box12112_14_gram534_left.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130)) = box12112_14_gram535_run0 := by decide +kernel

private theorem box12112_14_gram535_run : box12112_14_gram534_left.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183936281326132603292712130) = box12112_14_gram535_run0 :=
  box12112_14_gram535_run0_eq

def box12112_14_gram535 : Tree 12 := .close 13 0x6194643040314321439142109183936281326132603292712130
private theorem box12112_14_gram535_checked : box12112_14_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram534_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram535_run (by decide +kernel)

private def box12112_14_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram534_right.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_14_gram536_run0 : Option (Grid 12) := box12112_14_gram536_run0Rows.map Grid.ofRows
private theorem box12112_14_gram536_run0_eq : (box12112_14_gram534_right.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_14_gram536_run0 := by decide +kernel

private theorem box12112_14_gram536_run : box12112_14_gram534_right.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_14_gram536_run0 :=
  box12112_14_gram536_run0_eq

def box12112_14_gram536 : Tree 12 := .close 3 0x829692868632
private theorem box12112_14_gram536_checked : box12112_14_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram534_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram536_run (by decide +kernel)

def box12112_14_gram534 : Tree 12 := .split 2 0x91838132 2 3 (90060543648682) box12112_14_gram535 box12112_14_gram536
private theorem box12112_14_gram534_checked : box12112_14_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram532_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram534_run box12112_14_gram534_left_eq box12112_14_gram534_right_eq box12112_14_gram535_checked box12112_14_gram536_checked

def box12112_14_gram532 : Tree 12 := .split 1 0x9362 2 8 (-133209956502482) box12112_14_gram533 box12112_14_gram534
private theorem box12112_14_gram532_checked : box12112_14_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram531_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram532_run box12112_14_gram532_left_eq box12112_14_gram532_right_eq box12112_14_gram533_checked box12112_14_gram534_checked

private theorem box12112_14_gram537_run : box12112_14_gram531_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram531_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram531_right

private def box12112_14_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram531_right 0 0 2 8 (-133209956502482) false).map Grid.toRows)
private def box12112_14_gram537_left : Option (Grid 12) := box12112_14_gram537_leftRows.map Grid.ofRows
private theorem box12112_14_gram537_left_eq : splitChild? row12112Orientation.signs box12112_14_gram531_right 0 0 2 8 (-133209956502482) false = box12112_14_gram537_left := by decide +kernel

private def box12112_14_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram531_right 0 0 2 8 (-133209956502482) true).map Grid.toRows)
private def box12112_14_gram537_right : Option (Grid 12) := box12112_14_gram537_rightRows.map Grid.ofRows
private theorem box12112_14_gram537_right_eq : splitChild? row12112Orientation.signs box12112_14_gram531_right 0 0 2 8 (-133209956502482) true = box12112_14_gram537_right := by decide +kernel

private def box12112_14_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram537_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram538_run0 : Option (Grid 12) := box12112_14_gram538_run0Rows.map Grid.ofRows
private theorem box12112_14_gram538_run0_eq : (box12112_14_gram537_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram538_run0 := by decide +kernel

private theorem box12112_14_gram538_run : box12112_14_gram537_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram538_run0 :=
  box12112_14_gram538_run0_eq

def box12112_14_gram538 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram538_checked : box12112_14_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram537_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram538_run (by decide +kernel)

private def box12112_14_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram537_right.bind (run row12112Orientation.signs 1 0x9172))).map Grid.toRows)
private def box12112_14_gram539_run0 : Option (Grid 12) := box12112_14_gram539_run0Rows.map Grid.ofRows
private theorem box12112_14_gram539_run0_eq : (box12112_14_gram537_right.bind (run row12112Orientation.signs 1 0x9172)) = box12112_14_gram539_run0 := by decide +kernel

private theorem box12112_14_gram539_run : box12112_14_gram537_right.bind (run row12112Orientation.signs 1 0x9172) = box12112_14_gram539_run0 :=
  box12112_14_gram539_run0_eq

private def box12112_14_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram539_run0 0 0 2 3 (90060543648682) false).map Grid.toRows)
private def box12112_14_gram539_left : Option (Grid 12) := box12112_14_gram539_leftRows.map Grid.ofRows
private theorem box12112_14_gram539_left_eq : splitChild? row12112Orientation.signs box12112_14_gram539_run0 0 0 2 3 (90060543648682) false = box12112_14_gram539_left := by decide +kernel

private def box12112_14_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram539_run0 0 0 2 3 (90060543648682) true).map Grid.toRows)
private def box12112_14_gram539_right : Option (Grid 12) := box12112_14_gram539_rightRows.map Grid.ofRows
private theorem box12112_14_gram539_right_eq : splitChild? row12112Orientation.signs box12112_14_gram539_run0 0 0 2 3 (90060543648682) true = box12112_14_gram539_right := by decide +kernel

private def box12112_14_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram539_left.bind (run row12112Orientation.signs 15 0x603163216194643040314321439142109183936281326132603292712130))).map Grid.toRows)
private def box12112_14_gram540_run0 : Option (Grid 12) := box12112_14_gram540_run0Rows.map Grid.ofRows
private theorem box12112_14_gram540_run0_eq : (box12112_14_gram539_left.bind (run row12112Orientation.signs 15 0x603163216194643040314321439142109183936281326132603292712130)) = box12112_14_gram540_run0 := by decide +kernel

private theorem box12112_14_gram540_run : box12112_14_gram539_left.bind (run row12112Orientation.signs 15 0x603163216194643040314321439142109183936281326132603292712130) = box12112_14_gram540_run0 :=
  box12112_14_gram540_run0_eq

def box12112_14_gram540 : Tree 12 := .close 15 0x603163216194643040314321439142109183936281326132603292712130
private theorem box12112_14_gram540_checked : box12112_14_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram539_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram540_run (by decide +kernel)

private def box12112_14_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram539_right.bind (run row12112Orientation.signs 5 0x80328296863292712130))).map Grid.toRows)
private def box12112_14_gram541_run0 : Option (Grid 12) := box12112_14_gram541_run0Rows.map Grid.ofRows
private theorem box12112_14_gram541_run0_eq : (box12112_14_gram539_right.bind (run row12112Orientation.signs 5 0x80328296863292712130)) = box12112_14_gram541_run0 := by decide +kernel

private theorem box12112_14_gram541_run : box12112_14_gram539_right.bind (run row12112Orientation.signs 5 0x80328296863292712130) = box12112_14_gram541_run0 :=
  box12112_14_gram541_run0_eq

def box12112_14_gram541 : Tree 12 := .close 5 0x80328296863292712130
private theorem box12112_14_gram541_checked : box12112_14_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram539_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram541_run (by decide +kernel)

def box12112_14_gram539 : Tree 12 := .split 1 0x9172 2 3 (90060543648682) box12112_14_gram540 box12112_14_gram541
private theorem box12112_14_gram539_checked : box12112_14_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram537_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram539_run box12112_14_gram539_left_eq box12112_14_gram539_right_eq box12112_14_gram540_checked box12112_14_gram541_checked

def box12112_14_gram537 : Tree 12 := .split 0 0x0 2 8 (-133209956502482) box12112_14_gram538 box12112_14_gram539
private theorem box12112_14_gram537_checked : box12112_14_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram531_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram537_run box12112_14_gram537_left_eq box12112_14_gram537_right_eq box12112_14_gram538_checked box12112_14_gram539_checked

def box12112_14_gram531 : Tree 12 := .split 0 0x0 3 6 (39037442363796) box12112_14_gram532 box12112_14_gram537
private theorem box12112_14_gram531_checked : box12112_14_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram531_run box12112_14_gram531_left_eq box12112_14_gram531_right_eq box12112_14_gram532_checked box12112_14_gram537_checked

private theorem box12112_14_gram542_run : box12112_14_gram530_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram530_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram530_right

private def box12112_14_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram530_right 0 0 3 6 (86900645242856) false).map Grid.toRows)
private def box12112_14_gram542_left : Option (Grid 12) := box12112_14_gram542_leftRows.map Grid.ofRows
private theorem box12112_14_gram542_left_eq : splitChild? row12112Orientation.signs box12112_14_gram530_right 0 0 3 6 (86900645242856) false = box12112_14_gram542_left := by decide +kernel

private def box12112_14_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram530_right 0 0 3 6 (86900645242856) true).map Grid.toRows)
private def box12112_14_gram542_right : Option (Grid 12) := box12112_14_gram542_rightRows.map Grid.ofRows
private theorem box12112_14_gram542_right_eq : splitChild? row12112Orientation.signs box12112_14_gram530_right 0 0 3 6 (86900645242856) true = box12112_14_gram542_right := by decide +kernel

private def box12112_14_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram542_left.bind (run row12112Orientation.signs 10 0x7521728551327521b1205120b063506365326032))).map Grid.toRows)
private def box12112_14_gram543_run0 : Option (Grid 12) := box12112_14_gram543_run0Rows.map Grid.ofRows
private theorem box12112_14_gram543_run0_eq : (box12112_14_gram542_left.bind (run row12112Orientation.signs 10 0x7521728551327521b1205120b063506365326032)) = box12112_14_gram543_run0 := by decide +kernel

private theorem box12112_14_gram543_run : box12112_14_gram542_left.bind (run row12112Orientation.signs 10 0x7521728551327521b1205120b063506365326032) = box12112_14_gram543_run0 :=
  box12112_14_gram543_run0_eq

private def box12112_14_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram543_run0 0 0 2 8 (-133209956502482) false).map Grid.toRows)
private def box12112_14_gram543_left : Option (Grid 12) := box12112_14_gram543_leftRows.map Grid.ofRows
private theorem box12112_14_gram543_left_eq : splitChild? row12112Orientation.signs box12112_14_gram543_run0 0 0 2 8 (-133209956502482) false = box12112_14_gram543_left := by decide +kernel

private def box12112_14_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram543_run0 0 0 2 8 (-133209956502482) true).map Grid.toRows)
private def box12112_14_gram543_right : Option (Grid 12) := box12112_14_gram543_rightRows.map Grid.ofRows
private theorem box12112_14_gram543_right_eq : splitChild? row12112Orientation.signs box12112_14_gram543_run0 0 0 2 8 (-133209956502482) true = box12112_14_gram543_right := by decide +kernel

private def box12112_14_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram543_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram544_run0 : Option (Grid 12) := box12112_14_gram544_run0Rows.map Grid.ofRows
private theorem box12112_14_gram544_run0_eq : (box12112_14_gram543_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram544_run0 := by decide +kernel

private theorem box12112_14_gram544_run : box12112_14_gram543_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram544_run0 :=
  box12112_14_gram544_run0_eq

def box12112_14_gram544 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram544_checked : box12112_14_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram543_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram544_run (by decide +kernel)

private def box12112_14_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram543_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_14_gram545_run0 : Option (Grid 12) := box12112_14_gram545_run0Rows.map Grid.ofRows
private theorem box12112_14_gram545_run0_eq : (box12112_14_gram543_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285)) = box12112_14_gram545_run0 := by decide +kernel

private theorem box12112_14_gram545_run : box12112_14_gram543_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285) = box12112_14_gram545_run0 :=
  box12112_14_gram545_run0_eq

private def box12112_14_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram545_run0 0 0 2 3 (90060543648682) false).map Grid.toRows)
private def box12112_14_gram545_left : Option (Grid 12) := box12112_14_gram545_leftRows.map Grid.ofRows
private theorem box12112_14_gram545_left_eq : splitChild? row12112Orientation.signs box12112_14_gram545_run0 0 0 2 3 (90060543648682) false = box12112_14_gram545_left := by decide +kernel

private def box12112_14_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram545_run0 0 0 2 3 (90060543648682) true).map Grid.toRows)
private def box12112_14_gram545_right : Option (Grid 12) := box12112_14_gram545_rightRows.map Grid.ofRows
private theorem box12112_14_gram545_right_eq : splitChild? row12112Orientation.signs box12112_14_gram545_run0 0 0 2 3 (90060543648682) true = box12112_14_gram545_right := by decide +kernel

private def box12112_14_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram545_left.bind (run row12112Orientation.signs 27 0xb241b4214296b1a4b172b4324321643042304210b263b37240314321b263b37243914210a1947283b263b37293629162613260322130))).map Grid.toRows)
private def box12112_14_gram546_run0 : Option (Grid 12) := box12112_14_gram546_run0Rows.map Grid.ofRows
private theorem box12112_14_gram546_run0_eq : (box12112_14_gram545_left.bind (run row12112Orientation.signs 27 0xb241b4214296b1a4b172b4324321643042304210b263b37240314321b263b37243914210a1947283b263b37293629162613260322130)) = box12112_14_gram546_run0 := by decide +kernel

private theorem box12112_14_gram546_run : box12112_14_gram545_left.bind (run row12112Orientation.signs 27 0xb241b4214296b1a4b172b4324321643042304210b263b37240314321b263b37243914210a1947283b263b37293629162613260322130) = box12112_14_gram546_run0 :=
  box12112_14_gram546_run0_eq

def box12112_14_gram546 : Tree 12 := .close 27 0xb241b4214296b1a4b172b4324321643042304210b263b37240314321b263b37243914210a1947283b263b37293629162613260322130
private theorem box12112_14_gram546_checked : box12112_14_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram545_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram546_run (by decide +kernel)

private def box12112_14_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram545_right.bind (run row12112Orientation.signs 32 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b4804230213032104296928691837183b263b063b872b372b172b07293629062863264328132603284919071425180317031403143218690213042103210728391837183b26393825182b3729362906286328132513260324391927190714251843180317031b8217021213032107285728391837183b2635182b372b17293628132927175212130))).map Grid.toRows)
private def box12112_14_gram547_run0 : Option (Grid 12) := box12112_14_gram547_run0Rows.map Grid.ofRows
private theorem box12112_14_gram547_run0_eq : (box12112_14_gram545_right.bind (run row12112Orientation.signs 32 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b4804230213032104296928691837183b263b063b872b372b172b07293629062863264328132603284919071425180317031403143218690213042103210728391837183b26393825182b3729362906286328132513260324391927190714251843180317031b8217021213032107285728391837183b2635182b372b17293628132927175212130)) = box12112_14_gram547_run0 := by decide +kernel

private def box12112_14_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram547_run0.bind (run row12112Orientation.signs 32 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b4804230213032104296928691837183b263b063b872b372b172b07293629062863264328132603284919071425180317031403143218690213042103210728391837183b2639382))).map Grid.toRows)
private def box12112_14_gram547_run32 : Option (Grid 12) := box12112_14_gram547_run32Rows.map Grid.ofRows
private theorem box12112_14_gram547_run32_eq : (box12112_14_gram547_run0.bind (run row12112Orientation.signs 32 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b4804230213032104296928691837183b263b063b872b372b172b07293629062863264328132603284919071425180317031403143218690213042103210728391837183b2639382)) = box12112_14_gram547_run32 := by decide +kernel

private def box12112_14_gram547_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram547_run32.bind (run row12112Orientation.signs 23 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b480423021303210))).map Grid.toRows)
private def box12112_14_gram547_run64 : Option (Grid 12) := box12112_14_gram547_run64Rows.map Grid.ofRows
private theorem box12112_14_gram547_run64_eq : (box12112_14_gram547_run32.bind (run row12112Orientation.signs 23 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b480423021303210)) = box12112_14_gram547_run64 := by decide +kernel

private theorem box12112_14_gram547_run : box12112_14_gram545_right.bind (run row12112Orientation.signs 87 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b4804230213032104296928691837183b263b063b872b372b172b07293629062863264328132603284919071425180317031403143218690213042103210728391837183b26393825182b3729362906286328132513260324391927190714251843180317031b8217021213032107285728391837183b2635182b372b17293628132927175212130) = box12112_14_gram547_run64 :=
  run_from_eq row12112Orientation.signs 32 55 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b4804230213032104296928691837183b263b063b872b372b172b07293629062863264328132603284919071425180317031403143218690213042103210728391837183b26393825182b3729362906286328132513260324391927190714251843180317031b8217021213032107285728391837183b2635182b372b17293628132927175212130 box12112_14_gram547_run0_eq (run_from_eq row12112Orientation.signs 32 23 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b4804230213032104296928691837183b263b063b872b372b172b07293629062863264328132603284919071425180317031403143218690213042103210728391837183b2639382 box12112_14_gram547_run32_eq (box12112_14_gram547_run64_eq))

def box12112_14_gram547 : Tree 12 := .close 87 0x819691b4b19461948193b4639382b972b372b172b9629362b4326432613242b1927143218690b4804230213032104296928691837183b263b063b872b372b172b07293629062863264328132603284919071425180317031403143218690213042103210728391837183b26393825182b3729362906286328132513260324391927190714251843180317031b8217021213032107285728391837183b2635182b372b17293628132927175212130
private theorem box12112_14_gram547_checked : box12112_14_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram547_run (by decide +kernel)

def box12112_14_gram545 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285 2 3 (90060543648682) box12112_14_gram546 box12112_14_gram547
private theorem box12112_14_gram545_checked : box12112_14_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram543_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram545_run box12112_14_gram545_left_eq box12112_14_gram545_right_eq box12112_14_gram546_checked box12112_14_gram547_checked

def box12112_14_gram543 : Tree 12 := .split 10 0x7521728551327521b1205120b063506365326032 2 8 (-133209956502482) box12112_14_gram544 box12112_14_gram545
private theorem box12112_14_gram543_checked : box12112_14_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram542_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram543_run box12112_14_gram543_left_eq box12112_14_gram543_right_eq box12112_14_gram544_checked box12112_14_gram545_checked

private def box12112_14_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram542_right.bind (run row12112Orientation.signs 18 0x403143917521b120b3877285b863b0639362513292717521512050639162653261326032))).map Grid.toRows)
private def box12112_14_gram548_run0 : Option (Grid 12) := box12112_14_gram548_run0Rows.map Grid.ofRows
private theorem box12112_14_gram548_run0_eq : (box12112_14_gram542_right.bind (run row12112Orientation.signs 18 0x403143917521b120b3877285b863b0639362513292717521512050639162653261326032)) = box12112_14_gram548_run0 := by decide +kernel

private theorem box12112_14_gram548_run : box12112_14_gram542_right.bind (run row12112Orientation.signs 18 0x403143917521b120b3877285b863b0639362513292717521512050639162653261326032) = box12112_14_gram548_run0 :=
  box12112_14_gram548_run0_eq

private def box12112_14_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram548_run0 0 0 2 8 (-133209956502482) false).map Grid.toRows)
private def box12112_14_gram548_left : Option (Grid 12) := box12112_14_gram548_leftRows.map Grid.ofRows
private theorem box12112_14_gram548_left_eq : splitChild? row12112Orientation.signs box12112_14_gram548_run0 0 0 2 8 (-133209956502482) false = box12112_14_gram548_left := by decide +kernel

private def box12112_14_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram548_run0 0 0 2 8 (-133209956502482) true).map Grid.toRows)
private def box12112_14_gram548_right : Option (Grid 12) := box12112_14_gram548_rightRows.map Grid.ofRows
private theorem box12112_14_gram548_right_eq : splitChild? row12112Orientation.signs box12112_14_gram548_run0 0 0 2 8 (-133209956502482) true = box12112_14_gram548_right := by decide +kernel

private def box12112_14_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram548_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_14_gram549_run0 : Option (Grid 12) := box12112_14_gram549_run0Rows.map Grid.ofRows
private theorem box12112_14_gram549_run0_eq : (box12112_14_gram548_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_14_gram549_run0 := by decide +kernel

private theorem box12112_14_gram549_run : box12112_14_gram548_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_14_gram549_run0 :=
  box12112_14_gram549_run0_eq

def box12112_14_gram549 : Tree 12 := .close 1 0x8032
private theorem box12112_14_gram549_checked : box12112_14_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram548_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram549_run (by decide +kernel)

private def box12112_14_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram548_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_14_gram550_run0 : Option (Grid 12) := box12112_14_gram550_run0Rows.map Grid.ofRows
private theorem box12112_14_gram550_run0_eq : (box12112_14_gram548_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263)) = box12112_14_gram550_run0 := by decide +kernel

private theorem box12112_14_gram550_run : box12112_14_gram548_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263) = box12112_14_gram550_run0 :=
  box12112_14_gram550_run0_eq

private def box12112_14_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram550_run0 0 0 2 3 (90060543648682) false).map Grid.toRows)
private def box12112_14_gram550_left : Option (Grid 12) := box12112_14_gram550_leftRows.map Grid.ofRows
private theorem box12112_14_gram550_left_eq : splitChild? row12112Orientation.signs box12112_14_gram550_run0 0 0 2 3 (90060543648682) false = box12112_14_gram550_left := by decide +kernel

private def box12112_14_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram550_run0 0 0 2 3 (90060543648682) true).map Grid.toRows)
private def box12112_14_gram550_right : Option (Grid 12) := box12112_14_gram550_rightRows.map Grid.ofRows
private theorem box12112_14_gram550_right_eq : splitChild? row12112Orientation.signs box12112_14_gram550_run0 0 0 2 3 (90060543648682) true = box12112_14_gram550_right := by decide +kernel

private def box12112_14_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram550_left.bind (run row12112Orientation.signs 30 0xb241b42142304296b1a4b172b43264514321421054bab563b263b372b362b43240314321b263b372b36243914210a194728391626532613251322130))).map Grid.toRows)
private def box12112_14_gram551_run0 : Option (Grid 12) := box12112_14_gram551_run0Rows.map Grid.ofRows
private theorem box12112_14_gram551_run0_eq : (box12112_14_gram550_left.bind (run row12112Orientation.signs 30 0xb241b42142304296b1a4b172b43264514321421054bab563b263b372b362b43240314321b263b372b36243914210a194728391626532613251322130)) = box12112_14_gram551_run0 := by decide +kernel

private theorem box12112_14_gram551_run : box12112_14_gram550_left.bind (run row12112Orientation.signs 30 0xb241b42142304296b1a4b172b43264514321421054bab563b263b372b362b43240314321b263b372b36243914210a194728391626532613251322130) = box12112_14_gram551_run0 :=
  box12112_14_gram551_run0_eq

def box12112_14_gram551 : Tree 12 := .close 30 0xb241b42142304296b1a4b172b43264514321421054bab563b263b372b362b43240314321b263b372b36243914210a194728391626532613251322130
private theorem box12112_14_gram551_checked : box12112_14_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram550_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram551_run (by decide +kernel)

private def box12112_14_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram550_right.bind (run row12112Orientation.signs 32 0x21b7b1a4b263b372a142b432a2b142b1435142512130321054ba7283b563b26353825182b372b1726532b432813251324251432121304210321072837183b26353825182b3728132513243914251213032107285a1947283b2635182b372916281326132513275212130))).map Grid.toRows)
private def box12112_14_gram552_run0 : Option (Grid 12) := box12112_14_gram552_run0Rows.map Grid.ofRows
private theorem box12112_14_gram552_run0_eq : (box12112_14_gram550_right.bind (run row12112Orientation.signs 32 0x21b7b1a4b263b372a142b432a2b142b1435142512130321054ba7283b563b26353825182b372b1726532b432813251324251432121304210321072837183b26353825182b3728132513243914251213032107285a1947283b2635182b372916281326132513275212130)) = box12112_14_gram552_run0 := by decide +kernel

private def box12112_14_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram552_run0.bind (run row12112Orientation.signs 21 0x21b7b1a4b263b372a142b432a2b142b1435142512130321054ba7283b563b26353825182b372b1726532))).map Grid.toRows)
private def box12112_14_gram552_run32 : Option (Grid 12) := box12112_14_gram552_run32Rows.map Grid.ofRows
private theorem box12112_14_gram552_run32_eq : (box12112_14_gram552_run0.bind (run row12112Orientation.signs 21 0x21b7b1a4b263b372a142b432a2b142b1435142512130321054ba7283b563b26353825182b372b1726532)) = box12112_14_gram552_run32 := by decide +kernel

private theorem box12112_14_gram552_run : box12112_14_gram550_right.bind (run row12112Orientation.signs 53 0x21b7b1a4b263b372a142b432a2b142b1435142512130321054ba7283b563b26353825182b372b1726532b432813251324251432121304210321072837183b26353825182b3728132513243914251213032107285a1947283b2635182b372916281326132513275212130) = box12112_14_gram552_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x21b7b1a4b263b372a142b432a2b142b1435142512130321054ba7283b563b26353825182b372b1726532b432813251324251432121304210321072837183b26353825182b3728132513243914251213032107285a1947283b2635182b372916281326132513275212130 box12112_14_gram552_run0_eq (box12112_14_gram552_run32_eq)

def box12112_14_gram552 : Tree 12 := .close 53 0x21b7b1a4b263b372a142b432a2b142b1435142512130321054ba7283b563b26353825182b372b1726532b432813251324251432121304210321072837183b26353825182b3728132513243914251213032107285a1947283b2635182b372916281326132513275212130
private theorem box12112_14_gram552_checked : box12112_14_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram550_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram552_run (by decide +kernel)

def box12112_14_gram550 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263 2 3 (90060543648682) box12112_14_gram551 box12112_14_gram552
private theorem box12112_14_gram550_checked : box12112_14_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram548_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram550_run box12112_14_gram550_left_eq box12112_14_gram550_right_eq box12112_14_gram551_checked box12112_14_gram552_checked

def box12112_14_gram548 : Tree 12 := .split 18 0x403143917521b120b3877285b863b0639362513292717521512050639162653261326032 2 8 (-133209956502482) box12112_14_gram549 box12112_14_gram550
private theorem box12112_14_gram548_checked : box12112_14_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram548_run box12112_14_gram548_left_eq box12112_14_gram548_right_eq box12112_14_gram549_checked box12112_14_gram550_checked

def box12112_14_gram542 : Tree 12 := .split 0 0x0 3 6 (86900645242856) box12112_14_gram543 box12112_14_gram548
private theorem box12112_14_gram542_checked : box12112_14_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram530_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram542_run box12112_14_gram542_left_eq box12112_14_gram542_right_eq box12112_14_gram543_checked box12112_14_gram548_checked

def box12112_14_gram530 : Tree 12 := .split 22 0x3210728321303210823121303210927121303210613021303210728342536582813251326032823172302130 3 6 (62969043803326) box12112_14_gram531 box12112_14_gram542
theorem box12112_14_gram530_checked : box12112_14_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram530_run box12112_14_gram530_left_eq box12112_14_gram530_right_eq box12112_14_gram531_checked box12112_14_gram542_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
