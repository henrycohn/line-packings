module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_8_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram250_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_8_gram251_run0 : Option (Grid 12) := box18909_8_gram251_run0Rows.map Grid.ofRows
private theorem box18909_8_gram251_run0_eq : (box18909_8_gram250_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_8_gram251_run0 := by decide +kernel

private theorem box18909_8_gram251_run : box18909_8_gram250_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_8_gram251_run0 :=
  box18909_8_gram251_run0_eq

private def box18909_8_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram251_run0 0 0 3 9 (-71103363028683) false).map Grid.toRows)
private def box18909_8_gram251_left : Option (Grid 12) := box18909_8_gram251_leftRows.map Grid.ofRows
private theorem box18909_8_gram251_left_eq : splitChild? row18909Orientation.signs box18909_8_gram251_run0 0 0 3 9 (-71103363028683) false = box18909_8_gram251_left := by decide +kernel

private def box18909_8_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram251_run0 0 0 3 9 (-71103363028683) true).map Grid.toRows)
private def box18909_8_gram251_right : Option (Grid 12) := box18909_8_gram251_rightRows.map Grid.ofRows
private theorem box18909_8_gram251_right_eq : splitChild? row18909Orientation.signs box18909_8_gram251_run0 0 0 3 9 (-71103363028683) true = box18909_8_gram251_right := by decide +kernel

private theorem box18909_8_gram252_run : box18909_8_gram251_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram251_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram251_left

private def box18909_8_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram251_left 0 0 5 9 (162000115908993) false).map Grid.toRows)
private def box18909_8_gram252_left : Option (Grid 12) := box18909_8_gram252_leftRows.map Grid.ofRows
private theorem box18909_8_gram252_left_eq : splitChild? row18909Orientation.signs box18909_8_gram251_left 0 0 5 9 (162000115908993) false = box18909_8_gram252_left := by decide +kernel

private def box18909_8_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram251_left 0 0 5 9 (162000115908993) true).map Grid.toRows)
private def box18909_8_gram252_right : Option (Grid 12) := box18909_8_gram252_rightRows.map Grid.ofRows
private theorem box18909_8_gram252_right_eq : splitChild? row18909Orientation.signs box18909_8_gram251_left 0 0 5 9 (162000115908993) true = box18909_8_gram252_right := by decide +kernel

private def box18909_8_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram252_left.bind (run row18909Orientation.signs 20 0xa397a195a971a951a195a971a951a195a97121303210a195a971a951a195a95121303210a1952195))).map Grid.toRows)
private def box18909_8_gram253_run0 : Option (Grid 12) := box18909_8_gram253_run0Rows.map Grid.ofRows
private theorem box18909_8_gram253_run0_eq : (box18909_8_gram252_left.bind (run row18909Orientation.signs 20 0xa397a195a971a951a195a971a951a195a97121303210a195a971a951a195a95121303210a1952195)) = box18909_8_gram253_run0 := by decide +kernel

private theorem box18909_8_gram253_run : box18909_8_gram252_left.bind (run row18909Orientation.signs 20 0xa397a195a971a951a195a971a951a195a97121303210a195a971a951a195a95121303210a1952195) = box18909_8_gram253_run0 :=
  box18909_8_gram253_run0_eq

private def box18909_8_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram253_run0 0 0 1 9 (52557062044436) false).map Grid.toRows)
private def box18909_8_gram253_left : Option (Grid 12) := box18909_8_gram253_leftRows.map Grid.ofRows
private theorem box18909_8_gram253_left_eq : splitChild? row18909Orientation.signs box18909_8_gram253_run0 0 0 1 9 (52557062044436) false = box18909_8_gram253_left := by decide +kernel

private def box18909_8_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram253_run0 0 0 1 9 (52557062044436) true).map Grid.toRows)
private def box18909_8_gram253_right : Option (Grid 12) := box18909_8_gram253_rightRows.map Grid.ofRows
private theorem box18909_8_gram253_right_eq : splitChild? row18909Orientation.signs box18909_8_gram253_run0 0 0 1 9 (52557062044436) true = box18909_8_gram253_right := by decide +kernel

private def box18909_8_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram253_left.bind (run row18909Orientation.signs 8 0x91a5a973a352a2913291a971a9519251))).map Grid.toRows)
private def box18909_8_gram254_run0 : Option (Grid 12) := box18909_8_gram254_run0Rows.map Grid.ofRows
private theorem box18909_8_gram254_run0_eq : (box18909_8_gram253_left.bind (run row18909Orientation.signs 8 0x91a5a973a352a2913291a971a9519251)) = box18909_8_gram254_run0 := by decide +kernel

private theorem box18909_8_gram254_run : box18909_8_gram253_left.bind (run row18909Orientation.signs 8 0x91a5a973a352a2913291a971a9519251) = box18909_8_gram254_run0 :=
  box18909_8_gram254_run0_eq

def box18909_8_gram254 : Tree 12 := .close 8 0x91a5a973a352a2913291a971a9519251
private theorem box18909_8_gram254_checked : box18909_8_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram253_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram254_run (by decide +kernel)

private def box18909_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram253_right.bind (run row18909Orientation.signs 22 0xa352a291a9719251325153212130a39732a5a951a397a195a291a971a951a195a971a951a195a971a9519251))).map Grid.toRows)
private def box18909_8_gram255_run0 : Option (Grid 12) := box18909_8_gram255_run0Rows.map Grid.ofRows
private theorem box18909_8_gram255_run0_eq : (box18909_8_gram253_right.bind (run row18909Orientation.signs 22 0xa352a291a9719251325153212130a39732a5a951a397a195a291a971a951a195a971a951a195a971a9519251)) = box18909_8_gram255_run0 := by decide +kernel

private theorem box18909_8_gram255_run : box18909_8_gram253_right.bind (run row18909Orientation.signs 22 0xa352a291a9719251325153212130a39732a5a951a397a195a291a971a951a195a971a951a195a971a9519251) = box18909_8_gram255_run0 :=
  box18909_8_gram255_run0_eq

def box18909_8_gram255 : Tree 12 := .close 22 0xa352a291a9719251325153212130a39732a5a951a397a195a291a971a951a195a971a951a195a971a9519251
private theorem box18909_8_gram255_checked : box18909_8_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram253_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram255_run (by decide +kernel)

def box18909_8_gram253 : Tree 12 := .split 20 0xa397a195a971a951a195a971a951a195a97121303210a195a971a951a195a95121303210a1952195 1 9 (52557062044436) box18909_8_gram254 box18909_8_gram255
private theorem box18909_8_gram253_checked : box18909_8_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram252_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram253_run box18909_8_gram253_left_eq box18909_8_gram253_right_eq box18909_8_gram254_checked box18909_8_gram255_checked

private def box18909_8_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram252_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_8_gram256_run0 : Option (Grid 12) := box18909_8_gram256_run0Rows.map Grid.ofRows
private theorem box18909_8_gram256_run0_eq : (box18909_8_gram252_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_8_gram256_run0 := by decide +kernel

private theorem box18909_8_gram256_run : box18909_8_gram252_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_8_gram256_run0 :=
  box18909_8_gram256_run0_eq

def box18909_8_gram256 : Tree 12 := .close 2 0x31202195
private theorem box18909_8_gram256_checked : box18909_8_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram252_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram256_run (by decide +kernel)

def box18909_8_gram252 : Tree 12 := .split 0 0x0 5 9 (162000115908993) box18909_8_gram253 box18909_8_gram256
private theorem box18909_8_gram252_checked : box18909_8_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram251_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram252_run box18909_8_gram252_left_eq box18909_8_gram252_right_eq box18909_8_gram253_checked box18909_8_gram256_checked

private def box18909_8_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram251_right.bind (run row18909Orientation.signs 8 0x92519231213032102195953291329231))).map Grid.toRows)
private def box18909_8_gram257_run0 : Option (Grid 12) := box18909_8_gram257_run0Rows.map Grid.ofRows
private theorem box18909_8_gram257_run0_eq : (box18909_8_gram251_right.bind (run row18909Orientation.signs 8 0x92519231213032102195953291329231)) = box18909_8_gram257_run0 := by decide +kernel

private theorem box18909_8_gram257_run : box18909_8_gram251_right.bind (run row18909Orientation.signs 8 0x92519231213032102195953291329231) = box18909_8_gram257_run0 :=
  box18909_8_gram257_run0_eq

def box18909_8_gram257 : Tree 12 := .close 8 0x92519231213032102195953291329231
private theorem box18909_8_gram257_checked : box18909_8_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram251_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram257_run (by decide +kernel)

def box18909_8_gram251 : Tree 12 := .split 1 0x9251 3 9 (-71103363028683) box18909_8_gram252 box18909_8_gram257
theorem box18909_8_gram251_checked : box18909_8_gram251.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram250_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram251_run box18909_8_gram251_left_eq box18909_8_gram251_right_eq box18909_8_gram252_checked box18909_8_gram257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
