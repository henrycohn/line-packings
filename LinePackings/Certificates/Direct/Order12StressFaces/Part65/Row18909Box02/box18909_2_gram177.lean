module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram176_left.bind (run row18909Orientation.signs 1 0xa951))).map Grid.toRows)
private def box18909_2_gram177_run0 : Option (Grid 12) := box18909_2_gram177_run0Rows.map Grid.ofRows
private theorem box18909_2_gram177_run0_eq : (box18909_2_gram176_left.bind (run row18909Orientation.signs 1 0xa951)) = box18909_2_gram177_run0 := by decide +kernel

private theorem box18909_2_gram177_run : box18909_2_gram176_left.bind (run row18909Orientation.signs 1 0xa951) = box18909_2_gram177_run0 :=
  box18909_2_gram177_run0_eq

private def box18909_2_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram177_run0 0 0 3 9 (-71629548660641) false).map Grid.toRows)
private def box18909_2_gram177_left : Option (Grid 12) := box18909_2_gram177_leftRows.map Grid.ofRows
private theorem box18909_2_gram177_left_eq : splitChild? row18909Orientation.signs box18909_2_gram177_run0 0 0 3 9 (-71629548660641) false = box18909_2_gram177_left := by decide +kernel

private def box18909_2_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram177_run0 0 0 3 9 (-71629548660641) true).map Grid.toRows)
private def box18909_2_gram177_right : Option (Grid 12) := box18909_2_gram177_rightRows.map Grid.ofRows
private theorem box18909_2_gram177_right_eq : splitChild? row18909Orientation.signs box18909_2_gram177_run0 0 0 3 9 (-71629548660641) true = box18909_2_gram177_right := by decide +kernel

private def box18909_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram177_left.bind (run row18909Orientation.signs 1 0x9532))).map Grid.toRows)
private def box18909_2_gram178_run0 : Option (Grid 12) := box18909_2_gram178_run0Rows.map Grid.ofRows
private theorem box18909_2_gram178_run0_eq : (box18909_2_gram177_left.bind (run row18909Orientation.signs 1 0x9532)) = box18909_2_gram178_run0 := by decide +kernel

private theorem box18909_2_gram178_run : box18909_2_gram177_left.bind (run row18909Orientation.signs 1 0x9532) = box18909_2_gram178_run0 :=
  box18909_2_gram178_run0_eq

private def box18909_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram178_run0 0 0 5 9 (162794995299286) false).map Grid.toRows)
private def box18909_2_gram178_left : Option (Grid 12) := box18909_2_gram178_leftRows.map Grid.ofRows
private theorem box18909_2_gram178_left_eq : splitChild? row18909Orientation.signs box18909_2_gram178_run0 0 0 5 9 (162794995299286) false = box18909_2_gram178_left := by decide +kernel

private def box18909_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram178_run0 0 0 5 9 (162794995299286) true).map Grid.toRows)
private def box18909_2_gram178_right : Option (Grid 12) := box18909_2_gram178_rightRows.map Grid.ofRows
private theorem box18909_2_gram178_right_eq : splitChild? row18909Orientation.signs box18909_2_gram178_run0 0 0 5 9 (162794995299286) true = box18909_2_gram178_right := by decide +kernel

private def box18909_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram178_left.bind (run row18909Orientation.signs 14 0x312032a5a293a953a352a2919251a397a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_2_gram179_run0 : Option (Grid 12) := box18909_2_gram179_run0Rows.map Grid.ofRows
private theorem box18909_2_gram179_run0_eq : (box18909_2_gram178_left.bind (run row18909Orientation.signs 14 0x312032a5a293a953a352a2919251a397a971a951a195a971a951a195)) = box18909_2_gram179_run0 := by decide +kernel

private theorem box18909_2_gram179_run : box18909_2_gram178_left.bind (run row18909Orientation.signs 14 0x312032a5a293a953a352a2919251a397a971a951a195a971a951a195) = box18909_2_gram179_run0 :=
  box18909_2_gram179_run0_eq

def box18909_2_gram179 : Tree 12 := .close 14 0x312032a5a293a953a352a2919251a397a971a951a195a971a951a195
private theorem box18909_2_gram179_checked : box18909_2_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram178_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram179_run (by decide +kernel)

private def box18909_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram178_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_2_gram180_run0 : Option (Grid 12) := box18909_2_gram180_run0Rows.map Grid.ofRows
private theorem box18909_2_gram180_run0_eq : (box18909_2_gram178_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_2_gram180_run0 := by decide +kernel

private theorem box18909_2_gram180_run : box18909_2_gram178_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_2_gram180_run0 :=
  box18909_2_gram180_run0_eq

def box18909_2_gram180 : Tree 12 := .close 2 0x31202195
private theorem box18909_2_gram180_checked : box18909_2_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram178_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram180_run (by decide +kernel)

def box18909_2_gram178 : Tree 12 := .split 1 0x9532 5 9 (162794995299286) box18909_2_gram179 box18909_2_gram180
private theorem box18909_2_gram178_checked : box18909_2_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram177_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram178_run box18909_2_gram178_left_eq box18909_2_gram178_right_eq box18909_2_gram179_checked box18909_2_gram180_checked

private def box18909_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram177_right.bind (run row18909Orientation.signs 4 0x3120219595329231))).map Grid.toRows)
private def box18909_2_gram181_run0 : Option (Grid 12) := box18909_2_gram181_run0Rows.map Grid.ofRows
private theorem box18909_2_gram181_run0_eq : (box18909_2_gram177_right.bind (run row18909Orientation.signs 4 0x3120219595329231)) = box18909_2_gram181_run0 := by decide +kernel

private theorem box18909_2_gram181_run : box18909_2_gram177_right.bind (run row18909Orientation.signs 4 0x3120219595329231) = box18909_2_gram181_run0 :=
  box18909_2_gram181_run0_eq

def box18909_2_gram181 : Tree 12 := .close 4 0x3120219595329231
private theorem box18909_2_gram181_checked : box18909_2_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram177_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram181_run (by decide +kernel)

def box18909_2_gram177 : Tree 12 := .split 1 0xa951 3 9 (-71629548660641) box18909_2_gram178 box18909_2_gram181
theorem box18909_2_gram177_checked : box18909_2_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram176_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram177_run box18909_2_gram177_left_eq box18909_2_gram177_right_eq box18909_2_gram178_checked box18909_2_gram181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
