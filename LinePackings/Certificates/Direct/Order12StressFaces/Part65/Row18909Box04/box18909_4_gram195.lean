module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box04.Bounds

/-! # Gram checks for row 18909 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram194_left.bind (run row18909Orientation.signs 2 0xa9519251))).map Grid.toRows)
private def box18909_4_gram195_run0 : Option (Grid 12) := box18909_4_gram195_run0Rows.map Grid.ofRows
private theorem box18909_4_gram195_run0_eq : (box18909_4_gram194_left.bind (run row18909Orientation.signs 2 0xa9519251)) = box18909_4_gram195_run0 := by decide +kernel

private theorem box18909_4_gram195_run : box18909_4_gram194_left.bind (run row18909Orientation.signs 2 0xa9519251) = box18909_4_gram195_run0 :=
  box18909_4_gram195_run0_eq

private def box18909_4_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram195_run0 0 0 3 9 (-71438040484683) false).map Grid.toRows)
private def box18909_4_gram195_left : Option (Grid 12) := box18909_4_gram195_leftRows.map Grid.ofRows
private theorem box18909_4_gram195_left_eq : splitChild? row18909Orientation.signs box18909_4_gram195_run0 0 0 3 9 (-71438040484683) false = box18909_4_gram195_left := by decide +kernel

private def box18909_4_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram195_run0 0 0 3 9 (-71438040484683) true).map Grid.toRows)
private def box18909_4_gram195_right : Option (Grid 12) := box18909_4_gram195_rightRows.map Grid.ofRows
private theorem box18909_4_gram195_right_eq : splitChild? row18909Orientation.signs box18909_4_gram195_run0 0 0 3 9 (-71438040484683) true = box18909_4_gram195_right := by decide +kernel

private theorem box18909_4_gram196_run : box18909_4_gram195_left.bind (run row18909Orientation.signs 0 0x0) = box18909_4_gram195_left :=
  run_from_zero row18909Orientation.signs 0 box18909_4_gram195_left

private def box18909_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram195_left 0 0 5 9 (162500702061664) false).map Grid.toRows)
private def box18909_4_gram196_left : Option (Grid 12) := box18909_4_gram196_leftRows.map Grid.ofRows
private theorem box18909_4_gram196_left_eq : splitChild? row18909Orientation.signs box18909_4_gram195_left 0 0 5 9 (162500702061664) false = box18909_4_gram196_left := by decide +kernel

private def box18909_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_4_gram195_left 0 0 5 9 (162500702061664) true).map Grid.toRows)
private def box18909_4_gram196_right : Option (Grid 12) := box18909_4_gram196_rightRows.map Grid.ofRows
private theorem box18909_4_gram196_right_eq : splitChild? row18909Orientation.signs box18909_4_gram195_left 0 0 5 9 (162500702061664) true = box18909_4_gram196_right := by decide +kernel

private def box18909_4_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram196_left.bind (run row18909Orientation.signs 27 0x312032a5a397a293a953a9519251a39791a5a195a953a352a291a971a951a39791a5a195a971a951a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_4_gram197_run0 : Option (Grid 12) := box18909_4_gram197_run0Rows.map Grid.ofRows
private theorem box18909_4_gram197_run0_eq : (box18909_4_gram196_left.bind (run row18909Orientation.signs 27 0x312032a5a397a293a953a9519251a39791a5a195a953a352a291a971a951a39791a5a195a971a951a195a971a951a195a971a951a195)) = box18909_4_gram197_run0 := by decide +kernel

private theorem box18909_4_gram197_run : box18909_4_gram196_left.bind (run row18909Orientation.signs 27 0x312032a5a397a293a953a9519251a39791a5a195a953a352a291a971a951a39791a5a195a971a951a195a971a951a195a971a951a195) = box18909_4_gram197_run0 :=
  box18909_4_gram197_run0_eq

def box18909_4_gram197 : Tree 12 := .close 27 0x312032a5a397a293a953a9519251a39791a5a195a953a352a291a971a951a39791a5a195a971a951a195a971a951a195a971a951a195
private theorem box18909_4_gram197_checked : box18909_4_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram196_left = true :=
  Tree.checkToFrom_close_eq box18909_4_gram197_run (by decide +kernel)

private def box18909_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram196_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_4_gram198_run0 : Option (Grid 12) := box18909_4_gram198_run0Rows.map Grid.ofRows
private theorem box18909_4_gram198_run0_eq : (box18909_4_gram196_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_4_gram198_run0 := by decide +kernel

private theorem box18909_4_gram198_run : box18909_4_gram196_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_4_gram198_run0 :=
  box18909_4_gram198_run0_eq

def box18909_4_gram198 : Tree 12 := .close 2 0x31202195
private theorem box18909_4_gram198_checked : box18909_4_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram196_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram198_run (by decide +kernel)

def box18909_4_gram196 : Tree 12 := .split 0 0x0 5 9 (162500702061664) box18909_4_gram197 box18909_4_gram198
private theorem box18909_4_gram196_checked : box18909_4_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram195_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram196_run box18909_4_gram196_left_eq box18909_4_gram196_right_eq box18909_4_gram197_checked box18909_4_gram198_checked

private def box18909_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_4_gram195_right.bind (run row18909Orientation.signs 10 0x9531932153212130321021959532913232919231))).map Grid.toRows)
private def box18909_4_gram199_run0 : Option (Grid 12) := box18909_4_gram199_run0Rows.map Grid.ofRows
private theorem box18909_4_gram199_run0_eq : (box18909_4_gram195_right.bind (run row18909Orientation.signs 10 0x9531932153212130321021959532913232919231)) = box18909_4_gram199_run0 := by decide +kernel

private theorem box18909_4_gram199_run : box18909_4_gram195_right.bind (run row18909Orientation.signs 10 0x9531932153212130321021959532913232919231) = box18909_4_gram199_run0 :=
  box18909_4_gram199_run0_eq

def box18909_4_gram199 : Tree 12 := .close 10 0x9531932153212130321021959532913232919231
private theorem box18909_4_gram199_checked : box18909_4_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram195_right = true :=
  Tree.checkToFrom_close_eq box18909_4_gram199_run (by decide +kernel)

def box18909_4_gram195 : Tree 12 := .split 2 0xa9519251 3 9 (-71438040484683) box18909_4_gram196 box18909_4_gram199
theorem box18909_4_gram195_checked : box18909_4_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_4_gram194_left = true :=
  Tree.checkToFrom_split_eq box18909_4_gram195_run box18909_4_gram195_left_eq box18909_4_gram195_right_eq box18909_4_gram196_checked box18909_4_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
