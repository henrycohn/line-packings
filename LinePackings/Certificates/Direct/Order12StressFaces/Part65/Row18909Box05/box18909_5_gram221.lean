module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_5_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram220_left.bind (run row18909Orientation.signs 1 0xa951))).map Grid.toRows)
private def box18909_5_gram221_run0 : Option (Grid 12) := box18909_5_gram221_run0Rows.map Grid.ofRows
private theorem box18909_5_gram221_run0_eq : (box18909_5_gram220_left.bind (run row18909Orientation.signs 1 0xa951)) = box18909_5_gram221_run0 := by decide +kernel

private theorem box18909_5_gram221_run : box18909_5_gram220_left.bind (run row18909Orientation.signs 1 0xa951) = box18909_5_gram221_run0 :=
  box18909_5_gram221_run0_eq

private def box18909_5_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram221_run0 0 0 3 9 (-71348030626669) false).map Grid.toRows)
private def box18909_5_gram221_left : Option (Grid 12) := box18909_5_gram221_leftRows.map Grid.ofRows
private theorem box18909_5_gram221_left_eq : splitChild? row18909Orientation.signs box18909_5_gram221_run0 0 0 3 9 (-71348030626669) false = box18909_5_gram221_left := by decide +kernel

private def box18909_5_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram221_run0 0 0 3 9 (-71348030626669) true).map Grid.toRows)
private def box18909_5_gram221_right : Option (Grid 12) := box18909_5_gram221_rightRows.map Grid.ofRows
private theorem box18909_5_gram221_right_eq : splitChild? row18909Orientation.signs box18909_5_gram221_run0 0 0 3 9 (-71348030626669) true = box18909_5_gram221_right := by decide +kernel

private theorem box18909_5_gram222_run : box18909_5_gram221_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram221_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram221_left

private def box18909_5_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram221_left 0 0 5 9 (162364032805901) false).map Grid.toRows)
private def box18909_5_gram222_left : Option (Grid 12) := box18909_5_gram222_leftRows.map Grid.ofRows
private theorem box18909_5_gram222_left_eq : splitChild? row18909Orientation.signs box18909_5_gram221_left 0 0 5 9 (162364032805901) false = box18909_5_gram222_left := by decide +kernel

private def box18909_5_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram221_left 0 0 5 9 (162364032805901) true).map Grid.toRows)
private def box18909_5_gram222_right : Option (Grid 12) := box18909_5_gram222_rightRows.map Grid.ofRows
private theorem box18909_5_gram222_right_eq : splitChild? row18909Orientation.signs box18909_5_gram221_left 0 0 5 9 (162364032805901) true = box18909_5_gram222_right := by decide +kernel

private def box18909_5_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram222_left.bind (run row18909Orientation.signs 32 0x312032a5a293a971a397a95191a5a195a953a951a39791a5a195a953a352a971a951a39791a5a195a293a971a9519251a39791a5a195a971a951a195a971a951a195a971a195a971a951a195))).map Grid.toRows)
private def box18909_5_gram223_run0 : Option (Grid 12) := box18909_5_gram223_run0Rows.map Grid.ofRows
private theorem box18909_5_gram223_run0_eq : (box18909_5_gram222_left.bind (run row18909Orientation.signs 32 0x312032a5a293a971a397a95191a5a195a953a951a39791a5a195a953a352a971a951a39791a5a195a293a971a9519251a39791a5a195a971a951a195a971a951a195a971a195a971a951a195)) = box18909_5_gram223_run0 := by decide +kernel

private def box18909_5_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram223_run0.bind (run row18909Orientation.signs 6 0x312032a5a293a971a397a951))).map Grid.toRows)
private def box18909_5_gram223_run32 : Option (Grid 12) := box18909_5_gram223_run32Rows.map Grid.ofRows
private theorem box18909_5_gram223_run32_eq : (box18909_5_gram223_run0.bind (run row18909Orientation.signs 6 0x312032a5a293a971a397a951)) = box18909_5_gram223_run32 := by decide +kernel

private theorem box18909_5_gram223_run : box18909_5_gram222_left.bind (run row18909Orientation.signs 38 0x312032a5a293a971a397a95191a5a195a953a951a39791a5a195a953a352a971a951a39791a5a195a293a971a9519251a39791a5a195a971a951a195a971a951a195a971a195a971a951a195) = box18909_5_gram223_run32 :=
  run_from_eq row18909Orientation.signs 32 6 0x312032a5a293a971a397a95191a5a195a953a951a39791a5a195a953a352a971a951a39791a5a195a293a971a9519251a39791a5a195a971a951a195a971a951a195a971a195a971a951a195 box18909_5_gram223_run0_eq (box18909_5_gram223_run32_eq)

def box18909_5_gram223 : Tree 12 := .close 38 0x312032a5a293a971a397a95191a5a195a953a951a39791a5a195a953a352a971a951a39791a5a195a293a971a9519251a39791a5a195a971a951a195a971a951a195a971a195a971a951a195
private theorem box18909_5_gram223_checked : box18909_5_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram222_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram223_run (by decide +kernel)

private def box18909_5_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram222_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_5_gram224_run0 : Option (Grid 12) := box18909_5_gram224_run0Rows.map Grid.ofRows
private theorem box18909_5_gram224_run0_eq : (box18909_5_gram222_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_5_gram224_run0 := by decide +kernel

private theorem box18909_5_gram224_run : box18909_5_gram222_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_5_gram224_run0 :=
  box18909_5_gram224_run0_eq

def box18909_5_gram224 : Tree 12 := .close 2 0x31202195
private theorem box18909_5_gram224_checked : box18909_5_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram222_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram224_run (by decide +kernel)

def box18909_5_gram222 : Tree 12 := .split 0 0x0 5 9 (162364032805901) box18909_5_gram223 box18909_5_gram224
private theorem box18909_5_gram222_checked : box18909_5_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram221_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram222_run box18909_5_gram222_left_eq box18909_5_gram222_right_eq box18909_5_gram223_checked box18909_5_gram224_checked

private def box18909_5_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram221_right.bind (run row18909Orientation.signs 7 0x9251923121303210219595329231))).map Grid.toRows)
private def box18909_5_gram225_run0 : Option (Grid 12) := box18909_5_gram225_run0Rows.map Grid.ofRows
private theorem box18909_5_gram225_run0_eq : (box18909_5_gram221_right.bind (run row18909Orientation.signs 7 0x9251923121303210219595329231)) = box18909_5_gram225_run0 := by decide +kernel

private theorem box18909_5_gram225_run : box18909_5_gram221_right.bind (run row18909Orientation.signs 7 0x9251923121303210219595329231) = box18909_5_gram225_run0 :=
  box18909_5_gram225_run0_eq

def box18909_5_gram225 : Tree 12 := .close 7 0x9251923121303210219595329231
private theorem box18909_5_gram225_checked : box18909_5_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram221_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram225_run (by decide +kernel)

def box18909_5_gram221 : Tree 12 := .split 1 0xa951 3 9 (-71348030626669) box18909_5_gram222 box18909_5_gram225
theorem box18909_5_gram221_checked : box18909_5_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram220_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram221_run box18909_5_gram221_left_eq box18909_5_gram221_right_eq box18909_5_gram222_checked box18909_5_gram225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
