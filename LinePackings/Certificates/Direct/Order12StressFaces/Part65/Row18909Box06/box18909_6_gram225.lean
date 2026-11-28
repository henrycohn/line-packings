module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram224_left.bind (run row18909Orientation.signs 1 0x9251))).map Grid.toRows)
private def box18909_6_gram225_run0 : Option (Grid 12) := box18909_6_gram225_run0Rows.map Grid.ofRows
private theorem box18909_6_gram225_run0_eq : (box18909_6_gram224_left.bind (run row18909Orientation.signs 1 0x9251)) = box18909_6_gram225_run0 := by decide +kernel

private theorem box18909_6_gram225_run : box18909_6_gram224_left.bind (run row18909Orientation.signs 1 0x9251) = box18909_6_gram225_run0 :=
  box18909_6_gram225_run0_eq

private def box18909_6_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram225_run0 0 0 3 9 (-71262113366556) false).map Grid.toRows)
private def box18909_6_gram225_left : Option (Grid 12) := box18909_6_gram225_leftRows.map Grid.ofRows
private theorem box18909_6_gram225_left_eq : splitChild? row18909Orientation.signs box18909_6_gram225_run0 0 0 3 9 (-71262113366556) false = box18909_6_gram225_left := by decide +kernel

private def box18909_6_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram225_run0 0 0 3 9 (-71262113366556) true).map Grid.toRows)
private def box18909_6_gram225_right : Option (Grid 12) := box18909_6_gram225_rightRows.map Grid.ofRows
private theorem box18909_6_gram225_right_eq : splitChild? row18909Orientation.signs box18909_6_gram225_run0 0 0 3 9 (-71262113366556) true = box18909_6_gram225_right := by decide +kernel

private theorem box18909_6_gram226_run : box18909_6_gram225_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram225_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram225_left

private def box18909_6_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram225_left 0 0 5 9 (162234802757094) false).map Grid.toRows)
private def box18909_6_gram226_left : Option (Grid 12) := box18909_6_gram226_leftRows.map Grid.ofRows
private theorem box18909_6_gram226_left_eq : splitChild? row18909Orientation.signs box18909_6_gram225_left 0 0 5 9 (162234802757094) false = box18909_6_gram226_left := by decide +kernel

private def box18909_6_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram225_left 0 0 5 9 (162234802757094) true).map Grid.toRows)
private def box18909_6_gram226_right : Option (Grid 12) := box18909_6_gram226_rightRows.map Grid.ofRows
private theorem box18909_6_gram226_right_eq : splitChild? row18909Orientation.signs box18909_6_gram225_left 0 0 5 9 (162234802757094) true = box18909_6_gram226_right := by decide +kernel

private def box18909_6_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram226_left.bind (run row18909Orientation.signs 32 0xa397a195a971a95191a5a195a971a95191a5a195a971a951a19591a5a971a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a951a195))).map Grid.toRows)
private def box18909_6_gram227_run0 : Option (Grid 12) := box18909_6_gram227_run0Rows.map Grid.ofRows
private theorem box18909_6_gram227_run0_eq : (box18909_6_gram226_left.bind (run row18909Orientation.signs 32 0xa397a195a971a95191a5a195a971a95191a5a195a971a951a19591a5a971a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a951a195)) = box18909_6_gram227_run0 := by decide +kernel

private def box18909_6_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram227_run0.bind (run row18909Orientation.signs 1 0xa397))).map Grid.toRows)
private def box18909_6_gram227_run32 : Option (Grid 12) := box18909_6_gram227_run32Rows.map Grid.ofRows
private theorem box18909_6_gram227_run32_eq : (box18909_6_gram227_run0.bind (run row18909Orientation.signs 1 0xa397)) = box18909_6_gram227_run32 := by decide +kernel

private theorem box18909_6_gram227_run : box18909_6_gram226_left.bind (run row18909Orientation.signs 33 0xa397a195a971a95191a5a195a971a95191a5a195a971a951a19591a5a971a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a951a195) = box18909_6_gram227_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0xa397a195a971a95191a5a195a971a95191a5a195a971a951a19591a5a971a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a951a195 box18909_6_gram227_run0_eq (box18909_6_gram227_run32_eq)

private def box18909_6_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram227_run32 0 0 1 9 (55202594319810) false).map Grid.toRows)
private def box18909_6_gram227_left : Option (Grid 12) := box18909_6_gram227_leftRows.map Grid.ofRows
private theorem box18909_6_gram227_left_eq : splitChild? row18909Orientation.signs box18909_6_gram227_run32 0 0 1 9 (55202594319810) false = box18909_6_gram227_left := by decide +kernel

private def box18909_6_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram227_run32 0 0 1 9 (55202594319810) true).map Grid.toRows)
private def box18909_6_gram227_right : Option (Grid 12) := box18909_6_gram227_rightRows.map Grid.ofRows
private theorem box18909_6_gram227_right_eq : splitChild? row18909Orientation.signs box18909_6_gram227_run32 0 0 1 9 (55202594319810) true = box18909_6_gram227_right := by decide +kernel

private def box18909_6_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram227_left.bind (run row18909Orientation.signs 7 0x91a5a973a352a2913291a9719251))).map Grid.toRows)
private def box18909_6_gram228_run0 : Option (Grid 12) := box18909_6_gram228_run0Rows.map Grid.ofRows
private theorem box18909_6_gram228_run0_eq : (box18909_6_gram227_left.bind (run row18909Orientation.signs 7 0x91a5a973a352a2913291a9719251)) = box18909_6_gram228_run0 := by decide +kernel

private theorem box18909_6_gram228_run : box18909_6_gram227_left.bind (run row18909Orientation.signs 7 0x91a5a973a352a2913291a9719251) = box18909_6_gram228_run0 :=
  box18909_6_gram228_run0_eq

def box18909_6_gram228 : Tree 12 := .close 7 0x91a5a973a352a2913291a9719251
private theorem box18909_6_gram228_checked : box18909_6_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram227_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram228_run (by decide +kernel)

private def box18909_6_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram227_right.bind (run row18909Orientation.signs 17 0xa352a291a9719251325153212130a39732a5a195a291a971a951a397a195a9519251))).map Grid.toRows)
private def box18909_6_gram229_run0 : Option (Grid 12) := box18909_6_gram229_run0Rows.map Grid.ofRows
private theorem box18909_6_gram229_run0_eq : (box18909_6_gram227_right.bind (run row18909Orientation.signs 17 0xa352a291a9719251325153212130a39732a5a195a291a971a951a397a195a9519251)) = box18909_6_gram229_run0 := by decide +kernel

private theorem box18909_6_gram229_run : box18909_6_gram227_right.bind (run row18909Orientation.signs 17 0xa352a291a9719251325153212130a39732a5a195a291a971a951a397a195a9519251) = box18909_6_gram229_run0 :=
  box18909_6_gram229_run0_eq

def box18909_6_gram229 : Tree 12 := .close 17 0xa352a291a9719251325153212130a39732a5a195a291a971a951a397a195a9519251
private theorem box18909_6_gram229_checked : box18909_6_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram227_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram229_run (by decide +kernel)

def box18909_6_gram227 : Tree 12 := .split 33 0xa397a195a971a95191a5a195a971a95191a5a195a971a951a19591a5a971a195a971a951a195a971a951a195a971a951a195a971a951a195a971a951a195a951a195 1 9 (55202594319810) box18909_6_gram228 box18909_6_gram229
private theorem box18909_6_gram227_checked : box18909_6_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram226_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram227_run box18909_6_gram227_left_eq box18909_6_gram227_right_eq box18909_6_gram228_checked box18909_6_gram229_checked

private def box18909_6_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram226_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_6_gram230_run0 : Option (Grid 12) := box18909_6_gram230_run0Rows.map Grid.ofRows
private theorem box18909_6_gram230_run0_eq : (box18909_6_gram226_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_6_gram230_run0 := by decide +kernel

private theorem box18909_6_gram230_run : box18909_6_gram226_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_6_gram230_run0 :=
  box18909_6_gram230_run0_eq

def box18909_6_gram230 : Tree 12 := .close 2 0x31202195
private theorem box18909_6_gram230_checked : box18909_6_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram226_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram230_run (by decide +kernel)

def box18909_6_gram226 : Tree 12 := .split 0 0x0 5 9 (162234802757094) box18909_6_gram227 box18909_6_gram230
private theorem box18909_6_gram226_checked : box18909_6_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram225_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram226_run box18909_6_gram226_left_eq box18909_6_gram226_right_eq box18909_6_gram227_checked box18909_6_gram230_checked

private def box18909_6_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram225_right.bind (run row18909Orientation.signs 7 0x9251923121303210219391323291))).map Grid.toRows)
private def box18909_6_gram231_run0 : Option (Grid 12) := box18909_6_gram231_run0Rows.map Grid.ofRows
private theorem box18909_6_gram231_run0_eq : (box18909_6_gram225_right.bind (run row18909Orientation.signs 7 0x9251923121303210219391323291)) = box18909_6_gram231_run0 := by decide +kernel

private theorem box18909_6_gram231_run : box18909_6_gram225_right.bind (run row18909Orientation.signs 7 0x9251923121303210219391323291) = box18909_6_gram231_run0 :=
  box18909_6_gram231_run0_eq

def box18909_6_gram231 : Tree 12 := .close 7 0x9251923121303210219391323291
private theorem box18909_6_gram231_checked : box18909_6_gram231.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram225_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram231_run (by decide +kernel)

def box18909_6_gram225 : Tree 12 := .split 1 0x9251 3 9 (-71262113366556) box18909_6_gram226 box18909_6_gram231
theorem box18909_6_gram225_checked : box18909_6_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram224_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram225_run box18909_6_gram225_left_eq box18909_6_gram225_right_eq box18909_6_gram226_checked box18909_6_gram231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
