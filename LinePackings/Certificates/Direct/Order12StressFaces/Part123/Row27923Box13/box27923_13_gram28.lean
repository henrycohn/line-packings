module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box13.Bounds

/-! # Gram checks for row 27923 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_13_gram0_right.bind (run row27923Orientation.signs 5 0x21303210213032103275))).map Grid.toRows)
private def box27923_13_gram28_run0 : Option (Grid 12) := box27923_13_gram28_run0Rows.map Grid.ofRows
private theorem box27923_13_gram28_run0_eq : (box27923_13_gram0_right.bind (run row27923Orientation.signs 5 0x21303210213032103275)) = box27923_13_gram28_run0 := by decide +kernel

private theorem box27923_13_gram28_run : box27923_13_gram0_right.bind (run row27923Orientation.signs 5 0x21303210213032103275) = box27923_13_gram28_run0 :=
  box27923_13_gram28_run0_eq

private def box27923_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_13_gram28_run0 0 0 1 7 (-69094767432258) false).map Grid.toRows)
private def box27923_13_gram28_left : Option (Grid 12) := box27923_13_gram28_leftRows.map Grid.ofRows
private theorem box27923_13_gram28_left_eq : splitChild? row27923Orientation.signs box27923_13_gram28_run0 0 0 1 7 (-69094767432258) false = box27923_13_gram28_left := by decide +kernel

private def box27923_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_13_gram28_run0 0 0 1 7 (-69094767432258) true).map Grid.toRows)
private def box27923_13_gram28_right : Option (Grid 12) := box27923_13_gram28_rightRows.map Grid.ofRows
private theorem box27923_13_gram28_right_eq : splitChild? row27923Orientation.signs box27923_13_gram28_run0 0 0 1 7 (-69094767432258) true = box27923_13_gram28_right := by decide +kernel

private def box27923_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_13_gram28_left.bind (run row27923Orientation.signs 4 0x3210217332717321))).map Grid.toRows)
private def box27923_13_gram29_run0 : Option (Grid 12) := box27923_13_gram29_run0Rows.map Grid.ofRows
private theorem box27923_13_gram29_run0_eq : (box27923_13_gram28_left.bind (run row27923Orientation.signs 4 0x3210217332717321)) = box27923_13_gram29_run0 := by decide +kernel

private theorem box27923_13_gram29_run : box27923_13_gram28_left.bind (run row27923Orientation.signs 4 0x3210217332717321) = box27923_13_gram29_run0 :=
  box27923_13_gram29_run0_eq

def box27923_13_gram29 : Tree 12 := .close 4 0x3210217332717321
private theorem box27923_13_gram29_checked : box27923_13_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27923_13_gram29_run (by decide +kernel)

private def box27923_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_13_gram28_right.bind (run row27923Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27923_13_gram30_run0 : Option (Grid 12) := box27923_13_gram30_run0Rows.map Grid.ofRows
private theorem box27923_13_gram30_run0_eq : (box27923_13_gram28_right.bind (run row27923Orientation.signs 2 0x51745471)) = box27923_13_gram30_run0 := by decide +kernel

private theorem box27923_13_gram30_run : box27923_13_gram28_right.bind (run row27923Orientation.signs 2 0x51745471) = box27923_13_gram30_run0 :=
  box27923_13_gram30_run0_eq

def box27923_13_gram30 : Tree 12 := .close 2 0x51745471
private theorem box27923_13_gram30_checked : box27923_13_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27923_13_gram30_run (by decide +kernel)

def box27923_13_gram28 : Tree 12 := .split 5 0x21303210213032103275 1 7 (-69094767432258) box27923_13_gram29 box27923_13_gram30
theorem box27923_13_gram28_checked : box27923_13_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_13_gram28_run box27923_13_gram28_left_eq box27923_13_gram28_right_eq box27923_13_gram29_checked box27923_13_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
