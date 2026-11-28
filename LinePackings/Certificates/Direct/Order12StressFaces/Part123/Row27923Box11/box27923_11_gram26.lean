module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.Bounds

/-! # Gram checks for row 27923 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27923_11_gram26_run : box27923_11_gram0_right.bind (run row27923Orientation.signs 0 0x0) = box27923_11_gram0_right :=
  run_from_zero row27923Orientation.signs 0 box27923_11_gram0_right

private def box27923_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_11_gram0_right 0 0 1 7 (-68926505179130) false).map Grid.toRows)
private def box27923_11_gram26_left : Option (Grid 12) := box27923_11_gram26_leftRows.map Grid.ofRows
private theorem box27923_11_gram26_left_eq : splitChild? row27923Orientation.signs box27923_11_gram0_right 0 0 1 7 (-68926505179130) false = box27923_11_gram26_left := by decide +kernel

private def box27923_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_11_gram0_right 0 0 1 7 (-68926505179130) true).map Grid.toRows)
private def box27923_11_gram26_right : Option (Grid 12) := box27923_11_gram26_rightRows.map Grid.ofRows
private theorem box27923_11_gram26_right_eq : splitChild? row27923Orientation.signs box27923_11_gram0_right 0 0 1 7 (-68926505179130) true = box27923_11_gram26_right := by decide +kernel

private def box27923_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_11_gram26_left.bind (run row27923Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27923_11_gram27_run0 : Option (Grid 12) := box27923_11_gram27_run0Rows.map Grid.ofRows
private theorem box27923_11_gram27_run0_eq : (box27923_11_gram26_left.bind (run row27923Orientation.signs 2 0x31203271)) = box27923_11_gram27_run0 := by decide +kernel

private theorem box27923_11_gram27_run : box27923_11_gram26_left.bind (run row27923Orientation.signs 2 0x31203271) = box27923_11_gram27_run0 :=
  box27923_11_gram27_run0_eq

def box27923_11_gram27 : Tree 12 := .close 2 0x31203271
private theorem box27923_11_gram27_checked : box27923_11_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box27923_11_gram27_run (by decide +kernel)

private def box27923_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_11_gram26_right.bind (run row27923Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27923_11_gram28_run0 : Option (Grid 12) := box27923_11_gram28_run0Rows.map Grid.ofRows
private theorem box27923_11_gram28_run0_eq : (box27923_11_gram26_right.bind (run row27923Orientation.signs 2 0x51745471)) = box27923_11_gram28_run0 := by decide +kernel

private theorem box27923_11_gram28_run : box27923_11_gram26_right.bind (run row27923Orientation.signs 2 0x51745471) = box27923_11_gram28_run0 :=
  box27923_11_gram28_run0_eq

def box27923_11_gram28 : Tree 12 := .close 2 0x51745471
private theorem box27923_11_gram28_checked : box27923_11_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box27923_11_gram28_run (by decide +kernel)

def box27923_11_gram26 : Tree 12 := .split 0 0x0 1 7 (-68926505179130) box27923_11_gram27 box27923_11_gram28
theorem box27923_11_gram26_checked : box27923_11_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27923_11_gram26_run box27923_11_gram26_left_eq box27923_11_gram26_right_eq box27923_11_gram27_checked box27923_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
