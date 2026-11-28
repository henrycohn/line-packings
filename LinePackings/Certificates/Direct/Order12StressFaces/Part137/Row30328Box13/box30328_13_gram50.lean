module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram2_right.bind (run row30328Orientation.signs 10 0x607265b775a672a66075a6b765b765a772a5ba75))).map Grid.toRows)
private def box30328_13_gram50_run0 : Option (Grid 12) := box30328_13_gram50_run0Rows.map Grid.ofRows
private theorem box30328_13_gram50_run0_eq : (box30328_13_gram2_right.bind (run row30328Orientation.signs 10 0x607265b775a672a66075a6b765b765a772a5ba75)) = box30328_13_gram50_run0 := by decide +kernel

private theorem box30328_13_gram50_run : box30328_13_gram2_right.bind (run row30328Orientation.signs 10 0x607265b775a672a66075a6b765b765a772a5ba75) = box30328_13_gram50_run0 :=
  box30328_13_gram50_run0_eq

private def box30328_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram50_run0 0 0 0 5 (67047317874557) false).map Grid.toRows)
private def box30328_13_gram50_left : Option (Grid 12) := box30328_13_gram50_leftRows.map Grid.ofRows
private theorem box30328_13_gram50_left_eq : splitChild? row30328Orientation.signs box30328_13_gram50_run0 0 0 0 5 (67047317874557) false = box30328_13_gram50_left := by decide +kernel

private def box30328_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram50_run0 0 0 0 5 (67047317874557) true).map Grid.toRows)
private def box30328_13_gram50_right : Option (Grid 12) := box30328_13_gram50_rightRows.map Grid.ofRows
private theorem box30328_13_gram50_right_eq : splitChild? row30328Orientation.signs box30328_13_gram50_run0 0 0 0 5 (67047317874557) true = box30328_13_gram50_right := by decide +kernel

private def box30328_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram50_left.bind (run row30328Orientation.signs 5 0x60756052502165702150))).map Grid.toRows)
private def box30328_13_gram51_run0 : Option (Grid 12) := box30328_13_gram51_run0Rows.map Grid.ofRows
private theorem box30328_13_gram51_run0_eq : (box30328_13_gram50_left.bind (run row30328Orientation.signs 5 0x60756052502165702150)) = box30328_13_gram51_run0 := by decide +kernel

private theorem box30328_13_gram51_run : box30328_13_gram50_left.bind (run row30328Orientation.signs 5 0x60756052502165702150) = box30328_13_gram51_run0 :=
  box30328_13_gram51_run0_eq

def box30328_13_gram51 : Tree 12 := .close 5 0x60756052502165702150
private theorem box30328_13_gram51_checked : box30328_13_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram51_run (by decide +kernel)

private def box30328_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram50_right.bind (run row30328Orientation.signs 3 0x605265706052))).map Grid.toRows)
private def box30328_13_gram52_run0 : Option (Grid 12) := box30328_13_gram52_run0Rows.map Grid.ofRows
private theorem box30328_13_gram52_run0_eq : (box30328_13_gram50_right.bind (run row30328Orientation.signs 3 0x605265706052)) = box30328_13_gram52_run0 := by decide +kernel

private theorem box30328_13_gram52_run : box30328_13_gram50_right.bind (run row30328Orientation.signs 3 0x605265706052) = box30328_13_gram52_run0 :=
  box30328_13_gram52_run0_eq

def box30328_13_gram52 : Tree 12 := .close 3 0x605265706052
private theorem box30328_13_gram52_checked : box30328_13_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram52_run (by decide +kernel)

def box30328_13_gram50 : Tree 12 := .split 10 0x607265b775a672a66075a6b765b765a772a5ba75 0 5 (67047317874557) box30328_13_gram51 box30328_13_gram52
theorem box30328_13_gram50_checked : box30328_13_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram50_run box30328_13_gram50_left_eq box30328_13_gram50_right_eq box30328_13_gram51_checked box30328_13_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
