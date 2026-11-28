module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram2_right.bind (run row30328Orientation.signs 3 0x65b775a665a7))).map Grid.toRows)
private def box30328_14_gram56_run0 : Option (Grid 12) := box30328_14_gram56_run0Rows.map Grid.ofRows
private theorem box30328_14_gram56_run0_eq : (box30328_14_gram2_right.bind (run row30328Orientation.signs 3 0x65b775a665a7)) = box30328_14_gram56_run0 := by decide +kernel

private theorem box30328_14_gram56_run : box30328_14_gram2_right.bind (run row30328Orientation.signs 3 0x65b775a665a7) = box30328_14_gram56_run0 :=
  box30328_14_gram56_run0_eq

private def box30328_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram56_run0 0 0 0 5 (67499614214712) false).map Grid.toRows)
private def box30328_14_gram56_left : Option (Grid 12) := box30328_14_gram56_leftRows.map Grid.ofRows
private theorem box30328_14_gram56_left_eq : splitChild? row30328Orientation.signs box30328_14_gram56_run0 0 0 0 5 (67499614214712) false = box30328_14_gram56_left := by decide +kernel

private def box30328_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram56_run0 0 0 0 5 (67499614214712) true).map Grid.toRows)
private def box30328_14_gram56_right : Option (Grid 12) := box30328_14_gram56_rightRows.map Grid.ofRows
private theorem box30328_14_gram56_right_eq : splitChild? row30328Orientation.signs box30328_14_gram56_run0 0 0 0 5 (67499614214712) true = box30328_14_gram56_right := by decide +kernel

private def box30328_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram56_left.bind (run row30328Orientation.signs 6 0x765065206075605250212150))).map Grid.toRows)
private def box30328_14_gram57_run0 : Option (Grid 12) := box30328_14_gram57_run0Rows.map Grid.ofRows
private theorem box30328_14_gram57_run0_eq : (box30328_14_gram56_left.bind (run row30328Orientation.signs 6 0x765065206075605250212150)) = box30328_14_gram57_run0 := by decide +kernel

private theorem box30328_14_gram57_run : box30328_14_gram56_left.bind (run row30328Orientation.signs 6 0x765065206075605250212150) = box30328_14_gram57_run0 :=
  box30328_14_gram57_run0_eq

def box30328_14_gram57 : Tree 12 := .close 6 0x765065206075605250212150
private theorem box30328_14_gram57_checked : box30328_14_gram57.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram57_run (by decide +kernel)

private def box30328_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram56_right.bind (run row30328Orientation.signs 4 0x6052657060756052))).map Grid.toRows)
private def box30328_14_gram58_run0 : Option (Grid 12) := box30328_14_gram58_run0Rows.map Grid.ofRows
private theorem box30328_14_gram58_run0_eq : (box30328_14_gram56_right.bind (run row30328Orientation.signs 4 0x6052657060756052)) = box30328_14_gram58_run0 := by decide +kernel

private theorem box30328_14_gram58_run : box30328_14_gram56_right.bind (run row30328Orientation.signs 4 0x6052657060756052) = box30328_14_gram58_run0 :=
  box30328_14_gram58_run0_eq

def box30328_14_gram58 : Tree 12 := .close 4 0x6052657060756052
private theorem box30328_14_gram58_checked : box30328_14_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram58_run (by decide +kernel)

def box30328_14_gram56 : Tree 12 := .split 3 0x65b775a665a7 0 5 (67499614214712) box30328_14_gram57 box30328_14_gram58
theorem box30328_14_gram56_checked : box30328_14_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram56_run box30328_14_gram56_left_eq box30328_14_gram56_right_eq box30328_14_gram57_checked box30328_14_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
