module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box07.Bounds

/-! # Gram checks for row 27928 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_7_gram46_run : box27928_7_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_7_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_7_gram0_right

private def box27928_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram0_right 0 0 1 6 (75584523357233) false).map Grid.toRows)
private def box27928_7_gram46_left : Option (Grid 12) := box27928_7_gram46_leftRows.map Grid.ofRows
private theorem box27928_7_gram46_left_eq : splitChild? row27928Orientation.signs box27928_7_gram0_right 0 0 1 6 (75584523357233) false = box27928_7_gram46_left := by decide +kernel

private def box27928_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram0_right 0 0 1 6 (75584523357233) true).map Grid.toRows)
private def box27928_7_gram46_right : Option (Grid 12) := box27928_7_gram46_rightRows.map Grid.ofRows
private theorem box27928_7_gram46_right_eq : splitChild? row27928Orientation.signs box27928_7_gram0_right 0 0 1 6 (75584523357233) true = box27928_7_gram46_right := by decide +kernel

private theorem box27928_7_gram47_run : box27928_7_gram46_left.bind (run row27928Orientation.signs 0 0x0) = box27928_7_gram46_left :=
  run_from_zero row27928Orientation.signs 0 box27928_7_gram46_left

private def box27928_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram46_left 0 0 1 9 (160306529610061) false).map Grid.toRows)
private def box27928_7_gram47_left : Option (Grid 12) := box27928_7_gram47_leftRows.map Grid.ofRows
private theorem box27928_7_gram47_left_eq : splitChild? row27928Orientation.signs box27928_7_gram46_left 0 0 1 9 (160306529610061) false = box27928_7_gram47_left := by decide +kernel

private def box27928_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram46_left 0 0 1 9 (160306529610061) true).map Grid.toRows)
private def box27928_7_gram47_right : Option (Grid 12) := box27928_7_gram47_rightRows.map Grid.ofRows
private theorem box27928_7_gram47_right_eq : splitChild? row27928Orientation.signs box27928_7_gram46_left 0 0 1 9 (160306529610061) true = box27928_7_gram47_right := by decide +kernel

private def box27928_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram47_left.bind (run row27928Orientation.signs 14 0x91323291923132102193913232102193321021933210329121909031))).map Grid.toRows)
private def box27928_7_gram48_run0 : Option (Grid 12) := box27928_7_gram48_run0Rows.map Grid.ofRows
private theorem box27928_7_gram48_run0_eq : (box27928_7_gram47_left.bind (run row27928Orientation.signs 14 0x91323291923132102193913232102193321021933210329121909031)) = box27928_7_gram48_run0 := by decide +kernel

private theorem box27928_7_gram48_run : box27928_7_gram47_left.bind (run row27928Orientation.signs 14 0x91323291923132102193913232102193321021933210329121909031) = box27928_7_gram48_run0 :=
  box27928_7_gram48_run0_eq

def box27928_7_gram48 : Tree 12 := .close 14 0x91323291923132102193913232102193321021933210329121909031
private theorem box27928_7_gram48_checked : box27928_7_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box27928_7_gram48_run (by decide +kernel)

private def box27928_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram47_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_7_gram49_run0 : Option (Grid 12) := box27928_7_gram49_run0Rows.map Grid.ofRows
private theorem box27928_7_gram49_run0_eq : (box27928_7_gram47_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_7_gram49_run0 := by decide +kernel

private theorem box27928_7_gram49_run : box27928_7_gram47_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_7_gram49_run0 :=
  box27928_7_gram49_run0_eq

def box27928_7_gram49 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_7_gram49_checked : box27928_7_gram49.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram49_run (by decide +kernel)

def box27928_7_gram47 : Tree 12 := .split 0 0x0 1 9 (160306529610061) box27928_7_gram48 box27928_7_gram49
private theorem box27928_7_gram47_checked : box27928_7_gram47.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram47_run box27928_7_gram47_left_eq box27928_7_gram47_right_eq box27928_7_gram48_checked box27928_7_gram49_checked

private def box27928_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram46_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_7_gram50_run0 : Option (Grid 12) := box27928_7_gram50_run0Rows.map Grid.ofRows
private theorem box27928_7_gram50_run0_eq : (box27928_7_gram46_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_7_gram50_run0 := by decide +kernel

private theorem box27928_7_gram50_run : box27928_7_gram46_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_7_gram50_run0 :=
  box27928_7_gram50_run0_eq

def box27928_7_gram50 : Tree 12 := .close 2 0x31202196
private theorem box27928_7_gram50_checked : box27928_7_gram50.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram50_run (by decide +kernel)

def box27928_7_gram46 : Tree 12 := .split 0 0x0 1 6 (75584523357233) box27928_7_gram47 box27928_7_gram50
theorem box27928_7_gram46_checked : box27928_7_gram46.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_7_gram46_run box27928_7_gram46_left_eq box27928_7_gram46_right_eq box27928_7_gram47_checked box27928_7_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
