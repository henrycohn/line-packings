module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.Bounds

/-! # Gram checks for row 27928 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_6_gram44_run : box27928_6_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_6_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_6_gram0_right

private def box27928_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram0_right 0 0 1 6 (75618920264602) false).map Grid.toRows)
private def box27928_6_gram44_left : Option (Grid 12) := box27928_6_gram44_leftRows.map Grid.ofRows
private theorem box27928_6_gram44_left_eq : splitChild? row27928Orientation.signs box27928_6_gram0_right 0 0 1 6 (75618920264602) false = box27928_6_gram44_left := by decide +kernel

private def box27928_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram0_right 0 0 1 6 (75618920264602) true).map Grid.toRows)
private def box27928_6_gram44_right : Option (Grid 12) := box27928_6_gram44_rightRows.map Grid.ofRows
private theorem box27928_6_gram44_right_eq : splitChild? row27928Orientation.signs box27928_6_gram0_right 0 0 1 6 (75618920264602) true = box27928_6_gram44_right := by decide +kernel

private theorem box27928_6_gram45_run : box27928_6_gram44_left.bind (run row27928Orientation.signs 0 0x0) = box27928_6_gram44_left :=
  run_from_zero row27928Orientation.signs 0 box27928_6_gram44_left

private def box27928_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram44_left 0 0 1 9 (160681018891471) false).map Grid.toRows)
private def box27928_6_gram45_left : Option (Grid 12) := box27928_6_gram45_leftRows.map Grid.ofRows
private theorem box27928_6_gram45_left_eq : splitChild? row27928Orientation.signs box27928_6_gram44_left 0 0 1 9 (160681018891471) false = box27928_6_gram45_left := by decide +kernel

private def box27928_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram44_left 0 0 1 9 (160681018891471) true).map Grid.toRows)
private def box27928_6_gram45_right : Option (Grid 12) := box27928_6_gram45_rightRows.map Grid.ofRows
private theorem box27928_6_gram45_right_eq : splitChild? row27928Orientation.signs box27928_6_gram44_left 0 0 1 9 (160681018891471) true = box27928_6_gram45_right := by decide +kernel

private def box27928_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram45_left.bind (run row27928Orientation.signs 9 0x219332102193321021933210329121909031))).map Grid.toRows)
private def box27928_6_gram46_run0 : Option (Grid 12) := box27928_6_gram46_run0Rows.map Grid.ofRows
private theorem box27928_6_gram46_run0_eq : (box27928_6_gram45_left.bind (run row27928Orientation.signs 9 0x219332102193321021933210329121909031)) = box27928_6_gram46_run0 := by decide +kernel

private theorem box27928_6_gram46_run : box27928_6_gram45_left.bind (run row27928Orientation.signs 9 0x219332102193321021933210329121909031) = box27928_6_gram46_run0 :=
  box27928_6_gram46_run0_eq

def box27928_6_gram46 : Tree 12 := .close 9 0x219332102193321021933210329121909031
private theorem box27928_6_gram46_checked : box27928_6_gram46.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram46_run (by decide +kernel)

private def box27928_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram45_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_6_gram47_run0 : Option (Grid 12) := box27928_6_gram47_run0Rows.map Grid.ofRows
private theorem box27928_6_gram47_run0_eq : (box27928_6_gram45_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_6_gram47_run0 := by decide +kernel

private theorem box27928_6_gram47_run : box27928_6_gram45_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_6_gram47_run0 :=
  box27928_6_gram47_run0_eq

def box27928_6_gram47 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_6_gram47_checked : box27928_6_gram47.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram47_run (by decide +kernel)

def box27928_6_gram45 : Tree 12 := .split 0 0x0 1 9 (160681018891471) box27928_6_gram46 box27928_6_gram47
private theorem box27928_6_gram45_checked : box27928_6_gram45.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram45_run box27928_6_gram45_left_eq box27928_6_gram45_right_eq box27928_6_gram46_checked box27928_6_gram47_checked

private def box27928_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram44_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_6_gram48_run0 : Option (Grid 12) := box27928_6_gram48_run0Rows.map Grid.ofRows
private theorem box27928_6_gram48_run0_eq : (box27928_6_gram44_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_6_gram48_run0 := by decide +kernel

private theorem box27928_6_gram48_run : box27928_6_gram44_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_6_gram48_run0 :=
  box27928_6_gram48_run0_eq

def box27928_6_gram48 : Tree 12 := .close 2 0x31202196
private theorem box27928_6_gram48_checked : box27928_6_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram48_run (by decide +kernel)

def box27928_6_gram44 : Tree 12 := .split 0 0x0 1 6 (75618920264602) box27928_6_gram45 box27928_6_gram48
theorem box27928_6_gram44_checked : box27928_6_gram44.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram44_run box27928_6_gram44_left_eq box27928_6_gram44_right_eq box27928_6_gram45_checked box27928_6_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
