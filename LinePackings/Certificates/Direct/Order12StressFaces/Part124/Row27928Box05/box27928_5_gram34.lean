module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds

/-! # Gram checks for row 27928 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_5_gram34_run : box27928_5_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_5_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_5_gram0_right

private def box27928_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram0_right 0 0 1 6 (75738094966649) false).map Grid.toRows)
private def box27928_5_gram34_left : Option (Grid 12) := box27928_5_gram34_leftRows.map Grid.ofRows
private theorem box27928_5_gram34_left_eq : splitChild? row27928Orientation.signs box27928_5_gram0_right 0 0 1 6 (75738094966649) false = box27928_5_gram34_left := by decide +kernel

private def box27928_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram0_right 0 0 1 6 (75738094966649) true).map Grid.toRows)
private def box27928_5_gram34_right : Option (Grid 12) := box27928_5_gram34_rightRows.map Grid.ofRows
private theorem box27928_5_gram34_right_eq : splitChild? row27928Orientation.signs box27928_5_gram0_right 0 0 1 6 (75738094966649) true = box27928_5_gram34_right := by decide +kernel

private theorem box27928_5_gram35_run : box27928_5_gram34_left.bind (run row27928Orientation.signs 0 0x0) = box27928_5_gram34_left :=
  run_from_zero row27928Orientation.signs 0 box27928_5_gram34_left

private def box27928_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram34_left 0 0 1 9 (160380393783412) false).map Grid.toRows)
private def box27928_5_gram35_left : Option (Grid 12) := box27928_5_gram35_leftRows.map Grid.ofRows
private theorem box27928_5_gram35_left_eq : splitChild? row27928Orientation.signs box27928_5_gram34_left 0 0 1 9 (160380393783412) false = box27928_5_gram35_left := by decide +kernel

private def box27928_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram34_left 0 0 1 9 (160380393783412) true).map Grid.toRows)
private def box27928_5_gram35_right : Option (Grid 12) := box27928_5_gram35_rightRows.map Grid.ofRows
private theorem box27928_5_gram35_right_eq : splitChild? row27928Orientation.signs box27928_5_gram34_left 0 0 1 9 (160380393783412) true = box27928_5_gram35_right := by decide +kernel

private def box27928_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram35_left.bind (run row27928Orientation.signs 10 0x9231321021939132321021933210329121909031))).map Grid.toRows)
private def box27928_5_gram36_run0 : Option (Grid 12) := box27928_5_gram36_run0Rows.map Grid.ofRows
private theorem box27928_5_gram36_run0_eq : (box27928_5_gram35_left.bind (run row27928Orientation.signs 10 0x9231321021939132321021933210329121909031)) = box27928_5_gram36_run0 := by decide +kernel

private theorem box27928_5_gram36_run : box27928_5_gram35_left.bind (run row27928Orientation.signs 10 0x9231321021939132321021933210329121909031) = box27928_5_gram36_run0 :=
  box27928_5_gram36_run0_eq

def box27928_5_gram36 : Tree 12 := .close 10 0x9231321021939132321021933210329121909031
private theorem box27928_5_gram36_checked : box27928_5_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27928_5_gram36_run (by decide +kernel)

private def box27928_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram35_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_5_gram37_run0 : Option (Grid 12) := box27928_5_gram37_run0Rows.map Grid.ofRows
private theorem box27928_5_gram37_run0_eq : (box27928_5_gram35_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_5_gram37_run0 := by decide +kernel

private theorem box27928_5_gram37_run : box27928_5_gram35_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_5_gram37_run0 :=
  box27928_5_gram37_run0_eq

def box27928_5_gram37 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_5_gram37_checked : box27928_5_gram37.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram37_run (by decide +kernel)

def box27928_5_gram35 : Tree 12 := .split 0 0x0 1 9 (160380393783412) box27928_5_gram36 box27928_5_gram37
private theorem box27928_5_gram35_checked : box27928_5_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram35_run box27928_5_gram35_left_eq box27928_5_gram35_right_eq box27928_5_gram36_checked box27928_5_gram37_checked

private def box27928_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram34_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_5_gram38_run0 : Option (Grid 12) := box27928_5_gram38_run0Rows.map Grid.ofRows
private theorem box27928_5_gram38_run0_eq : (box27928_5_gram34_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_5_gram38_run0 := by decide +kernel

private theorem box27928_5_gram38_run : box27928_5_gram34_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_5_gram38_run0 :=
  box27928_5_gram38_run0_eq

def box27928_5_gram38 : Tree 12 := .close 2 0x31202196
private theorem box27928_5_gram38_checked : box27928_5_gram38.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram38_run (by decide +kernel)

def box27928_5_gram34 : Tree 12 := .split 0 0x0 1 6 (75738094966649) box27928_5_gram35 box27928_5_gram38
theorem box27928_5_gram34_checked : box27928_5_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_5_gram34_run box27928_5_gram34_left_eq box27928_5_gram34_right_eq box27928_5_gram35_checked box27928_5_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
