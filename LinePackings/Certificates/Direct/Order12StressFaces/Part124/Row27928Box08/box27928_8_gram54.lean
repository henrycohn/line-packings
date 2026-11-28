module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.Bounds

/-! # Gram checks for row 27928 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_8_gram54_run : box27928_8_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_8_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_8_gram0_right

private def box27928_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram0_right 0 0 1 6 (75549426787121) false).map Grid.toRows)
private def box27928_8_gram54_left : Option (Grid 12) := box27928_8_gram54_leftRows.map Grid.ofRows
private theorem box27928_8_gram54_left_eq : splitChild? row27928Orientation.signs box27928_8_gram0_right 0 0 1 6 (75549426787121) false = box27928_8_gram54_left := by decide +kernel

private def box27928_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram0_right 0 0 1 6 (75549426787121) true).map Grid.toRows)
private def box27928_8_gram54_right : Option (Grid 12) := box27928_8_gram54_rightRows.map Grid.ofRows
private theorem box27928_8_gram54_right_eq : splitChild? row27928Orientation.signs box27928_8_gram0_right 0 0 1 6 (75549426787121) true = box27928_8_gram54_right := by decide +kernel

private theorem box27928_8_gram55_run : box27928_8_gram54_left.bind (run row27928Orientation.signs 0 0x0) = box27928_8_gram54_left :=
  run_from_zero row27928Orientation.signs 0 box27928_8_gram54_left

private def box27928_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram54_left 0 0 1 9 (159923397321838) false).map Grid.toRows)
private def box27928_8_gram55_left : Option (Grid 12) := box27928_8_gram55_leftRows.map Grid.ofRows
private theorem box27928_8_gram55_left_eq : splitChild? row27928Orientation.signs box27928_8_gram54_left 0 0 1 9 (159923397321838) false = box27928_8_gram55_left := by decide +kernel

private def box27928_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram54_left 0 0 1 9 (159923397321838) true).map Grid.toRows)
private def box27928_8_gram55_right : Option (Grid 12) := box27928_8_gram55_rightRows.map Grid.ofRows
private theorem box27928_8_gram55_right_eq : splitChild? row27928Orientation.signs box27928_8_gram54_left 0 0 1 9 (159923397321838) true = box27928_8_gram55_right := by decide +kernel

private def box27928_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram55_left.bind (run row27928Orientation.signs 4 0x3210329121909031))).map Grid.toRows)
private def box27928_8_gram56_run0 : Option (Grid 12) := box27928_8_gram56_run0Rows.map Grid.ofRows
private theorem box27928_8_gram56_run0_eq : (box27928_8_gram55_left.bind (run row27928Orientation.signs 4 0x3210329121909031)) = box27928_8_gram56_run0 := by decide +kernel

private theorem box27928_8_gram56_run : box27928_8_gram55_left.bind (run row27928Orientation.signs 4 0x3210329121909031) = box27928_8_gram56_run0 :=
  box27928_8_gram56_run0_eq

private def box27928_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram56_run0 0 0 1 6 (48890230592606) false).map Grid.toRows)
private def box27928_8_gram56_left : Option (Grid 12) := box27928_8_gram56_leftRows.map Grid.ofRows
private theorem box27928_8_gram56_left_eq : splitChild? row27928Orientation.signs box27928_8_gram56_run0 0 0 1 6 (48890230592606) false = box27928_8_gram56_left := by decide +kernel

private def box27928_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram56_run0 0 0 1 6 (48890230592606) true).map Grid.toRows)
private def box27928_8_gram56_right : Option (Grid 12) := box27928_8_gram56_rightRows.map Grid.ofRows
private theorem box27928_8_gram56_right_eq : splitChild? row27928Orientation.signs box27928_8_gram56_run0 0 0 1 6 (48890230592606) true = box27928_8_gram56_right := by decide +kernel

private theorem box27928_8_gram57_run : box27928_8_gram56_left.bind (run row27928Orientation.signs 0 0x0) = box27928_8_gram56_left :=
  run_from_zero row27928Orientation.signs 0 box27928_8_gram56_left

private def box27928_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram56_left 0 0 1 9 (137695204367852) false).map Grid.toRows)
private def box27928_8_gram57_left : Option (Grid 12) := box27928_8_gram57_leftRows.map Grid.ofRows
private theorem box27928_8_gram57_left_eq : splitChild? row27928Orientation.signs box27928_8_gram56_left 0 0 1 9 (137695204367852) false = box27928_8_gram57_left := by decide +kernel

private def box27928_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram56_left 0 0 1 9 (137695204367852) true).map Grid.toRows)
private def box27928_8_gram57_right : Option (Grid 12) := box27928_8_gram57_rightRows.map Grid.ofRows
private theorem box27928_8_gram57_right_eq : splitChild? row27928Orientation.signs box27928_8_gram56_left 0 0 1 9 (137695204367852) true = box27928_8_gram57_right := by decide +kernel

private def box27928_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram57_left.bind (run row27928Orientation.signs 12 0x932132102193913292313210219332102130321032912190))).map Grid.toRows)
private def box27928_8_gram58_run0 : Option (Grid 12) := box27928_8_gram58_run0Rows.map Grid.ofRows
private theorem box27928_8_gram58_run0_eq : (box27928_8_gram57_left.bind (run row27928Orientation.signs 12 0x932132102193913292313210219332102130321032912190)) = box27928_8_gram58_run0 := by decide +kernel

private theorem box27928_8_gram58_run : box27928_8_gram57_left.bind (run row27928Orientation.signs 12 0x932132102193913292313210219332102130321032912190) = box27928_8_gram58_run0 :=
  box27928_8_gram58_run0_eq

def box27928_8_gram58 : Tree 12 := .close 12 0x932132102193913292313210219332102130321032912190
private theorem box27928_8_gram58_checked : box27928_8_gram58.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram58_run (by decide +kernel)

private def box27928_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram57_right.bind (run row27928Orientation.signs 4 0x9321321021962193))).map Grid.toRows)
private def box27928_8_gram59_run0 : Option (Grid 12) := box27928_8_gram59_run0Rows.map Grid.ofRows
private theorem box27928_8_gram59_run0_eq : (box27928_8_gram57_right.bind (run row27928Orientation.signs 4 0x9321321021962193)) = box27928_8_gram59_run0 := by decide +kernel

private theorem box27928_8_gram59_run : box27928_8_gram57_right.bind (run row27928Orientation.signs 4 0x9321321021962193) = box27928_8_gram59_run0 :=
  box27928_8_gram59_run0_eq

def box27928_8_gram59 : Tree 12 := .close 4 0x9321321021962193
private theorem box27928_8_gram59_checked : box27928_8_gram59.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram59_run (by decide +kernel)

def box27928_8_gram57 : Tree 12 := .split 0 0x0 1 9 (137695204367852) box27928_8_gram58 box27928_8_gram59
private theorem box27928_8_gram57_checked : box27928_8_gram57.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram57_run box27928_8_gram57_left_eq box27928_8_gram57_right_eq box27928_8_gram58_checked box27928_8_gram59_checked

private def box27928_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram56_right.bind (run row27928Orientation.signs 5 0x92102196219391629261))).map Grid.toRows)
private def box27928_8_gram60_run0 : Option (Grid 12) := box27928_8_gram60_run0Rows.map Grid.ofRows
private theorem box27928_8_gram60_run0_eq : (box27928_8_gram56_right.bind (run row27928Orientation.signs 5 0x92102196219391629261)) = box27928_8_gram60_run0 := by decide +kernel

private theorem box27928_8_gram60_run : box27928_8_gram56_right.bind (run row27928Orientation.signs 5 0x92102196219391629261) = box27928_8_gram60_run0 :=
  box27928_8_gram60_run0_eq

def box27928_8_gram60 : Tree 12 := .close 5 0x92102196219391629261
private theorem box27928_8_gram60_checked : box27928_8_gram60.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram60_run (by decide +kernel)

def box27928_8_gram56 : Tree 12 := .split 4 0x3210329121909031 1 6 (48890230592606) box27928_8_gram57 box27928_8_gram60
private theorem box27928_8_gram56_checked : box27928_8_gram56.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram55_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram56_run box27928_8_gram56_left_eq box27928_8_gram56_right_eq box27928_8_gram57_checked box27928_8_gram60_checked

private def box27928_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram55_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_8_gram61_run0 : Option (Grid 12) := box27928_8_gram61_run0Rows.map Grid.ofRows
private theorem box27928_8_gram61_run0_eq : (box27928_8_gram55_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_8_gram61_run0 := by decide +kernel

private theorem box27928_8_gram61_run : box27928_8_gram55_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_8_gram61_run0 :=
  box27928_8_gram61_run0_eq

def box27928_8_gram61 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_8_gram61_checked : box27928_8_gram61.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram61_run (by decide +kernel)

def box27928_8_gram55 : Tree 12 := .split 0 0x0 1 9 (159923397321838) box27928_8_gram56 box27928_8_gram61
private theorem box27928_8_gram55_checked : box27928_8_gram55.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram55_run box27928_8_gram55_left_eq box27928_8_gram55_right_eq box27928_8_gram56_checked box27928_8_gram61_checked

private def box27928_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram54_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_8_gram62_run0 : Option (Grid 12) := box27928_8_gram62_run0Rows.map Grid.ofRows
private theorem box27928_8_gram62_run0_eq : (box27928_8_gram54_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_8_gram62_run0 := by decide +kernel

private theorem box27928_8_gram62_run : box27928_8_gram54_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_8_gram62_run0 :=
  box27928_8_gram62_run0_eq

def box27928_8_gram62 : Tree 12 := .close 2 0x31202196
private theorem box27928_8_gram62_checked : box27928_8_gram62.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram62_run (by decide +kernel)

def box27928_8_gram54 : Tree 12 := .split 0 0x0 1 6 (75549426787121) box27928_8_gram55 box27928_8_gram62
theorem box27928_8_gram54_checked : box27928_8_gram54.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram54_run box27928_8_gram54_left_eq box27928_8_gram54_right_eq box27928_8_gram55_checked box27928_8_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
