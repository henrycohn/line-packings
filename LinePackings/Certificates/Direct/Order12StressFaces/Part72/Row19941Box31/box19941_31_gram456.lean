module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram212_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_31_gram456_run0 : Option (Grid 12) := box19941_31_gram456_run0Rows.map Grid.ofRows
private theorem box19941_31_gram456_run0_eq : (box19941_31_gram212_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_31_gram456_run0 := by decide +kernel

private theorem box19941_31_gram456_run : box19941_31_gram212_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_31_gram456_run0 :=
  box19941_31_gram456_run0_eq

private def box19941_31_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram456_run0 0 0 1 11 (75244292508352) false).map Grid.toRows)
private def box19941_31_gram456_left : Option (Grid 12) := box19941_31_gram456_leftRows.map Grid.ofRows
private theorem box19941_31_gram456_left_eq : splitChild? row19941Orientation.signs box19941_31_gram456_run0 0 0 1 11 (75244292508352) false = box19941_31_gram456_left := by decide +kernel

private def box19941_31_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram456_run0 0 0 1 11 (75244292508352) true).map Grid.toRows)
private def box19941_31_gram456_right : Option (Grid 12) := box19941_31_gram456_rightRows.map Grid.ofRows
private theorem box19941_31_gram456_right_eq : splitChild? row19941Orientation.signs box19941_31_gram456_run0 0 0 1 11 (75244292508352) true = box19941_31_gram456_right := by decide +kernel

private def box19941_31_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram456_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031))).map Grid.toRows)
private def box19941_31_gram457_run0 : Option (Grid 12) := box19941_31_gram457_run0Rows.map Grid.ofRows
private theorem box19941_31_gram457_run0_eq : (box19941_31_gram456_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031)) = box19941_31_gram457_run0 := by decide +kernel

private theorem box19941_31_gram457_run : box19941_31_gram456_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031) = box19941_31_gram457_run0 :=
  box19941_31_gram457_run0_eq

def box19941_31_gram457 : Tree 12 := .close 4 0x10b3b052b231b031
private theorem box19941_31_gram457_checked : box19941_31_gram457.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram456_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram457_run (by decide +kernel)

private def box19941_31_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram456_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_31_gram458_run0 : Option (Grid 12) := box19941_31_gram458_run0Rows.map Grid.ofRows
private theorem box19941_31_gram458_run0_eq : (box19941_31_gram456_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_31_gram458_run0 := by decide +kernel

private theorem box19941_31_gram458_run : box19941_31_gram456_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_31_gram458_run0 :=
  box19941_31_gram458_run0_eq

private def box19941_31_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram458_run0 0 0 4 11 (75244292508352) false).map Grid.toRows)
private def box19941_31_gram458_left : Option (Grid 12) := box19941_31_gram458_leftRows.map Grid.ofRows
private theorem box19941_31_gram458_left_eq : splitChild? row19941Orientation.signs box19941_31_gram458_run0 0 0 4 11 (75244292508352) false = box19941_31_gram458_left := by decide +kernel

private def box19941_31_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram458_run0 0 0 4 11 (75244292508352) true).map Grid.toRows)
private def box19941_31_gram458_right : Option (Grid 12) := box19941_31_gram458_rightRows.map Grid.ofRows
private theorem box19941_31_gram458_right_eq : splitChild? row19941Orientation.signs box19941_31_gram458_run0 0 0 4 11 (75244292508352) true = box19941_31_gram458_right := by decide +kernel

private def box19941_31_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram458_left.bind (run row19941Orientation.signs 23 0x5362653253416320321054ba43ba21b5a5b3b453b253b341a341534143b5a5b454b3b34143b5543143baa1b454b1))).map Grid.toRows)
private def box19941_31_gram459_run0 : Option (Grid 12) := box19941_31_gram459_run0Rows.map Grid.ofRows
private theorem box19941_31_gram459_run0_eq : (box19941_31_gram458_left.bind (run row19941Orientation.signs 23 0x5362653253416320321054ba43ba21b5a5b3b453b253b341a341534143b5a5b454b3b34143b5543143baa1b454b1)) = box19941_31_gram459_run0 := by decide +kernel

private theorem box19941_31_gram459_run : box19941_31_gram458_left.bind (run row19941Orientation.signs 23 0x5362653253416320321054ba43ba21b5a5b3b453b253b341a341534143b5a5b454b3b34143b5543143baa1b454b1) = box19941_31_gram459_run0 :=
  box19941_31_gram459_run0_eq

def box19941_31_gram459 : Tree 12 := .close 23 0x5362653253416320321054ba43ba21b5a5b3b453b253b341a341534143b5a5b454b3b34143b5543143baa1b454b1
private theorem box19941_31_gram459_checked : box19941_31_gram459.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram458_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram459_run (by decide +kernel)

private theorem box19941_31_gram460_run : box19941_31_gram458_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram458_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram458_right

private def box19941_31_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram458_right 0 0 3 11 (-52835198318172) false).map Grid.toRows)
private def box19941_31_gram460_left : Option (Grid 12) := box19941_31_gram460_leftRows.map Grid.ofRows
private theorem box19941_31_gram460_left_eq : splitChild? row19941Orientation.signs box19941_31_gram458_right 0 0 3 11 (-52835198318172) false = box19941_31_gram460_left := by decide +kernel

private def box19941_31_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram458_right 0 0 3 11 (-52835198318172) true).map Grid.toRows)
private def box19941_31_gram460_right : Option (Grid 12) := box19941_31_gram460_rightRows.map Grid.ofRows
private theorem box19941_31_gram460_right_eq : splitChild? row19941Orientation.signs box19941_31_gram458_right 0 0 3 11 (-52835198318172) true = box19941_31_gram460_right := by decide +kernel

private theorem box19941_31_gram461_run : box19941_31_gram460_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram460_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram460_left

private def box19941_31_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram460_left 0 0 1 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram461_left : Option (Grid 12) := box19941_31_gram461_leftRows.map Grid.ofRows
private theorem box19941_31_gram461_left_eq : splitChild? row19941Orientation.signs box19941_31_gram460_left 0 0 1 11 (97653386698533) false = box19941_31_gram461_left := by decide +kernel

private def box19941_31_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram460_left 0 0 1 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram461_right : Option (Grid 12) := box19941_31_gram461_rightRows.map Grid.ofRows
private theorem box19941_31_gram461_right_eq : splitChild? row19941Orientation.signs box19941_31_gram460_left 0 0 1 11 (97653386698533) true = box19941_31_gram461_right := by decide +kernel

private def box19941_31_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram461_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram462_run0 : Option (Grid 12) := box19941_31_gram462_run0Rows.map Grid.ofRows
private theorem box19941_31_gram462_run0_eq : (box19941_31_gram461_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram462_run0 := by decide +kernel

private theorem box19941_31_gram462_run : box19941_31_gram461_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram462_run0 :=
  box19941_31_gram462_run0_eq

def box19941_31_gram462 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram462_checked : box19941_31_gram462.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram461_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram462_run (by decide +kernel)

private def box19941_31_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram461_right.bind (run row19941Orientation.signs 21 0xb362b632b671b231b721723021306320321021b5b683b253536265326320321021b5b253605250b1b251))).map Grid.toRows)
private def box19941_31_gram463_run0 : Option (Grid 12) := box19941_31_gram463_run0Rows.map Grid.ofRows
private theorem box19941_31_gram463_run0_eq : (box19941_31_gram461_right.bind (run row19941Orientation.signs 21 0xb362b632b671b231b721723021306320321021b5b683b253536265326320321021b5b253605250b1b251)) = box19941_31_gram463_run0 := by decide +kernel

private theorem box19941_31_gram463_run : box19941_31_gram461_right.bind (run row19941Orientation.signs 21 0xb362b632b671b231b721723021306320321021b5b683b253536265326320321021b5b253605250b1b251) = box19941_31_gram463_run0 :=
  box19941_31_gram463_run0_eq

def box19941_31_gram463 : Tree 12 := .close 21 0xb362b632b671b231b721723021306320321021b5b683b253536265326320321021b5b253605250b1b251
private theorem box19941_31_gram463_checked : box19941_31_gram463.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram461_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram463_run (by decide +kernel)

def box19941_31_gram461 : Tree 12 := .split 0 0x0 1 11 (97653386698533) box19941_31_gram462 box19941_31_gram463
private theorem box19941_31_gram461_checked : box19941_31_gram461.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram460_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram461_run box19941_31_gram461_left_eq box19941_31_gram461_right_eq box19941_31_gram462_checked box19941_31_gram463_checked

private def box19941_31_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram460_right.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_31_gram464_run0 : Option (Grid 12) := box19941_31_gram464_run0Rows.map Grid.ofRows
private theorem box19941_31_gram464_run0_eq : (box19941_31_gram460_right.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_31_gram464_run0 := by decide +kernel

private theorem box19941_31_gram464_run : box19941_31_gram460_right.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_31_gram464_run0 :=
  box19941_31_gram464_run0_eq

def box19941_31_gram464 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_31_gram464_checked : box19941_31_gram464.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram460_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram464_run (by decide +kernel)

def box19941_31_gram460 : Tree 12 := .split 0 0x0 3 11 (-52835198318172) box19941_31_gram461 box19941_31_gram464
private theorem box19941_31_gram460_checked : box19941_31_gram460.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram458_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram460_run box19941_31_gram460_left_eq box19941_31_gram460_right_eq box19941_31_gram461_checked box19941_31_gram464_checked

def box19941_31_gram458 : Tree 12 := .split 2 0xb251b051 4 11 (75244292508352) box19941_31_gram459 box19941_31_gram460
private theorem box19941_31_gram458_checked : box19941_31_gram458.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram456_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram458_run box19941_31_gram458_left_eq box19941_31_gram458_right_eq box19941_31_gram459_checked box19941_31_gram460_checked

def box19941_31_gram456 : Tree 12 := .split 1 0xb083 1 11 (75244292508352) box19941_31_gram457 box19941_31_gram458
theorem box19941_31_gram456_checked : box19941_31_gram456.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram212_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram456_run box19941_31_gram456_left_eq box19941_31_gram456_right_eq box19941_31_gram457_checked box19941_31_gram458_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
