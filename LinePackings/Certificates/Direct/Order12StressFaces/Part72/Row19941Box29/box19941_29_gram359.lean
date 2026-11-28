module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_29_gram359_run : box19941_29_gram295_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram295_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram295_right

private def box19941_29_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram295_right 0 0 4 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram359_left : Option (Grid 12) := box19941_29_gram359_leftRows.map Grid.ofRows
private theorem box19941_29_gram359_left_eq : splitChild? row19941Orientation.signs box19941_29_gram295_right 0 0 4 11 (51827411798673) false = box19941_29_gram359_left := by decide +kernel

private def box19941_29_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram295_right 0 0 4 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram359_right : Option (Grid 12) := box19941_29_gram359_rightRows.map Grid.ofRows
private theorem box19941_29_gram359_right_eq : splitChild? row19941Orientation.signs box19941_29_gram295_right 0 0 4 11 (51827411798673) true = box19941_29_gram359_right := by decide +kernel

private def box19941_29_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram359_left.bind (run row19941Orientation.signs 12 0xb031b154b05454b3b453b04343b15431403143ba43b554b1))).map Grid.toRows)
private def box19941_29_gram360_run0 : Option (Grid 12) := box19941_29_gram360_run0Rows.map Grid.ofRows
private theorem box19941_29_gram360_run0_eq : (box19941_29_gram359_left.bind (run row19941Orientation.signs 12 0xb031b154b05454b3b453b04343b15431403143ba43b554b1)) = box19941_29_gram360_run0 := by decide +kernel

private theorem box19941_29_gram360_run : box19941_29_gram359_left.bind (run row19941Orientation.signs 12 0xb031b154b05454b3b453b04343b15431403143ba43b554b1) = box19941_29_gram360_run0 :=
  box19941_29_gram360_run0_eq

def box19941_29_gram360 : Tree 12 := .close 12 0xb031b154b05454b3b453b04343b15431403143ba43b554b1
private theorem box19941_29_gram360_checked : box19941_29_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram359_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram360_run (by decide +kernel)

private def box19941_29_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram359_right.bind (run row19941Orientation.signs 4 0xb04343ba43b554b1))).map Grid.toRows)
private def box19941_29_gram361_run0 : Option (Grid 12) := box19941_29_gram361_run0Rows.map Grid.ofRows
private theorem box19941_29_gram361_run0_eq : (box19941_29_gram359_right.bind (run row19941Orientation.signs 4 0xb04343ba43b554b1)) = box19941_29_gram361_run0 := by decide +kernel

private theorem box19941_29_gram361_run : box19941_29_gram359_right.bind (run row19941Orientation.signs 4 0xb04343ba43b554b1) = box19941_29_gram361_run0 :=
  box19941_29_gram361_run0_eq

private def box19941_29_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram361_run0 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram361_left : Option (Grid 12) := box19941_29_gram361_leftRows.map Grid.ofRows
private theorem box19941_29_gram361_left_eq : splitChild? row19941Orientation.signs box19941_29_gram361_run0 0 0 1 11 (85577842500922) false = box19941_29_gram361_left := by decide +kernel

private def box19941_29_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram361_run0 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram361_right : Option (Grid 12) := box19941_29_gram361_rightRows.map Grid.ofRows
private theorem box19941_29_gram361_right_eq : splitChild? row19941Orientation.signs box19941_29_gram361_run0 0 0 1 11 (85577842500922) true = box19941_29_gram361_right := by decide +kernel

private def box19941_29_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram361_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_29_gram362_run0 : Option (Grid 12) := box19941_29_gram362_run0Rows.map Grid.ofRows
private theorem box19941_29_gram362_run0_eq : (box19941_29_gram361_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_29_gram362_run0 := by decide +kernel

private theorem box19941_29_gram362_run : box19941_29_gram361_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_29_gram362_run0 :=
  box19941_29_gram362_run0_eq

def box19941_29_gram362 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_29_gram362_checked : box19941_29_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram361_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram362_run (by decide +kernel)

private def box19941_29_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram361_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051))).map Grid.toRows)
private def box19941_29_gram363_run0 : Option (Grid 12) := box19941_29_gram363_run0Rows.map Grid.ofRows
private theorem box19941_29_gram363_run0_eq : (box19941_29_gram361_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051)) = box19941_29_gram363_run0 := by decide +kernel

private theorem box19941_29_gram363_run : box19941_29_gram361_right.bind (run row19941Orientation.signs 4 0x10b3b04343b1b051) = box19941_29_gram363_run0 :=
  box19941_29_gram363_run0_eq

def box19941_29_gram363 : Tree 12 := .close 4 0x10b3b04343b1b051
private theorem box19941_29_gram363_checked : box19941_29_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram361_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram363_run (by decide +kernel)

def box19941_29_gram361 : Tree 12 := .split 4 0xb04343ba43b554b1 1 11 (85577842500922) box19941_29_gram362 box19941_29_gram363
private theorem box19941_29_gram361_checked : box19941_29_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram359_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram361_run box19941_29_gram361_left_eq box19941_29_gram361_right_eq box19941_29_gram362_checked box19941_29_gram363_checked

def box19941_29_gram359 : Tree 12 := .split 0 0x0 4 11 (51827411798673) box19941_29_gram360 box19941_29_gram361
theorem box19941_29_gram359_checked : box19941_29_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram295_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram359_run box19941_29_gram359_left_eq box19941_29_gram359_right_eq box19941_29_gram360_checked box19941_29_gram361_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
