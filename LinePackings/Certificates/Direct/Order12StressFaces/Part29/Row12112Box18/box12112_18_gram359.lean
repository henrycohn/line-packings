module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram293_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_18_gram359_run0 : Option (Grid 12) := box12112_18_gram359_run0Rows.map Grid.ofRows
private theorem box12112_18_gram359_run0_eq : (box12112_18_gram293_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_18_gram359_run0 := by decide +kernel

private theorem box12112_18_gram359_run : box12112_18_gram293_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_18_gram359_run0 :=
  box12112_18_gram359_run0_eq

private def box12112_18_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram359_run0 0 0 2 3 (55621064630406) false).map Grid.toRows)
private def box12112_18_gram359_left : Option (Grid 12) := box12112_18_gram359_leftRows.map Grid.ofRows
private theorem box12112_18_gram359_left_eq : splitChild? row12112Orientation.signs box12112_18_gram359_run0 0 0 2 3 (55621064630406) false = box12112_18_gram359_left := by decide +kernel

private def box12112_18_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram359_run0 0 0 2 3 (55621064630406) true).map Grid.toRows)
private def box12112_18_gram359_right : Option (Grid 12) := box12112_18_gram359_rightRows.map Grid.ofRows
private theorem box12112_18_gram359_right_eq : splitChild? row12112Orientation.signs box12112_18_gram359_run0 0 0 2 3 (55621064630406) true = box12112_18_gram359_right := by decide +kernel

private def box12112_18_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram359_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_18_gram360_run0 : Option (Grid 12) := box12112_18_gram360_run0Rows.map Grid.ofRows
private theorem box12112_18_gram360_run0_eq : (box12112_18_gram359_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_18_gram360_run0 := by decide +kernel

private theorem box12112_18_gram360_run : box12112_18_gram359_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_18_gram360_run0 :=
  box12112_18_gram360_run0_eq

private def box12112_18_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram360_run0 0 0 2 8 (-46314921535972) false).map Grid.toRows)
private def box12112_18_gram360_left : Option (Grid 12) := box12112_18_gram360_leftRows.map Grid.ofRows
private theorem box12112_18_gram360_left_eq : splitChild? row12112Orientation.signs box12112_18_gram360_run0 0 0 2 8 (-46314921535972) false = box12112_18_gram360_left := by decide +kernel

private def box12112_18_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram360_run0 0 0 2 8 (-46314921535972) true).map Grid.toRows)
private def box12112_18_gram360_right : Option (Grid 12) := box12112_18_gram360_rightRows.map Grid.ofRows
private theorem box12112_18_gram360_right_eq : splitChild? row12112Orientation.signs box12112_18_gram360_run0 0 0 2 8 (-46314921535972) true = box12112_18_gram360_right := by decide +kernel

private theorem box12112_18_gram361_run : box12112_18_gram360_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram360_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram360_left

private def box12112_18_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram360_left 0 0 3 6 (-57422998593541) false).map Grid.toRows)
private def box12112_18_gram361_left : Option (Grid 12) := box12112_18_gram361_leftRows.map Grid.ofRows
private theorem box12112_18_gram361_left_eq : splitChild? row12112Orientation.signs box12112_18_gram360_left 0 0 3 6 (-57422998593541) false = box12112_18_gram361_left := by decide +kernel

private def box12112_18_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram360_left 0 0 3 6 (-57422998593541) true).map Grid.toRows)
private def box12112_18_gram361_right : Option (Grid 12) := box12112_18_gram361_rightRows.map Grid.ofRows
private theorem box12112_18_gram361_right_eq : splitChild? row12112Orientation.signs box12112_18_gram360_left 0 0 3 6 (-57422998593541) true = box12112_18_gram361_right := by decide +kernel

private def box12112_18_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram361_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683))).map Grid.toRows)
private def box12112_18_gram362_run0 : Option (Grid 12) := box12112_18_gram362_run0Rows.map Grid.ofRows
private theorem box12112_18_gram362_run0_eq : (box12112_18_gram361_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683)) = box12112_18_gram362_run0 := by decide +kernel

private theorem box12112_18_gram362_run : box12112_18_gram361_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683) = box12112_18_gram362_run0 :=
  box12112_18_gram362_run0_eq

def box12112_18_gram362 : Tree 12 := .close 5 0x63b77683863263b77683
private theorem box12112_18_gram362_checked : box12112_18_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram361_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram362_run (by decide +kernel)

private def box12112_18_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram361_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_18_gram363_run0 : Option (Grid 12) := box12112_18_gram363_run0Rows.map Grid.ofRows
private theorem box12112_18_gram363_run0_eq : (box12112_18_gram361_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_18_gram363_run0 := by decide +kernel

private theorem box12112_18_gram363_run : box12112_18_gram361_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_18_gram363_run0 :=
  box12112_18_gram363_run0_eq

def box12112_18_gram363 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_18_gram363_checked : box12112_18_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram363_run (by decide +kernel)

def box12112_18_gram361 : Tree 12 := .split 0 0x0 3 6 (-57422998593541) box12112_18_gram362 box12112_18_gram363
private theorem box12112_18_gram361_checked : box12112_18_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram360_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram361_run box12112_18_gram361_left_eq box12112_18_gram361_right_eq box12112_18_gram362_checked box12112_18_gram363_checked

private def box12112_18_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram360_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_18_gram364_run0 : Option (Grid 12) := box12112_18_gram364_run0Rows.map Grid.ofRows
private theorem box12112_18_gram364_run0_eq : (box12112_18_gram360_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_18_gram364_run0 := by decide +kernel

private theorem box12112_18_gram364_run : box12112_18_gram360_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_18_gram364_run0 :=
  box12112_18_gram364_run0_eq

def box12112_18_gram364 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_18_gram364_checked : box12112_18_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram360_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram364_run (by decide +kernel)

def box12112_18_gram360 : Tree 12 := .split 3 0x863286526532 2 8 (-46314921535972) box12112_18_gram361 box12112_18_gram364
private theorem box12112_18_gram360_checked : box12112_18_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram359_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram360_run box12112_18_gram360_left_eq box12112_18_gram360_right_eq box12112_18_gram361_checked box12112_18_gram364_checked

private def box12112_18_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram359_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_18_gram365_run0 : Option (Grid 12) := box12112_18_gram365_run0Rows.map Grid.ofRows
private theorem box12112_18_gram365_run0_eq : (box12112_18_gram359_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_18_gram365_run0 := by decide +kernel

private theorem box12112_18_gram365_run : box12112_18_gram359_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_18_gram365_run0 :=
  box12112_18_gram365_run0_eq

def box12112_18_gram365 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_18_gram365_checked : box12112_18_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram359_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram365_run (by decide +kernel)

def box12112_18_gram359 : Tree 12 := .split 1 0x4285 2 3 (55621064630406) box12112_18_gram360 box12112_18_gram365
theorem box12112_18_gram359_checked : box12112_18_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram293_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram359_run box12112_18_gram359_left_eq box12112_18_gram359_right_eq box12112_18_gram360_checked box12112_18_gram365_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
