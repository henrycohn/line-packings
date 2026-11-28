module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram283_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_17_gram345_run0 : Option (Grid 12) := box12112_17_gram345_run0Rows.map Grid.ofRows
private theorem box12112_17_gram345_run0_eq : (box12112_17_gram283_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_17_gram345_run0 := by decide +kernel

private theorem box12112_17_gram345_run : box12112_17_gram283_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_17_gram345_run0 :=
  box12112_17_gram345_run0_eq

private def box12112_17_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram345_run0 0 0 2 3 (55145534304609) false).map Grid.toRows)
private def box12112_17_gram345_left : Option (Grid 12) := box12112_17_gram345_leftRows.map Grid.ofRows
private theorem box12112_17_gram345_left_eq : splitChild? row12112Orientation.signs box12112_17_gram345_run0 0 0 2 3 (55145534304609) false = box12112_17_gram345_left := by decide +kernel

private def box12112_17_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram345_run0 0 0 2 3 (55145534304609) true).map Grid.toRows)
private def box12112_17_gram345_right : Option (Grid 12) := box12112_17_gram345_rightRows.map Grid.ofRows
private theorem box12112_17_gram345_right_eq : splitChild? row12112Orientation.signs box12112_17_gram345_run0 0 0 2 3 (55145534304609) true = box12112_17_gram345_right := by decide +kernel

private def box12112_17_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram345_left.bind (run row12112Orientation.signs 3 0x863286526532))).map Grid.toRows)
private def box12112_17_gram346_run0 : Option (Grid 12) := box12112_17_gram346_run0Rows.map Grid.ofRows
private theorem box12112_17_gram346_run0_eq : (box12112_17_gram345_left.bind (run row12112Orientation.signs 3 0x863286526532)) = box12112_17_gram346_run0 := by decide +kernel

private theorem box12112_17_gram346_run : box12112_17_gram345_left.bind (run row12112Orientation.signs 3 0x863286526532) = box12112_17_gram346_run0 :=
  box12112_17_gram346_run0_eq

private def box12112_17_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram346_run0 0 0 2 8 (-45974681169346) false).map Grid.toRows)
private def box12112_17_gram346_left : Option (Grid 12) := box12112_17_gram346_leftRows.map Grid.ofRows
private theorem box12112_17_gram346_left_eq : splitChild? row12112Orientation.signs box12112_17_gram346_run0 0 0 2 8 (-45974681169346) false = box12112_17_gram346_left := by decide +kernel

private def box12112_17_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram346_run0 0 0 2 8 (-45974681169346) true).map Grid.toRows)
private def box12112_17_gram346_right : Option (Grid 12) := box12112_17_gram346_rightRows.map Grid.ofRows
private theorem box12112_17_gram346_right_eq : splitChild? row12112Orientation.signs box12112_17_gram346_run0 0 0 2 8 (-45974681169346) true = box12112_17_gram346_right := by decide +kernel

private theorem box12112_17_gram347_run : box12112_17_gram346_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram346_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram346_left

private def box12112_17_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram346_left 0 0 3 6 (-58245538806486) false).map Grid.toRows)
private def box12112_17_gram347_left : Option (Grid 12) := box12112_17_gram347_leftRows.map Grid.ofRows
private theorem box12112_17_gram347_left_eq : splitChild? row12112Orientation.signs box12112_17_gram346_left 0 0 3 6 (-58245538806486) false = box12112_17_gram347_left := by decide +kernel

private def box12112_17_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram346_left 0 0 3 6 (-58245538806486) true).map Grid.toRows)
private def box12112_17_gram347_right : Option (Grid 12) := box12112_17_gram347_rightRows.map Grid.ofRows
private theorem box12112_17_gram347_right_eq : splitChild? row12112Orientation.signs box12112_17_gram346_left 0 0 3 6 (-58245538806486) true = box12112_17_gram347_right := by decide +kernel

private def box12112_17_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram347_left.bind (run row12112Orientation.signs 4 0x63b7768363b77683))).map Grid.toRows)
private def box12112_17_gram348_run0 : Option (Grid 12) := box12112_17_gram348_run0Rows.map Grid.ofRows
private theorem box12112_17_gram348_run0_eq : (box12112_17_gram347_left.bind (run row12112Orientation.signs 4 0x63b7768363b77683)) = box12112_17_gram348_run0 := by decide +kernel

private theorem box12112_17_gram348_run : box12112_17_gram347_left.bind (run row12112Orientation.signs 4 0x63b7768363b77683) = box12112_17_gram348_run0 :=
  box12112_17_gram348_run0_eq

def box12112_17_gram348 : Tree 12 := .close 4 0x63b7768363b77683
private theorem box12112_17_gram348_checked : box12112_17_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram347_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram348_run (by decide +kernel)

private def box12112_17_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram347_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_17_gram349_run0 : Option (Grid 12) := box12112_17_gram349_run0Rows.map Grid.ofRows
private theorem box12112_17_gram349_run0_eq : (box12112_17_gram347_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_17_gram349_run0 := by decide +kernel

private theorem box12112_17_gram349_run : box12112_17_gram347_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_17_gram349_run0 :=
  box12112_17_gram349_run0_eq

def box12112_17_gram349 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_17_gram349_checked : box12112_17_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram347_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram349_run (by decide +kernel)

def box12112_17_gram347 : Tree 12 := .split 0 0x0 3 6 (-58245538806486) box12112_17_gram348 box12112_17_gram349
private theorem box12112_17_gram347_checked : box12112_17_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram347_run box12112_17_gram347_left_eq box12112_17_gram347_right_eq box12112_17_gram348_checked box12112_17_gram349_checked

private def box12112_17_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram346_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_17_gram350_run0 : Option (Grid 12) := box12112_17_gram350_run0Rows.map Grid.ofRows
private theorem box12112_17_gram350_run0_eq : (box12112_17_gram346_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_17_gram350_run0 := by decide +kernel

private theorem box12112_17_gram350_run : box12112_17_gram346_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_17_gram350_run0 :=
  box12112_17_gram350_run0_eq

def box12112_17_gram350 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_17_gram350_checked : box12112_17_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram350_run (by decide +kernel)

def box12112_17_gram346 : Tree 12 := .split 3 0x863286526532 2 8 (-45974681169346) box12112_17_gram347 box12112_17_gram350
private theorem box12112_17_gram346_checked : box12112_17_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram346_run box12112_17_gram346_left_eq box12112_17_gram346_right_eq box12112_17_gram347_checked box12112_17_gram350_checked

private def box12112_17_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram345_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_17_gram351_run0 : Option (Grid 12) := box12112_17_gram351_run0Rows.map Grid.ofRows
private theorem box12112_17_gram351_run0_eq : (box12112_17_gram345_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_17_gram351_run0 := by decide +kernel

private theorem box12112_17_gram351_run : box12112_17_gram345_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_17_gram351_run0 :=
  box12112_17_gram351_run0_eq

def box12112_17_gram351 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_17_gram351_checked : box12112_17_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram345_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram351_run (by decide +kernel)

def box12112_17_gram345 : Tree 12 := .split 1 0x4285 2 3 (55145534304609) box12112_17_gram346 box12112_17_gram351
theorem box12112_17_gram345_checked : box12112_17_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram283_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram345_run box12112_17_gram345_left_eq box12112_17_gram345_right_eq box12112_17_gram346_checked box12112_17_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
