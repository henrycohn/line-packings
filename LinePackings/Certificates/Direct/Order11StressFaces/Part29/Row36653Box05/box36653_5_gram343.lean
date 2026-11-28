module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_5_gram343_run : box36653_5_gram342_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram342_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram342_left

private def box36653_5_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram342_left 0 0 0 8 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram343_left : Option (Grid 11) := box36653_5_gram343_leftRows.map Grid.ofRows
private theorem box36653_5_gram343_left_eq : splitChild? row36653Orientation.signs box36653_5_gram342_left 0 0 0 8 (145725307807677) false = box36653_5_gram343_left := by decide +kernel

private def box36653_5_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram342_left 0 0 0 8 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram343_right : Option (Grid 11) := box36653_5_gram343_rightRows.map Grid.ofRows
private theorem box36653_5_gram343_right_eq : splitChild? row36653Orientation.signs box36653_5_gram342_left 0 0 0 8 (145725307807677) true = box36653_5_gram343_right := by decide +kernel

private def box36653_5_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram343_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram344_run0 : Option (Grid 11) := box36653_5_gram344_run0Rows.map Grid.ofRows
private theorem box36653_5_gram344_run0_eq : (box36653_5_gram343_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram344_run0 := by decide +kernel

private theorem box36653_5_gram344_run : box36653_5_gram343_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram344_run0 :=
  box36653_5_gram344_run0_eq

private def box36653_5_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram344_run0 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram344_left : Option (Grid 11) := box36653_5_gram344_leftRows.map Grid.ofRows
private theorem box36653_5_gram344_left_eq : splitChild? row36653Orientation.signs box36653_5_gram344_run0 0 0 5 8 (-43582074770383) false = box36653_5_gram344_left := by decide +kernel

private def box36653_5_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram344_run0 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram344_right : Option (Grid 11) := box36653_5_gram344_rightRows.map Grid.ofRows
private theorem box36653_5_gram344_right_eq : splitChild? row36653Orientation.signs box36653_5_gram344_run0 0 0 5 8 (-43582074770383) true = box36653_5_gram344_right := by decide +kernel

private def box36653_5_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram344_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram345_run0 : Option (Grid 11) := box36653_5_gram345_run0Rows.map Grid.ofRows
private theorem box36653_5_gram345_run0_eq : (box36653_5_gram344_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram345_run0 := by decide +kernel

private theorem box36653_5_gram345_run : box36653_5_gram344_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_5_gram345_run0 :=
  box36653_5_gram345_run0_eq

private def box36653_5_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram345_run0 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram345_left : Option (Grid 11) := box36653_5_gram345_leftRows.map Grid.ofRows
private theorem box36653_5_gram345_left_eq : splitChild? row36653Orientation.signs box36653_5_gram345_run0 0 0 0 5 (120189499548353) false = box36653_5_gram345_left := by decide +kernel

private def box36653_5_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram345_run0 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram345_right : Option (Grid 11) := box36653_5_gram345_rightRows.map Grid.ofRows
private theorem box36653_5_gram345_right_eq : splitChild? row36653Orientation.signs box36653_5_gram345_run0 0 0 0 5 (120189499548353) true = box36653_5_gram345_right := by decide +kernel

private theorem box36653_5_gram346_run : box36653_5_gram345_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram345_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram345_left

private def box36653_5_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram345_left 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram346_left : Option (Grid 11) := box36653_5_gram346_leftRows.map Grid.ofRows
private theorem box36653_5_gram346_left_eq : splitChild? row36653Orientation.signs box36653_5_gram345_left 0 0 0 8 (120189499548353) false = box36653_5_gram346_left := by decide +kernel

private def box36653_5_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram345_left 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram346_right : Option (Grid 11) := box36653_5_gram346_rightRows.map Grid.ofRows
private theorem box36653_5_gram346_right_eq : splitChild? row36653Orientation.signs box36653_5_gram345_left 0 0 0 8 (120189499548353) true = box36653_5_gram346_right := by decide +kernel

private def box36653_5_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram346_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_5_gram347_run0 : Option (Grid 11) := box36653_5_gram347_run0Rows.map Grid.ofRows
private theorem box36653_5_gram347_run0_eq : (box36653_5_gram346_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_5_gram347_run0 := by decide +kernel

private theorem box36653_5_gram347_run : box36653_5_gram346_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_5_gram347_run0 :=
  box36653_5_gram347_run0_eq

private def box36653_5_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram347_run0 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram347_left : Option (Grid 11) := box36653_5_gram347_leftRows.map Grid.ofRows
private theorem box36653_5_gram347_left_eq : splitChild? row36653Orientation.signs box36653_5_gram347_run0 0 0 5 8 (-69117883029707) false = box36653_5_gram347_left := by decide +kernel

private def box36653_5_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram347_run0 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram347_right : Option (Grid 11) := box36653_5_gram347_rightRows.map Grid.ofRows
private theorem box36653_5_gram347_right_eq : splitChild? row36653Orientation.signs box36653_5_gram347_run0 0 0 5 8 (-69117883029707) true = box36653_5_gram347_right := by decide +kernel

private def box36653_5_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram347_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_5_gram348_run0 : Option (Grid 11) := box36653_5_gram348_run0Rows.map Grid.ofRows
private theorem box36653_5_gram348_run0_eq : (box36653_5_gram347_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_5_gram348_run0 := by decide +kernel

private theorem box36653_5_gram348_run : box36653_5_gram347_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_5_gram348_run0 :=
  box36653_5_gram348_run0_eq

def box36653_5_gram348 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_5_gram348_checked : box36653_5_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram347_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram348_run (by decide +kernel)

private def box36653_5_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram347_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_5_gram349_run0 : Option (Grid 11) := box36653_5_gram349_run0Rows.map Grid.ofRows
private theorem box36653_5_gram349_run0_eq : (box36653_5_gram347_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_5_gram349_run0 := by decide +kernel

private theorem box36653_5_gram349_run : box36653_5_gram347_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_5_gram349_run0 :=
  box36653_5_gram349_run0_eq

def box36653_5_gram349 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_5_gram349_checked : box36653_5_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram347_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram349_run (by decide +kernel)

def box36653_5_gram347 : Tree 11 := .split 3 0x531031808150 5 8 (-69117883029707) box36653_5_gram348 box36653_5_gram349
private theorem box36653_5_gram347_checked : box36653_5_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram346_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram347_run box36653_5_gram347_left_eq box36653_5_gram347_right_eq box36653_5_gram348_checked box36653_5_gram349_checked

private def box36653_5_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram346_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_5_gram350_run0 : Option (Grid 11) := box36653_5_gram350_run0Rows.map Grid.ofRows
private theorem box36653_5_gram350_run0_eq : (box36653_5_gram346_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_5_gram350_run0 := by decide +kernel

private theorem box36653_5_gram350_run : box36653_5_gram346_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_5_gram350_run0 :=
  box36653_5_gram350_run0_eq

private def box36653_5_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram350_run0 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram350_left : Option (Grid 11) := box36653_5_gram350_leftRows.map Grid.ofRows
private theorem box36653_5_gram350_left_eq : splitChild? row36653Orientation.signs box36653_5_gram350_run0 0 0 5 8 (-69117883029707) false = box36653_5_gram350_left := by decide +kernel

private def box36653_5_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram350_run0 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram350_right : Option (Grid 11) := box36653_5_gram350_rightRows.map Grid.ofRows
private theorem box36653_5_gram350_right_eq : splitChild? row36653Orientation.signs box36653_5_gram350_run0 0 0 5 8 (-69117883029707) true = box36653_5_gram350_right := by decide +kernel

private def box36653_5_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram350_left.bind (run row36653Orientation.signs 5 0x5083805353a8a3855380))).map Grid.toRows)
private def box36653_5_gram351_run0 : Option (Grid 11) := box36653_5_gram351_run0Rows.map Grid.ofRows
private theorem box36653_5_gram351_run0_eq : (box36653_5_gram350_left.bind (run row36653Orientation.signs 5 0x5083805353a8a3855380)) = box36653_5_gram351_run0 := by decide +kernel

private theorem box36653_5_gram351_run : box36653_5_gram350_left.bind (run row36653Orientation.signs 5 0x5083805353a8a3855380) = box36653_5_gram351_run0 :=
  box36653_5_gram351_run0_eq

def box36653_5_gram351 : Tree 11 := .close 5 0x5083805353a8a3855380
private theorem box36653_5_gram351_checked : box36653_5_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram350_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram351_run (by decide +kernel)

private def box36653_5_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram350_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_5_gram352_run0 : Option (Grid 11) := box36653_5_gram352_run0Rows.map Grid.ofRows
private theorem box36653_5_gram352_run0_eq : (box36653_5_gram350_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_5_gram352_run0 := by decide +kernel

private theorem box36653_5_gram352_run : box36653_5_gram350_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_5_gram352_run0 :=
  box36653_5_gram352_run0_eq

def box36653_5_gram352 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_5_gram352_checked : box36653_5_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram350_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram352_run (by decide +kernel)

def box36653_5_gram350 : Tree 11 := .split 2 0x53103180 5 8 (-69117883029707) box36653_5_gram351 box36653_5_gram352
private theorem box36653_5_gram350_checked : box36653_5_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram346_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram350_run box36653_5_gram350_left_eq box36653_5_gram350_right_eq box36653_5_gram351_checked box36653_5_gram352_checked

def box36653_5_gram346 : Tree 11 := .split 0 0x0 0 8 (120189499548353) box36653_5_gram347 box36653_5_gram350
private theorem box36653_5_gram346_checked : box36653_5_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram345_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram346_run box36653_5_gram346_left_eq box36653_5_gram346_right_eq box36653_5_gram347_checked box36653_5_gram350_checked

private def box36653_5_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram345_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_5_gram353_run0 : Option (Grid 11) := box36653_5_gram353_run0Rows.map Grid.ofRows
private theorem box36653_5_gram353_run0_eq : (box36653_5_gram345_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_5_gram353_run0 := by decide +kernel

private theorem box36653_5_gram353_run : box36653_5_gram345_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_5_gram353_run0 :=
  box36653_5_gram353_run0_eq

private def box36653_5_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram353_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram353_left : Option (Grid 11) := box36653_5_gram353_leftRows.map Grid.ofRows
private theorem box36653_5_gram353_left_eq : splitChild? row36653Orientation.signs box36653_5_gram353_run0 0 0 0 8 (120189499548353) false = box36653_5_gram353_left := by decide +kernel

private def box36653_5_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram353_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram353_right : Option (Grid 11) := box36653_5_gram353_rightRows.map Grid.ofRows
private theorem box36653_5_gram353_right_eq : splitChild? row36653Orientation.signs box36653_5_gram353_run0 0 0 0 8 (120189499548353) true = box36653_5_gram353_right := by decide +kernel

private def box36653_5_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram353_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_5_gram354_run0 : Option (Grid 11) := box36653_5_gram354_run0Rows.map Grid.ofRows
private theorem box36653_5_gram354_run0_eq : (box36653_5_gram353_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_5_gram354_run0 := by decide +kernel

private theorem box36653_5_gram354_run : box36653_5_gram353_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_5_gram354_run0 :=
  box36653_5_gram354_run0_eq

private def box36653_5_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram354_run0 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram354_left : Option (Grid 11) := box36653_5_gram354_leftRows.map Grid.ofRows
private theorem box36653_5_gram354_left_eq : splitChild? row36653Orientation.signs box36653_5_gram354_run0 0 0 5 8 (-69117883029707) false = box36653_5_gram354_left := by decide +kernel

private def box36653_5_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram354_run0 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram354_right : Option (Grid 11) := box36653_5_gram354_rightRows.map Grid.ofRows
private theorem box36653_5_gram354_right_eq : splitChild? row36653Orientation.signs box36653_5_gram354_run0 0 0 5 8 (-69117883029707) true = box36653_5_gram354_right := by decide +kernel

private def box36653_5_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram354_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_5_gram355_run0 : Option (Grid 11) := box36653_5_gram355_run0Rows.map Grid.ofRows
private theorem box36653_5_gram355_run0_eq : (box36653_5_gram354_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_5_gram355_run0 := by decide +kernel

private theorem box36653_5_gram355_run : box36653_5_gram354_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_5_gram355_run0 :=
  box36653_5_gram355_run0_eq

def box36653_5_gram355 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_5_gram355_checked : box36653_5_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram354_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram355_run (by decide +kernel)

private def box36653_5_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram354_right.bind (run row36653Orientation.signs 7 0x853053a8a3845380438040515480))).map Grid.toRows)
private def box36653_5_gram356_run0 : Option (Grid 11) := box36653_5_gram356_run0Rows.map Grid.ofRows
private theorem box36653_5_gram356_run0_eq : (box36653_5_gram354_right.bind (run row36653Orientation.signs 7 0x853053a8a3845380438040515480)) = box36653_5_gram356_run0 := by decide +kernel

private theorem box36653_5_gram356_run : box36653_5_gram354_right.bind (run row36653Orientation.signs 7 0x853053a8a3845380438040515480) = box36653_5_gram356_run0 :=
  box36653_5_gram356_run0_eq

def box36653_5_gram356 : Tree 11 := .close 7 0x853053a8a3845380438040515480
private theorem box36653_5_gram356_checked : box36653_5_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram354_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram356_run (by decide +kernel)

def box36653_5_gram354 : Tree 11 := .split 3 0x531031808150 5 8 (-69117883029707) box36653_5_gram355 box36653_5_gram356
private theorem box36653_5_gram354_checked : box36653_5_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram353_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram354_run box36653_5_gram354_left_eq box36653_5_gram354_right_eq box36653_5_gram355_checked box36653_5_gram356_checked

private def box36653_5_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram353_right.bind (run row36653Orientation.signs 5 0xa3844380531040833180))).map Grid.toRows)
private def box36653_5_gram357_run0 : Option (Grid 11) := box36653_5_gram357_run0Rows.map Grid.ofRows
private theorem box36653_5_gram357_run0_eq : (box36653_5_gram353_right.bind (run row36653Orientation.signs 5 0xa3844380531040833180)) = box36653_5_gram357_run0 := by decide +kernel

private theorem box36653_5_gram357_run : box36653_5_gram353_right.bind (run row36653Orientation.signs 5 0xa3844380531040833180) = box36653_5_gram357_run0 :=
  box36653_5_gram357_run0_eq

private def box36653_5_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram357_run0 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram357_left : Option (Grid 11) := box36653_5_gram357_leftRows.map Grid.ofRows
private theorem box36653_5_gram357_left_eq : splitChild? row36653Orientation.signs box36653_5_gram357_run0 0 0 5 8 (-69117883029707) false = box36653_5_gram357_left := by decide +kernel

private def box36653_5_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram357_run0 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram357_right : Option (Grid 11) := box36653_5_gram357_rightRows.map Grid.ofRows
private theorem box36653_5_gram357_right_eq : splitChild? row36653Orientation.signs box36653_5_gram357_run0 0 0 5 8 (-69117883029707) true = box36653_5_gram357_right := by decide +kernel

private def box36653_5_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram357_left.bind (run row36653Orientation.signs 2 0x321053a8))).map Grid.toRows)
private def box36653_5_gram358_run0 : Option (Grid 11) := box36653_5_gram358_run0Rows.map Grid.ofRows
private theorem box36653_5_gram358_run0_eq : (box36653_5_gram357_left.bind (run row36653Orientation.signs 2 0x321053a8)) = box36653_5_gram358_run0 := by decide +kernel

private theorem box36653_5_gram358_run : box36653_5_gram357_left.bind (run row36653Orientation.signs 2 0x321053a8) = box36653_5_gram358_run0 :=
  box36653_5_gram358_run0_eq

private def box36653_5_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram358_run0 0 0 0 5 (132957403678015) false).map Grid.toRows)
private def box36653_5_gram358_left : Option (Grid 11) := box36653_5_gram358_leftRows.map Grid.ofRows
private theorem box36653_5_gram358_left_eq : splitChild? row36653Orientation.signs box36653_5_gram358_run0 0 0 0 5 (132957403678015) false = box36653_5_gram358_left := by decide +kernel

private def box36653_5_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram358_run0 0 0 0 5 (132957403678015) true).map Grid.toRows)
private def box36653_5_gram358_right : Option (Grid 11) := box36653_5_gram358_rightRows.map Grid.ofRows
private theorem box36653_5_gram358_right_eq : splitChild? row36653Orientation.signs box36653_5_gram358_run0 0 0 0 5 (132957403678015) true = box36653_5_gram358_right := by decide +kernel

private def box36653_5_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram358_left.bind (run row36653Orientation.signs 3 0x805353805320))).map Grid.toRows)
private def box36653_5_gram359_run0 : Option (Grid 11) := box36653_5_gram359_run0Rows.map Grid.ofRows
private theorem box36653_5_gram359_run0_eq : (box36653_5_gram358_left.bind (run row36653Orientation.signs 3 0x805353805320)) = box36653_5_gram359_run0 := by decide +kernel

private theorem box36653_5_gram359_run : box36653_5_gram358_left.bind (run row36653Orientation.signs 3 0x805353805320) = box36653_5_gram359_run0 :=
  box36653_5_gram359_run0_eq

def box36653_5_gram359 : Tree 11 := .close 3 0x805353805320
private theorem box36653_5_gram359_checked : box36653_5_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram358_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram359_run (by decide +kernel)

private def box36653_5_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram358_right.bind (run row36653Orientation.signs 8 0x805353805320321053a8a35454313180815053205410))).map Grid.toRows)
private def box36653_5_gram360_run0 : Option (Grid 11) := box36653_5_gram360_run0Rows.map Grid.ofRows
private theorem box36653_5_gram360_run0_eq : (box36653_5_gram358_right.bind (run row36653Orientation.signs 8 0x805353805320321053a8a35454313180815053205410)) = box36653_5_gram360_run0 := by decide +kernel

private def box36653_5_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram360_run0.bind (run row36653Orientation.signs 3 0x805353805320))).map Grid.toRows)
private def box36653_5_gram360_run8 : Option (Grid 11) := box36653_5_gram360_run8Rows.map Grid.ofRows
private theorem box36653_5_gram360_run8_eq : (box36653_5_gram360_run0.bind (run row36653Orientation.signs 3 0x805353805320)) = box36653_5_gram360_run8 := by decide +kernel

private theorem box36653_5_gram360_run : box36653_5_gram358_right.bind (run row36653Orientation.signs 11 0x805353805320321053a8a35454313180815053205410) = box36653_5_gram360_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x805353805320321053a8a35454313180815053205410 box36653_5_gram360_run0_eq (box36653_5_gram360_run8_eq)

def box36653_5_gram360 : Tree 11 := .close 11 0x805353805320321053a8a35454313180815053205410
private theorem box36653_5_gram360_checked : box36653_5_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram358_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram360_run (by decide +kernel)

def box36653_5_gram358 : Tree 11 := .split 2 0x321053a8 0 5 (132957403678015) box36653_5_gram359 box36653_5_gram360
private theorem box36653_5_gram358_checked : box36653_5_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram357_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram358_run box36653_5_gram358_left_eq box36653_5_gram358_right_eq box36653_5_gram359_checked box36653_5_gram360_checked

private def box36653_5_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram357_right.bind (run row36653Orientation.signs 5 0x80535380853053a85380))).map Grid.toRows)
private def box36653_5_gram361_run0 : Option (Grid 11) := box36653_5_gram361_run0Rows.map Grid.ofRows
private theorem box36653_5_gram361_run0_eq : (box36653_5_gram357_right.bind (run row36653Orientation.signs 5 0x80535380853053a85380)) = box36653_5_gram361_run0 := by decide +kernel

private theorem box36653_5_gram361_run : box36653_5_gram357_right.bind (run row36653Orientation.signs 5 0x80535380853053a85380) = box36653_5_gram361_run0 :=
  box36653_5_gram361_run0_eq

def box36653_5_gram361 : Tree 11 := .close 5 0x80535380853053a85380
private theorem box36653_5_gram361_checked : box36653_5_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram357_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram361_run (by decide +kernel)

def box36653_5_gram357 : Tree 11 := .split 5 0xa3844380531040833180 5 8 (-69117883029707) box36653_5_gram358 box36653_5_gram361
private theorem box36653_5_gram357_checked : box36653_5_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram353_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram357_run box36653_5_gram357_left_eq box36653_5_gram357_right_eq box36653_5_gram358_checked box36653_5_gram361_checked

def box36653_5_gram353 : Tree 11 := .split 2 0x40512150 0 8 (120189499548353) box36653_5_gram354 box36653_5_gram357
private theorem box36653_5_gram353_checked : box36653_5_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram345_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram353_run box36653_5_gram353_left_eq box36653_5_gram353_right_eq box36653_5_gram354_checked box36653_5_gram357_checked

def box36653_5_gram345 : Tree 11 := .split 1 0x53a8 0 5 (120189499548353) box36653_5_gram346 box36653_5_gram353
private theorem box36653_5_gram345_checked : box36653_5_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram344_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram345_run box36653_5_gram345_left_eq box36653_5_gram345_right_eq box36653_5_gram346_checked box36653_5_gram353_checked

private def box36653_5_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram344_right.bind (run row36653Orientation.signs 2 0x405154a8))).map Grid.toRows)
private def box36653_5_gram362_run0 : Option (Grid 11) := box36653_5_gram362_run0Rows.map Grid.ofRows
private theorem box36653_5_gram362_run0_eq : (box36653_5_gram344_right.bind (run row36653Orientation.signs 2 0x405154a8)) = box36653_5_gram362_run0 := by decide +kernel

private theorem box36653_5_gram362_run : box36653_5_gram344_right.bind (run row36653Orientation.signs 2 0x405154a8) = box36653_5_gram362_run0 :=
  box36653_5_gram362_run0_eq

private def box36653_5_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram362_run0 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram362_left : Option (Grid 11) := box36653_5_gram362_leftRows.map Grid.ofRows
private theorem box36653_5_gram362_left_eq : splitChild? row36653Orientation.signs box36653_5_gram362_run0 0 0 0 5 (120189499548353) false = box36653_5_gram362_left := by decide +kernel

private def box36653_5_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram362_run0 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram362_right : Option (Grid 11) := box36653_5_gram362_rightRows.map Grid.ofRows
private theorem box36653_5_gram362_right_eq : splitChild? row36653Orientation.signs box36653_5_gram362_run0 0 0 0 5 (120189499548353) true = box36653_5_gram362_right := by decide +kernel

private def box36653_5_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram362_left.bind (run row36653Orientation.signs 8 0x4062643260324251324042863264604354a14251405164a054a04380a154a083405154a0a340a08354a1a3408210a185a052438081508140a2854051548082502150))).map Grid.toRows)
private def box36653_5_gram363_run0 : Option (Grid 11) := box36653_5_gram363_run0Rows.map Grid.ofRows
private theorem box36653_5_gram363_run0_eq : (box36653_5_gram362_left.bind (run row36653Orientation.signs 8 0x4062643260324251324042863264604354a14251405164a054a04380a154a083405154a0a340a08354a1a3408210a185a052438081508140a2854051548082502150)) = box36653_5_gram363_run0 := by decide +kernel

private def box36653_5_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram363_run0.bind (run row36653Orientation.signs 8 0x4062643260324251324042863264604354a14251405164a054a04380a154a083405154a0a340a08354a1a3408210a185a052))).map Grid.toRows)
private def box36653_5_gram363_run8 : Option (Grid 11) := box36653_5_gram363_run8Rows.map Grid.ofRows
private theorem box36653_5_gram363_run8_eq : (box36653_5_gram363_run0.bind (run row36653Orientation.signs 8 0x4062643260324251324042863264604354a14251405164a054a04380a154a083405154a0a340a08354a1a3408210a185a052)) = box36653_5_gram363_run8 := by decide +kernel

private def box36653_5_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram363_run8.bind (run row36653Orientation.signs 8 0x4062643260324251324042863264604354a14251405164a054a04380a154a0834051))).map Grid.toRows)
private def box36653_5_gram363_run16 : Option (Grid 11) := box36653_5_gram363_run16Rows.map Grid.ofRows
private theorem box36653_5_gram363_run16_eq : (box36653_5_gram363_run8.bind (run row36653Orientation.signs 8 0x4062643260324251324042863264604354a14251405164a054a04380a154a0834051)) = box36653_5_gram363_run16 := by decide +kernel

private def box36653_5_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram363_run16.bind (run row36653Orientation.signs 8 0x4062643260324251324042863264604354a1))).map Grid.toRows)
private def box36653_5_gram363_run24 : Option (Grid 11) := box36653_5_gram363_run24Rows.map Grid.ofRows
private theorem box36653_5_gram363_run24_eq : (box36653_5_gram363_run16.bind (run row36653Orientation.signs 8 0x4062643260324251324042863264604354a1)) = box36653_5_gram363_run24 := by decide +kernel

private def box36653_5_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram363_run24.bind (run row36653Orientation.signs 1 0x4062))).map Grid.toRows)
private def box36653_5_gram363_run32 : Option (Grid 11) := box36653_5_gram363_run32Rows.map Grid.ofRows
private theorem box36653_5_gram363_run32_eq : (box36653_5_gram363_run24.bind (run row36653Orientation.signs 1 0x4062)) = box36653_5_gram363_run32 := by decide +kernel

private theorem box36653_5_gram363_run : box36653_5_gram362_left.bind (run row36653Orientation.signs 33 0x4062643260324251324042863264604354a14251405164a054a04380a154a083405154a0a340a08354a1a3408210a185a052438081508140a2854051548082502150) = box36653_5_gram363_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x4062643260324251324042863264604354a14251405164a054a04380a154a083405154a0a340a08354a1a3408210a185a052438081508140a2854051548082502150 box36653_5_gram363_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x4062643260324251324042863264604354a14251405164a054a04380a154a083405154a0a340a08354a1a3408210a185a052 box36653_5_gram363_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x4062643260324251324042863264604354a14251405164a054a04380a154a0834051 box36653_5_gram363_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x4062643260324251324042863264604354a1 box36653_5_gram363_run24_eq (box36653_5_gram363_run32_eq))))

def box36653_5_gram363 : Tree 11 := .close 33 0x4062643260324251324042863264604354a14251405164a054a04380a154a083405154a0a340a08354a1a3408210a185a052438081508140a2854051548082502150
private theorem box36653_5_gram363_checked : box36653_5_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram362_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram363_run (by decide +kernel)

private def box36653_5_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram362_right.bind (run row36653Orientation.signs 4 0xa052a28540512150))).map Grid.toRows)
private def box36653_5_gram364_run0 : Option (Grid 11) := box36653_5_gram364_run0Rows.map Grid.ofRows
private theorem box36653_5_gram364_run0_eq : (box36653_5_gram362_right.bind (run row36653Orientation.signs 4 0xa052a28540512150)) = box36653_5_gram364_run0 := by decide +kernel

private theorem box36653_5_gram364_run : box36653_5_gram362_right.bind (run row36653Orientation.signs 4 0xa052a28540512150) = box36653_5_gram364_run0 :=
  box36653_5_gram364_run0_eq

private def box36653_5_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram364_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram364_left : Option (Grid 11) := box36653_5_gram364_leftRows.map Grid.ofRows
private theorem box36653_5_gram364_left_eq : splitChild? row36653Orientation.signs box36653_5_gram364_run0 0 0 0 8 (120189499548353) false = box36653_5_gram364_left := by decide +kernel

private def box36653_5_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram364_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram364_right : Option (Grid 11) := box36653_5_gram364_rightRows.map Grid.ofRows
private theorem box36653_5_gram364_right_eq : splitChild? row36653Orientation.signs box36653_5_gram364_run0 0 0 0 8 (120189499548353) true = box36653_5_gram364_right := by decide +kernel

private def box36653_5_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram364_left.bind (run row36653Orientation.signs 8 0x42634362425154a0324042866483a083a05254a14380a340a285a185425140515480438082508150))).map Grid.toRows)
private def box36653_5_gram365_run0 : Option (Grid 11) := box36653_5_gram365_run0Rows.map Grid.ofRows
private theorem box36653_5_gram365_run0_eq : (box36653_5_gram364_left.bind (run row36653Orientation.signs 8 0x42634362425154a0324042866483a083a05254a14380a340a285a185425140515480438082508150)) = box36653_5_gram365_run0 := by decide +kernel

private def box36653_5_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram365_run0.bind (run row36653Orientation.signs 8 0x42634362425154a0324042866483a083a05254a14380a340))).map Grid.toRows)
private def box36653_5_gram365_run8 : Option (Grid 11) := box36653_5_gram365_run8Rows.map Grid.ofRows
private theorem box36653_5_gram365_run8_eq : (box36653_5_gram365_run0.bind (run row36653Orientation.signs 8 0x42634362425154a0324042866483a083a05254a14380a340)) = box36653_5_gram365_run8 := by decide +kernel

private def box36653_5_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram365_run8.bind (run row36653Orientation.signs 4 0x42634362425154a0))).map Grid.toRows)
private def box36653_5_gram365_run16 : Option (Grid 11) := box36653_5_gram365_run16Rows.map Grid.ofRows
private theorem box36653_5_gram365_run16_eq : (box36653_5_gram365_run8.bind (run row36653Orientation.signs 4 0x42634362425154a0)) = box36653_5_gram365_run16 := by decide +kernel

private theorem box36653_5_gram365_run : box36653_5_gram364_left.bind (run row36653Orientation.signs 20 0x42634362425154a0324042866483a083a05254a14380a340a285a185425140515480438082508150) = box36653_5_gram365_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x42634362425154a0324042866483a083a05254a14380a340a285a185425140515480438082508150 box36653_5_gram365_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x42634362425154a0324042866483a083a05254a14380a340 box36653_5_gram365_run8_eq (box36653_5_gram365_run16_eq))

def box36653_5_gram365 : Tree 11 := .close 20 0x42634362425154a0324042866483a083a05254a14380a340a285a185425140515480438082508150
private theorem box36653_5_gram365_checked : box36653_5_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram364_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram365_run (by decide +kernel)

private def box36653_5_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram364_right.bind (run row36653Orientation.signs 8 0x20a4a2544263405164a054a0438032405410421042866483a083405154804380a340608340834081438082508150))).map Grid.toRows)
private def box36653_5_gram366_run0 : Option (Grid 11) := box36653_5_gram366_run0Rows.map Grid.ofRows
private theorem box36653_5_gram366_run0_eq : (box36653_5_gram364_right.bind (run row36653Orientation.signs 8 0x20a4a2544263405164a054a0438032405410421042866483a083405154804380a340608340834081438082508150)) = box36653_5_gram366_run0 := by decide +kernel

private def box36653_5_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram366_run0.bind (run row36653Orientation.signs 8 0x20a4a2544263405164a054a0438032405410421042866483a08340515480))).map Grid.toRows)
private def box36653_5_gram366_run8 : Option (Grid 11) := box36653_5_gram366_run8Rows.map Grid.ofRows
private theorem box36653_5_gram366_run8_eq : (box36653_5_gram366_run0.bind (run row36653Orientation.signs 8 0x20a4a2544263405164a054a0438032405410421042866483a08340515480)) = box36653_5_gram366_run8 := by decide +kernel

private def box36653_5_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram366_run8.bind (run row36653Orientation.signs 7 0x20a4a2544263405164a054a04380))).map Grid.toRows)
private def box36653_5_gram366_run16 : Option (Grid 11) := box36653_5_gram366_run16Rows.map Grid.ofRows
private theorem box36653_5_gram366_run16_eq : (box36653_5_gram366_run8.bind (run row36653Orientation.signs 7 0x20a4a2544263405164a054a04380)) = box36653_5_gram366_run16 := by decide +kernel

private theorem box36653_5_gram366_run : box36653_5_gram364_right.bind (run row36653Orientation.signs 23 0x20a4a2544263405164a054a0438032405410421042866483a083405154804380a340608340834081438082508150) = box36653_5_gram366_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x20a4a2544263405164a054a0438032405410421042866483a083405154804380a340608340834081438082508150 box36653_5_gram366_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x20a4a2544263405164a054a0438032405410421042866483a08340515480 box36653_5_gram366_run8_eq (box36653_5_gram366_run16_eq))

def box36653_5_gram366 : Tree 11 := .close 23 0x20a4a2544263405164a054a0438032405410421042866483a083405154804380a340608340834081438082508150
private theorem box36653_5_gram366_checked : box36653_5_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram364_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram366_run (by decide +kernel)

def box36653_5_gram364 : Tree 11 := .split 4 0xa052a28540512150 0 8 (120189499548353) box36653_5_gram365 box36653_5_gram366
private theorem box36653_5_gram364_checked : box36653_5_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram362_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram364_run box36653_5_gram364_left_eq box36653_5_gram364_right_eq box36653_5_gram365_checked box36653_5_gram366_checked

def box36653_5_gram362 : Tree 11 := .split 2 0x405154a8 0 5 (120189499548353) box36653_5_gram363 box36653_5_gram364
private theorem box36653_5_gram362_checked : box36653_5_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram344_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram362_run box36653_5_gram362_left_eq box36653_5_gram362_right_eq box36653_5_gram363_checked box36653_5_gram364_checked

def box36653_5_gram344 : Tree 11 := .split 1 0xa083 5 8 (-43582074770383) box36653_5_gram345 box36653_5_gram362
private theorem box36653_5_gram344_checked : box36653_5_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram343_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram344_run box36653_5_gram344_left_eq box36653_5_gram344_right_eq box36653_5_gram345_checked box36653_5_gram362_checked

private def box36653_5_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram343_right.bind (run row36653Orientation.signs 1 0x4083))).map Grid.toRows)
private def box36653_5_gram367_run0 : Option (Grid 11) := box36653_5_gram367_run0Rows.map Grid.ofRows
private theorem box36653_5_gram367_run0_eq : (box36653_5_gram343_right.bind (run row36653Orientation.signs 1 0x4083)) = box36653_5_gram367_run0 := by decide +kernel

private theorem box36653_5_gram367_run : box36653_5_gram343_right.bind (run row36653Orientation.signs 1 0x4083) = box36653_5_gram367_run0 :=
  box36653_5_gram367_run0_eq

private def box36653_5_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram367_run0 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram367_left : Option (Grid 11) := box36653_5_gram367_leftRows.map Grid.ofRows
private theorem box36653_5_gram367_left_eq : splitChild? row36653Orientation.signs box36653_5_gram367_run0 0 0 5 8 (-43582074770383) false = box36653_5_gram367_left := by decide +kernel

private def box36653_5_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram367_run0 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram367_right : Option (Grid 11) := box36653_5_gram367_rightRows.map Grid.ofRows
private theorem box36653_5_gram367_right_eq : splitChild? row36653Orientation.signs box36653_5_gram367_run0 0 0 5 8 (-43582074770383) true = box36653_5_gram367_right := by decide +kernel

private theorem box36653_5_gram368_run : box36653_5_gram367_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram367_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram367_left

private def box36653_5_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram367_left 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram368_left : Option (Grid 11) := box36653_5_gram368_leftRows.map Grid.ofRows
private theorem box36653_5_gram368_left_eq : splitChild? row36653Orientation.signs box36653_5_gram367_left 0 0 0 5 (120189499548353) false = box36653_5_gram368_left := by decide +kernel

private def box36653_5_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram367_left 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram368_right : Option (Grid 11) := box36653_5_gram368_rightRows.map Grid.ofRows
private theorem box36653_5_gram368_right_eq : splitChild? row36653Orientation.signs box36653_5_gram367_left 0 0 0 5 (120189499548353) true = box36653_5_gram368_right := by decide +kernel

private def box36653_5_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram368_left.bind (run row36653Orientation.signs 3 0x815282102150))).map Grid.toRows)
private def box36653_5_gram369_run0 : Option (Grid 11) := box36653_5_gram369_run0Rows.map Grid.ofRows
private theorem box36653_5_gram369_run0_eq : (box36653_5_gram368_left.bind (run row36653Orientation.signs 3 0x815282102150)) = box36653_5_gram369_run0 := by decide +kernel

private theorem box36653_5_gram369_run : box36653_5_gram368_left.bind (run row36653Orientation.signs 3 0x815282102150) = box36653_5_gram369_run0 :=
  box36653_5_gram369_run0_eq

private def box36653_5_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram369_run0 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram369_left : Option (Grid 11) := box36653_5_gram369_leftRows.map Grid.ofRows
private theorem box36653_5_gram369_left_eq : splitChild? row36653Orientation.signs box36653_5_gram369_run0 0 0 0 8 (171261116067000) false = box36653_5_gram369_left := by decide +kernel

private def box36653_5_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram369_run0 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram369_right : Option (Grid 11) := box36653_5_gram369_rightRows.map Grid.ofRows
private theorem box36653_5_gram369_right_eq : splitChild? row36653Orientation.signs box36653_5_gram369_run0 0 0 0 8 (171261116067000) true = box36653_5_gram369_right := by decide +kernel

private def box36653_5_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram369_left.bind (run row36653Orientation.signs 8 0x53a8a384438054105310408343803180))).map Grid.toRows)
private def box36653_5_gram370_run0 : Option (Grid 11) := box36653_5_gram370_run0Rows.map Grid.ofRows
private theorem box36653_5_gram370_run0_eq : (box36653_5_gram369_left.bind (run row36653Orientation.signs 8 0x53a8a384438054105310408343803180)) = box36653_5_gram370_run0 := by decide +kernel

private theorem box36653_5_gram370_run : box36653_5_gram369_left.bind (run row36653Orientation.signs 8 0x53a8a384438054105310408343803180) = box36653_5_gram370_run0 :=
  box36653_5_gram370_run0_eq

private def box36653_5_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram370_run0 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram370_left : Option (Grid 11) := box36653_5_gram370_leftRows.map Grid.ofRows
private theorem box36653_5_gram370_left_eq : splitChild? row36653Orientation.signs box36653_5_gram370_run0 0 0 5 8 (-69117883029707) false = box36653_5_gram370_left := by decide +kernel

private def box36653_5_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram370_run0 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram370_right : Option (Grid 11) := box36653_5_gram370_rightRows.map Grid.ofRows
private theorem box36653_5_gram370_right_eq : splitChild? row36653Orientation.signs box36653_5_gram370_run0 0 0 5 8 (-69117883029707) true = box36653_5_gram370_right := by decide +kernel

private def box36653_5_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram370_left.bind (run row36653Orientation.signs 7 0x5380531053a8a354543131808150))).map Grid.toRows)
private def box36653_5_gram371_run0 : Option (Grid 11) := box36653_5_gram371_run0Rows.map Grid.ofRows
private theorem box36653_5_gram371_run0_eq : (box36653_5_gram370_left.bind (run row36653Orientation.signs 7 0x5380531053a8a354543131808150)) = box36653_5_gram371_run0 := by decide +kernel

private theorem box36653_5_gram371_run : box36653_5_gram370_left.bind (run row36653Orientation.signs 7 0x5380531053a8a354543131808150) = box36653_5_gram371_run0 :=
  box36653_5_gram371_run0_eq

def box36653_5_gram371 : Tree 11 := .close 7 0x5380531053a8a354543131808150
private theorem box36653_5_gram371_checked : box36653_5_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram370_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram371_run (by decide +kernel)

private def box36653_5_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram370_right.bind (run row36653Orientation.signs 2 0x50835380))).map Grid.toRows)
private def box36653_5_gram372_run0 : Option (Grid 11) := box36653_5_gram372_run0Rows.map Grid.ofRows
private theorem box36653_5_gram372_run0_eq : (box36653_5_gram370_right.bind (run row36653Orientation.signs 2 0x50835380)) = box36653_5_gram372_run0 := by decide +kernel

private theorem box36653_5_gram372_run : box36653_5_gram370_right.bind (run row36653Orientation.signs 2 0x50835380) = box36653_5_gram372_run0 :=
  box36653_5_gram372_run0_eq

def box36653_5_gram372 : Tree 11 := .close 2 0x50835380
private theorem box36653_5_gram372_checked : box36653_5_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram370_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram372_run (by decide +kernel)

def box36653_5_gram370 : Tree 11 := .split 8 0x53a8a384438054105310408343803180 5 8 (-69117883029707) box36653_5_gram371 box36653_5_gram372
private theorem box36653_5_gram370_checked : box36653_5_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram369_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram370_run box36653_5_gram370_left_eq box36653_5_gram370_right_eq box36653_5_gram371_checked box36653_5_gram372_checked

private def box36653_5_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram369_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a34243805360326054105310421053a84286a28560834083438031808210))).map Grid.toRows)
private def box36653_5_gram373_run0 : Option (Grid 11) := box36653_5_gram373_run0Rows.map Grid.ofRows
private theorem box36653_5_gram373_run0_eq : (box36653_5_gram369_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a34243805360326054105310421053a84286a28560834083438031808210)) = box36653_5_gram373_run0 := by decide +kernel

private def box36653_5_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram373_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a342438053603260541053104210))).map Grid.toRows)
private def box36653_5_gram373_run8 : Option (Grid 11) := box36653_5_gram373_run8Rows.map Grid.ofRows
private theorem box36653_5_gram373_run8_eq : (box36653_5_gram373_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a342438053603260541053104210)) = box36653_5_gram373_run8 := by decide +kernel

private def box36653_5_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram373_run8.bind (run row36653Orientation.signs 4 0x5032325053a832a8))).map Grid.toRows)
private def box36653_5_gram373_run16 : Option (Grid 11) := box36653_5_gram373_run16Rows.map Grid.ofRows
private theorem box36653_5_gram373_run16_eq : (box36653_5_gram373_run8.bind (run row36653Orientation.signs 4 0x5032325053a832a8)) = box36653_5_gram373_run16 := by decide +kernel

private theorem box36653_5_gram373_run : box36653_5_gram369_right.bind (run row36653Orientation.signs 20 0x5032325053a832a8a354a34243805360326054105310421053a84286a28560834083438031808210) = box36653_5_gram373_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x5032325053a832a8a354a34243805360326054105310421053a84286a28560834083438031808210 box36653_5_gram373_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x5032325053a832a8a354a342438053603260541053104210 box36653_5_gram373_run8_eq (box36653_5_gram373_run16_eq))

def box36653_5_gram373 : Tree 11 := .close 20 0x5032325053a832a8a354a34243805360326054105310421053a84286a28560834083438031808210
private theorem box36653_5_gram373_checked : box36653_5_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram369_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram373_run (by decide +kernel)

def box36653_5_gram369 : Tree 11 := .split 3 0x815282102150 0 8 (171261116067000) box36653_5_gram370 box36653_5_gram373
private theorem box36653_5_gram369_checked : box36653_5_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram368_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram369_run box36653_5_gram369_left_eq box36653_5_gram369_right_eq box36653_5_gram370_checked box36653_5_gram373_checked

private def box36653_5_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram368_right.bind (run row36653Orientation.signs 3 0x405121505320))).map Grid.toRows)
private def box36653_5_gram374_run0 : Option (Grid 11) := box36653_5_gram374_run0Rows.map Grid.ofRows
private theorem box36653_5_gram374_run0_eq : (box36653_5_gram368_right.bind (run row36653Orientation.signs 3 0x405121505320)) = box36653_5_gram374_run0 := by decide +kernel

private theorem box36653_5_gram374_run : box36653_5_gram368_right.bind (run row36653Orientation.signs 3 0x405121505320) = box36653_5_gram374_run0 :=
  box36653_5_gram374_run0_eq

private def box36653_5_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram374_run0 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram374_left : Option (Grid 11) := box36653_5_gram374_leftRows.map Grid.ofRows
private theorem box36653_5_gram374_left_eq : splitChild? row36653Orientation.signs box36653_5_gram374_run0 0 0 0 8 (171261116067000) false = box36653_5_gram374_left := by decide +kernel

private def box36653_5_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram374_run0 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram374_right : Option (Grid 11) := box36653_5_gram374_rightRows.map Grid.ofRows
private theorem box36653_5_gram374_right_eq : splitChild? row36653Orientation.signs box36653_5_gram374_run0 0 0 0 8 (171261116067000) true = box36653_5_gram374_right := by decide +kernel

private def box36653_5_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram374_left.bind (run row36653Orientation.signs 8 0x532053a83250853053203251315053a8a3545340541053a8a384408343803180))).map Grid.toRows)
private def box36653_5_gram375_run0 : Option (Grid 11) := box36653_5_gram375_run0Rows.map Grid.ofRows
private theorem box36653_5_gram375_run0_eq : (box36653_5_gram374_left.bind (run row36653Orientation.signs 8 0x532053a83250853053203251315053a8a3545340541053a8a384408343803180)) = box36653_5_gram375_run0 := by decide +kernel

private def box36653_5_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram375_run0.bind (run row36653Orientation.signs 8 0x532053a83250853053203251315053a8))).map Grid.toRows)
private def box36653_5_gram375_run8 : Option (Grid 11) := box36653_5_gram375_run8Rows.map Grid.ofRows
private theorem box36653_5_gram375_run8_eq : (box36653_5_gram375_run0.bind (run row36653Orientation.signs 8 0x532053a83250853053203251315053a8)) = box36653_5_gram375_run8 := by decide +kernel

private theorem box36653_5_gram375_run : box36653_5_gram374_left.bind (run row36653Orientation.signs 16 0x532053a83250853053203251315053a8a3545340541053a8a384408343803180) = box36653_5_gram375_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x532053a83250853053203251315053a8a3545340541053a8a384408343803180 box36653_5_gram375_run0_eq (box36653_5_gram375_run8_eq)

def box36653_5_gram375 : Tree 11 := .close 16 0x532053a83250853053203251315053a8a3545340541053a8a384408343803180
private theorem box36653_5_gram375_checked : box36653_5_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram374_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram375_run (by decide +kernel)

private def box36653_5_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram374_right.bind (run row36653Orientation.signs 8 0x6431316061204385614360526431543143503150653053203120541053a832a86184a35440834380534064306120541053a8a285408360526580438081208210))).map Grid.toRows)
private def box36653_5_gram376_run0 : Option (Grid 11) := box36653_5_gram376_run0Rows.map Grid.ofRows
private theorem box36653_5_gram376_run0_eq : (box36653_5_gram374_right.bind (run row36653Orientation.signs 8 0x6431316061204385614360526431543143503150653053203120541053a832a86184a35440834380534064306120541053a8a285408360526580438081208210)) = box36653_5_gram376_run0 := by decide +kernel

private def box36653_5_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram376_run0.bind (run row36653Orientation.signs 8 0x6431316061204385614360526431543143503150653053203120541053a832a86184a354408343805340643061205410))).map Grid.toRows)
private def box36653_5_gram376_run8 : Option (Grid 11) := box36653_5_gram376_run8Rows.map Grid.ofRows
private theorem box36653_5_gram376_run8_eq : (box36653_5_gram376_run0.bind (run row36653Orientation.signs 8 0x6431316061204385614360526431543143503150653053203120541053a832a86184a354408343805340643061205410)) = box36653_5_gram376_run8 := by decide +kernel

private def box36653_5_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram376_run8.bind (run row36653Orientation.signs 8 0x6431316061204385614360526431543143503150653053203120541053a832a8))).map Grid.toRows)
private def box36653_5_gram376_run16 : Option (Grid 11) := box36653_5_gram376_run16Rows.map Grid.ofRows
private theorem box36653_5_gram376_run16_eq : (box36653_5_gram376_run8.bind (run row36653Orientation.signs 8 0x6431316061204385614360526431543143503150653053203120541053a832a8)) = box36653_5_gram376_run16 := by decide +kernel

private def box36653_5_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram376_run16.bind (run row36653Orientation.signs 8 0x64313160612043856143605264315431))).map Grid.toRows)
private def box36653_5_gram376_run24 : Option (Grid 11) := box36653_5_gram376_run24Rows.map Grid.ofRows
private theorem box36653_5_gram376_run24_eq : (box36653_5_gram376_run16.bind (run row36653Orientation.signs 8 0x64313160612043856143605264315431)) = box36653_5_gram376_run24 := by decide +kernel

private theorem box36653_5_gram376_run : box36653_5_gram374_right.bind (run row36653Orientation.signs 32 0x6431316061204385614360526431543143503150653053203120541053a832a86184a35440834380534064306120541053a8a285408360526580438081208210) = box36653_5_gram376_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x6431316061204385614360526431543143503150653053203120541053a832a86184a35440834380534064306120541053a8a285408360526580438081208210 box36653_5_gram376_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x6431316061204385614360526431543143503150653053203120541053a832a86184a354408343805340643061205410 box36653_5_gram376_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x6431316061204385614360526431543143503150653053203120541053a832a8 box36653_5_gram376_run16_eq (box36653_5_gram376_run24_eq)))

def box36653_5_gram376 : Tree 11 := .close 32 0x6431316061204385614360526431543143503150653053203120541053a832a86184a35440834380534064306120541053a8a285408360526580438081208210
private theorem box36653_5_gram376_checked : box36653_5_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram374_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram376_run (by decide +kernel)

def box36653_5_gram374 : Tree 11 := .split 3 0x405121505320 0 8 (171261116067000) box36653_5_gram375 box36653_5_gram376
private theorem box36653_5_gram374_checked : box36653_5_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram368_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram374_run box36653_5_gram374_left_eq box36653_5_gram374_right_eq box36653_5_gram375_checked box36653_5_gram376_checked

def box36653_5_gram368 : Tree 11 := .split 0 0x0 0 5 (120189499548353) box36653_5_gram369 box36653_5_gram374
private theorem box36653_5_gram368_checked : box36653_5_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram367_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram368_run box36653_5_gram368_left_eq box36653_5_gram368_right_eq box36653_5_gram369_checked box36653_5_gram374_checked

private def box36653_5_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram367_right.bind (run row36653Orientation.signs 5 0x40834380405154a853a8))).map Grid.toRows)
private def box36653_5_gram377_run0 : Option (Grid 11) := box36653_5_gram377_run0Rows.map Grid.ofRows
private theorem box36653_5_gram377_run0_eq : (box36653_5_gram367_right.bind (run row36653Orientation.signs 5 0x40834380405154a853a8)) = box36653_5_gram377_run0 := by decide +kernel

private theorem box36653_5_gram377_run : box36653_5_gram367_right.bind (run row36653Orientation.signs 5 0x40834380405154a853a8) = box36653_5_gram377_run0 :=
  box36653_5_gram377_run0_eq

private def box36653_5_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram377_run0 0 0 0 5 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram377_left : Option (Grid 11) := box36653_5_gram377_leftRows.map Grid.ofRows
private theorem box36653_5_gram377_left_eq : splitChild? row36653Orientation.signs box36653_5_gram377_run0 0 0 0 5 (120189499548353) false = box36653_5_gram377_left := by decide +kernel

private def box36653_5_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram377_run0 0 0 0 5 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram377_right : Option (Grid 11) := box36653_5_gram377_rightRows.map Grid.ofRows
private theorem box36653_5_gram377_right_eq : splitChild? row36653Orientation.signs box36653_5_gram377_run0 0 0 0 5 (120189499548353) true = box36653_5_gram377_right := by decide +kernel

private def box36653_5_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram377_left.bind (run row36653Orientation.signs 8 0xa3855380531031808152825021505410))).map Grid.toRows)
private def box36653_5_gram378_run0 : Option (Grid 11) := box36653_5_gram378_run0Rows.map Grid.ofRows
private theorem box36653_5_gram378_run0_eq : (box36653_5_gram377_left.bind (run row36653Orientation.signs 8 0xa3855380531031808152825021505410)) = box36653_5_gram378_run0 := by decide +kernel

private theorem box36653_5_gram378_run : box36653_5_gram377_left.bind (run row36653Orientation.signs 8 0xa3855380531031808152825021505410) = box36653_5_gram378_run0 :=
  box36653_5_gram378_run0_eq

private def box36653_5_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram378_run0 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram378_left : Option (Grid 11) := box36653_5_gram378_leftRows.map Grid.ofRows
private theorem box36653_5_gram378_left_eq : splitChild? row36653Orientation.signs box36653_5_gram378_run0 0 0 0 8 (171261116067000) false = box36653_5_gram378_left := by decide +kernel

private def box36653_5_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram378_run0 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram378_right : Option (Grid 11) := box36653_5_gram378_rightRows.map Grid.ofRows
private theorem box36653_5_gram378_right_eq : splitChild? row36653Orientation.signs box36653_5_gram378_run0 0 0 0 8 (171261116067000) true = box36653_5_gram378_right := by decide +kernel

private def box36653_5_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram378_left.bind (run row36653Orientation.signs 7 0xa054a04343805410a08340515480))).map Grid.toRows)
private def box36653_5_gram379_run0 : Option (Grid 11) := box36653_5_gram379_run0Rows.map Grid.ofRows
private theorem box36653_5_gram379_run0_eq : (box36653_5_gram378_left.bind (run row36653Orientation.signs 7 0xa054a04343805410a08340515480)) = box36653_5_gram379_run0 := by decide +kernel

private theorem box36653_5_gram379_run : box36653_5_gram378_left.bind (run row36653Orientation.signs 7 0xa054a04343805410a08340515480) = box36653_5_gram379_run0 :=
  box36653_5_gram379_run0_eq

def box36653_5_gram379 : Tree 11 := .close 7 0xa054a04343805410a08340515480
private theorem box36653_5_gram379_checked : box36653_5_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram378_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram379_run (by decide +kernel)

private def box36653_5_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram378_right.bind (run row36653Orientation.signs 7 0x853053a4a3545410438540834380))).map Grid.toRows)
private def box36653_5_gram380_run0 : Option (Grid 11) := box36653_5_gram380_run0Rows.map Grid.ofRows
private theorem box36653_5_gram380_run0_eq : (box36653_5_gram378_right.bind (run row36653Orientation.signs 7 0x853053a4a3545410438540834380)) = box36653_5_gram380_run0 := by decide +kernel

private theorem box36653_5_gram380_run : box36653_5_gram378_right.bind (run row36653Orientation.signs 7 0x853053a4a3545410438540834380) = box36653_5_gram380_run0 :=
  box36653_5_gram380_run0_eq

def box36653_5_gram380 : Tree 11 := .close 7 0x853053a4a3545410438540834380
private theorem box36653_5_gram380_checked : box36653_5_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram378_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram380_run (by decide +kernel)

def box36653_5_gram378 : Tree 11 := .split 8 0xa3855380531031808152825021505410 0 8 (171261116067000) box36653_5_gram379 box36653_5_gram380
private theorem box36653_5_gram378_checked : box36653_5_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram377_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram378_run box36653_5_gram378_left_eq box36653_5_gram378_right_eq box36653_5_gram379_checked box36653_5_gram380_checked

private def box36653_5_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram377_right.bind (run row36653Orientation.signs 8 0x532053a432a4a25442636453543153603260315053403140438553a4a35440636052541043856584a38464834083654353404286438565825380534054108210405121505320))).map Grid.toRows)
private def box36653_5_gram381_run0 : Option (Grid 11) := box36653_5_gram381_run0Rows.map Grid.ofRows
private theorem box36653_5_gram381_run0_eq : (box36653_5_gram377_right.bind (run row36653Orientation.signs 8 0x532053a432a4a25442636453543153603260315053403140438553a4a35440636052541043856584a38464834083654353404286438565825380534054108210405121505320)) = box36653_5_gram381_run0 := by decide +kernel

private def box36653_5_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram381_run0.bind (run row36653Orientation.signs 8 0x532053a432a4a25442636453543153603260315053403140438553a4a35440636052541043856584a384648340836543534042864385))).map Grid.toRows)
private def box36653_5_gram381_run8 : Option (Grid 11) := box36653_5_gram381_run8Rows.map Grid.ofRows
private theorem box36653_5_gram381_run8_eq : (box36653_5_gram381_run0.bind (run row36653Orientation.signs 8 0x532053a432a4a25442636453543153603260315053403140438553a4a35440636052541043856584a384648340836543534042864385)) = box36653_5_gram381_run8 := by decide +kernel

private def box36653_5_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram381_run8.bind (run row36653Orientation.signs 8 0x532053a432a4a25442636453543153603260315053403140438553a4a3544063605254104385))).map Grid.toRows)
private def box36653_5_gram381_run16 : Option (Grid 11) := box36653_5_gram381_run16Rows.map Grid.ofRows
private theorem box36653_5_gram381_run16_eq : (box36653_5_gram381_run8.bind (run row36653Orientation.signs 8 0x532053a432a4a25442636453543153603260315053403140438553a4a3544063605254104385)) = box36653_5_gram381_run16 := by decide +kernel

private def box36653_5_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram381_run16.bind (run row36653Orientation.signs 8 0x532053a432a4a2544263645354315360326031505340))).map Grid.toRows)
private def box36653_5_gram381_run24 : Option (Grid 11) := box36653_5_gram381_run24Rows.map Grid.ofRows
private theorem box36653_5_gram381_run24_eq : (box36653_5_gram381_run16.bind (run row36653Orientation.signs 8 0x532053a432a4a2544263645354315360326031505340)) = box36653_5_gram381_run24 := by decide +kernel

private def box36653_5_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram381_run24.bind (run row36653Orientation.signs 3 0x532053a432a4))).map Grid.toRows)
private def box36653_5_gram381_run32 : Option (Grid 11) := box36653_5_gram381_run32Rows.map Grid.ofRows
private theorem box36653_5_gram381_run32_eq : (box36653_5_gram381_run24.bind (run row36653Orientation.signs 3 0x532053a432a4)) = box36653_5_gram381_run32 := by decide +kernel

private theorem box36653_5_gram381_run : box36653_5_gram377_right.bind (run row36653Orientation.signs 35 0x532053a432a4a25442636453543153603260315053403140438553a4a35440636052541043856584a38464834083654353404286438565825380534054108210405121505320) = box36653_5_gram381_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x532053a432a4a25442636453543153603260315053403140438553a4a35440636052541043856584a38464834083654353404286438565825380534054108210405121505320 box36653_5_gram381_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x532053a432a4a25442636453543153603260315053403140438553a4a35440636052541043856584a384648340836543534042864385 box36653_5_gram381_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x532053a432a4a25442636453543153603260315053403140438553a4a3544063605254104385 box36653_5_gram381_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x532053a432a4a2544263645354315360326031505340 box36653_5_gram381_run24_eq (box36653_5_gram381_run32_eq))))

def box36653_5_gram381 : Tree 11 := .close 35 0x532053a432a4a25442636453543153603260315053403140438553a4a35440636052541043856584a38464834083654353404286438565825380534054108210405121505320
private theorem box36653_5_gram381_checked : box36653_5_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram377_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram381_run (by decide +kernel)

def box36653_5_gram377 : Tree 11 := .split 5 0x40834380405154a853a8 0 5 (120189499548353) box36653_5_gram378 box36653_5_gram381
private theorem box36653_5_gram377_checked : box36653_5_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram367_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram377_run box36653_5_gram377_left_eq box36653_5_gram377_right_eq box36653_5_gram378_checked box36653_5_gram381_checked

def box36653_5_gram367 : Tree 11 := .split 1 0x4083 5 8 (-43582074770383) box36653_5_gram368 box36653_5_gram377
private theorem box36653_5_gram367_checked : box36653_5_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram343_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram367_run box36653_5_gram367_left_eq box36653_5_gram367_right_eq box36653_5_gram368_checked box36653_5_gram377_checked

def box36653_5_gram343 : Tree 11 := .split 0 0x0 0 8 (145725307807677) box36653_5_gram344 box36653_5_gram367
theorem box36653_5_gram343_checked : box36653_5_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram342_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram343_run box36653_5_gram343_left_eq box36653_5_gram343_right_eq box36653_5_gram344_checked box36653_5_gram367_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
