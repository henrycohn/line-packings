module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_7_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram343_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_7_gram344_run0 : Option (Grid 12) := box27031_7_gram344_run0Rows.map Grid.ofRows
private theorem box27031_7_gram344_run0_eq : (box27031_7_gram343_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_7_gram344_run0 := by decide +kernel

private theorem box27031_7_gram344_run : box27031_7_gram343_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_7_gram344_run0 :=
  box27031_7_gram344_run0_eq

private def box27031_7_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram344_run0 0 0 0 7 (88290880930018) false).map Grid.toRows)
private def box27031_7_gram344_left : Option (Grid 12) := box27031_7_gram344_leftRows.map Grid.ofRows
private theorem box27031_7_gram344_left_eq : splitChild? row27031Orientation.signs box27031_7_gram344_run0 0 0 0 7 (88290880930018) false = box27031_7_gram344_left := by decide +kernel

private def box27031_7_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram344_run0 0 0 0 7 (88290880930018) true).map Grid.toRows)
private def box27031_7_gram344_right : Option (Grid 12) := box27031_7_gram344_rightRows.map Grid.ofRows
private theorem box27031_7_gram344_right_eq : splitChild? row27031Orientation.signs box27031_7_gram344_run0 0 0 0 7 (88290880930018) true = box27031_7_gram344_right := by decide +kernel

private def box27031_7_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram344_left.bind (run row27031Orientation.signs 3 0x907242707340))).map Grid.toRows)
private def box27031_7_gram345_run0 : Option (Grid 12) := box27031_7_gram345_run0Rows.map Grid.ofRows
private theorem box27031_7_gram345_run0_eq : (box27031_7_gram344_left.bind (run row27031Orientation.signs 3 0x907242707340)) = box27031_7_gram345_run0 := by decide +kernel

private theorem box27031_7_gram345_run : box27031_7_gram344_left.bind (run row27031Orientation.signs 3 0x907242707340) = box27031_7_gram345_run0 :=
  box27031_7_gram345_run0_eq

private def box27031_7_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram345_run0 0 0 0 10 (29257607385174) false).map Grid.toRows)
private def box27031_7_gram345_left : Option (Grid 12) := box27031_7_gram345_leftRows.map Grid.ofRows
private theorem box27031_7_gram345_left_eq : splitChild? row27031Orientation.signs box27031_7_gram345_run0 0 0 0 10 (29257607385174) false = box27031_7_gram345_left := by decide +kernel

private def box27031_7_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram345_run0 0 0 0 10 (29257607385174) true).map Grid.toRows)
private def box27031_7_gram345_right : Option (Grid 12) := box27031_7_gram345_rightRows.map Grid.ofRows
private theorem box27031_7_gram345_right_eq : splitChild? row27031Orientation.signs box27031_7_gram345_run0 0 0 0 10 (29257607385174) true = box27031_7_gram345_right := by decide +kernel

private def box27031_7_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram345_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram346_run0 : Option (Grid 12) := box27031_7_gram346_run0Rows.map Grid.ofRows
private theorem box27031_7_gram346_run0_eq : (box27031_7_gram345_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram346_run0 := by decide +kernel

private theorem box27031_7_gram346_run : box27031_7_gram345_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram346_run0 :=
  box27031_7_gram346_run0_eq

private def box27031_7_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram346_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram346_left : Option (Grid 12) := box27031_7_gram346_leftRows.map Grid.ofRows
private theorem box27031_7_gram346_left_eq : splitChild? row27031Orientation.signs box27031_7_gram346_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram346_left := by decide +kernel

private def box27031_7_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram346_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram346_right : Option (Grid 12) := box27031_7_gram346_rightRows.map Grid.ofRows
private theorem box27031_7_gram346_right_eq : splitChild? row27031Orientation.signs box27031_7_gram346_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram346_right := by decide +kernel

private def box27031_7_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram346_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_7_gram347_run0 : Option (Grid 12) := box27031_7_gram347_run0Rows.map Grid.ofRows
private theorem box27031_7_gram347_run0_eq : (box27031_7_gram346_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_7_gram347_run0 := by decide +kernel

private theorem box27031_7_gram347_run : box27031_7_gram346_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_7_gram347_run0 :=
  box27031_7_gram347_run0_eq

private def box27031_7_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram347_run0 0 0 0 7 (54718741201399) false).map Grid.toRows)
private def box27031_7_gram347_left : Option (Grid 12) := box27031_7_gram347_leftRows.map Grid.ofRows
private theorem box27031_7_gram347_left_eq : splitChild? row27031Orientation.signs box27031_7_gram347_run0 0 0 0 7 (54718741201399) false = box27031_7_gram347_left := by decide +kernel

private def box27031_7_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram347_run0 0 0 0 7 (54718741201399) true).map Grid.toRows)
private def box27031_7_gram347_right : Option (Grid 12) := box27031_7_gram347_rightRows.map Grid.ofRows
private theorem box27031_7_gram347_right_eq : splitChild? row27031Orientation.signs box27031_7_gram347_run0 0 0 0 7 (54718741201399) true = box27031_7_gram347_right := by decide +kernel

private def box27031_7_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram347_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470))).map Grid.toRows)
private def box27031_7_gram348_run0 : Option (Grid 12) := box27031_7_gram348_run0Rows.map Grid.ofRows
private theorem box27031_7_gram348_run0_eq : (box27031_7_gram347_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470)) = box27031_7_gram348_run0 := by decide +kernel

private theorem box27031_7_gram348_run : box27031_7_gram347_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470) = box27031_7_gram348_run0 :=
  box27031_7_gram348_run0_eq

def box27031_7_gram348 : Tree 12 := .close 4 0xa497a94090a7a470
private theorem box27031_7_gram348_checked : box27031_7_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram347_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram348_run (by decide +kernel)

private def box27031_7_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram347_right.bind (run row27031Orientation.signs 6 0x9041917471407130734073a0))).map Grid.toRows)
private def box27031_7_gram349_run0 : Option (Grid 12) := box27031_7_gram349_run0Rows.map Grid.ofRows
private theorem box27031_7_gram349_run0_eq : (box27031_7_gram347_right.bind (run row27031Orientation.signs 6 0x9041917471407130734073a0)) = box27031_7_gram349_run0 := by decide +kernel

private theorem box27031_7_gram349_run : box27031_7_gram347_right.bind (run row27031Orientation.signs 6 0x9041917471407130734073a0) = box27031_7_gram349_run0 :=
  box27031_7_gram349_run0_eq

private def box27031_7_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram349_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram349_left : Option (Grid 12) := box27031_7_gram349_leftRows.map Grid.ofRows
private theorem box27031_7_gram349_left_eq : splitChild? row27031Orientation.signs box27031_7_gram349_run0 0 0 0 10 (5657509607259) false = box27031_7_gram349_left := by decide +kernel

private def box27031_7_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram349_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram349_right : Option (Grid 12) := box27031_7_gram349_rightRows.map Grid.ofRows
private theorem box27031_7_gram349_right_eq : splitChild? row27031Orientation.signs box27031_7_gram349_run0 0 0 0 10 (5657509607259) true = box27031_7_gram349_right := by decide +kernel

private def box27031_7_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram349_left.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_7_gram350_run0 : Option (Grid 12) := box27031_7_gram350_run0Rows.map Grid.ofRows
private theorem box27031_7_gram350_run0_eq : (box27031_7_gram349_left.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_7_gram350_run0 := by decide +kernel

private theorem box27031_7_gram350_run : box27031_7_gram349_left.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_7_gram350_run0 :=
  box27031_7_gram350_run0_eq

private def box27031_7_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram350_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram350_left : Option (Grid 12) := box27031_7_gram350_leftRows.map Grid.ofRows
private theorem box27031_7_gram350_left_eq : splitChild? row27031Orientation.signs box27031_7_gram350_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram350_left := by decide +kernel

private def box27031_7_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram350_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram350_right : Option (Grid 12) := box27031_7_gram350_rightRows.map Grid.ofRows
private theorem box27031_7_gram350_right_eq : splitChild? row27031Orientation.signs box27031_7_gram350_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram350_right := by decide +kernel

private def box27031_7_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram350_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974))).map Grid.toRows)
private def box27031_7_gram351_run0 : Option (Grid 12) := box27031_7_gram351_run0Rows.map Grid.ofRows
private theorem box27031_7_gram351_run0_eq : (box27031_7_gram350_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974)) = box27031_7_gram351_run0 := by decide +kernel

private theorem box27031_7_gram351_run : box27031_7_gram350_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974) = box27031_7_gram351_run0 :=
  box27031_7_gram351_run0_eq

def box27031_7_gram351 : Tree 12 := .close 6 0x9074907292a0a97090a4a974
private theorem box27031_7_gram351_checked : box27031_7_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram350_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram351_run (by decide +kernel)

private def box27031_7_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram350_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_7_gram352_run0 : Option (Grid 12) := box27031_7_gram352_run0Rows.map Grid.ofRows
private theorem box27031_7_gram352_run0_eq : (box27031_7_gram350_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_7_gram352_run0 := by decide +kernel

private theorem box27031_7_gram352_run : box27031_7_gram350_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_7_gram352_run0 :=
  box27031_7_gram352_run0_eq

def box27031_7_gram352 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_7_gram352_checked : box27031_7_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram350_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram352_run (by decide +kernel)

def box27031_7_gram350 : Tree 12 := .split 2 0xa470a270 4 7 (-183543774278827) box27031_7_gram351 box27031_7_gram352
private theorem box27031_7_gram350_checked : box27031_7_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram349_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram350_run box27031_7_gram350_left_eq box27031_7_gram350_right_eq box27031_7_gram351_checked box27031_7_gram352_checked

private def box27031_7_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram349_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_7_gram353_run0 : Option (Grid 12) := box27031_7_gram353_run0Rows.map Grid.ofRows
private theorem box27031_7_gram353_run0_eq : (box27031_7_gram349_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_7_gram353_run0 := by decide +kernel

private theorem box27031_7_gram353_run : box27031_7_gram349_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_7_gram353_run0 :=
  box27031_7_gram353_run0_eq

private def box27031_7_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram353_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram353_left : Option (Grid 12) := box27031_7_gram353_leftRows.map Grid.ofRows
private theorem box27031_7_gram353_left_eq : splitChild? row27031Orientation.signs box27031_7_gram353_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram353_left := by decide +kernel

private def box27031_7_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram353_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram353_right : Option (Grid 12) := box27031_7_gram353_rightRows.map Grid.ofRows
private theorem box27031_7_gram353_right_eq : splitChild? row27031Orientation.signs box27031_7_gram353_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram353_right := by decide +kernel

private def box27031_7_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram353_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_7_gram354_run0 : Option (Grid 12) := box27031_7_gram354_run0Rows.map Grid.ofRows
private theorem box27031_7_gram354_run0_eq : (box27031_7_gram353_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_7_gram354_run0 := by decide +kernel

private theorem box27031_7_gram354_run : box27031_7_gram353_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_7_gram354_run0 :=
  box27031_7_gram354_run0_eq

def box27031_7_gram354 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_7_gram354_checked : box27031_7_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram353_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram354_run (by decide +kernel)

private def box27031_7_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram353_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_7_gram355_run0 : Option (Grid 12) := box27031_7_gram355_run0Rows.map Grid.ofRows
private theorem box27031_7_gram355_run0_eq : (box27031_7_gram353_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_7_gram355_run0 := by decide +kernel

private theorem box27031_7_gram355_run : box27031_7_gram353_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_7_gram355_run0 :=
  box27031_7_gram355_run0_eq

def box27031_7_gram355 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_7_gram355_checked : box27031_7_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram353_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram355_run (by decide +kernel)

def box27031_7_gram353 : Tree 12 := .split 1 0xa270 4 7 (-183543774278827) box27031_7_gram354 box27031_7_gram355
private theorem box27031_7_gram353_checked : box27031_7_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram349_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram353_run box27031_7_gram353_left_eq box27031_7_gram353_right_eq box27031_7_gram354_checked box27031_7_gram355_checked

def box27031_7_gram349 : Tree 12 := .split 6 0x9041917471407130734073a0 0 10 (5657509607259) box27031_7_gram350 box27031_7_gram353
private theorem box27031_7_gram349_checked : box27031_7_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram347_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram349_run box27031_7_gram349_left_eq box27031_7_gram349_right_eq box27031_7_gram350_checked box27031_7_gram353_checked

def box27031_7_gram347 : Tree 12 := .split 1 0xa497 0 7 (54718741201399) box27031_7_gram348 box27031_7_gram349
private theorem box27031_7_gram347_checked : box27031_7_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram346_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram347_run box27031_7_gram347_left_eq box27031_7_gram347_right_eq box27031_7_gram348_checked box27031_7_gram349_checked

private def box27031_7_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram346_right.bind (run row27031Orientation.signs 2 0x73a0a470))).map Grid.toRows)
private def box27031_7_gram356_run0 : Option (Grid 12) := box27031_7_gram356_run0Rows.map Grid.ofRows
private theorem box27031_7_gram356_run0_eq : (box27031_7_gram346_right.bind (run row27031Orientation.signs 2 0x73a0a470)) = box27031_7_gram356_run0 := by decide +kernel

private theorem box27031_7_gram356_run : box27031_7_gram346_right.bind (run row27031Orientation.signs 2 0x73a0a470) = box27031_7_gram356_run0 :=
  box27031_7_gram356_run0_eq

private def box27031_7_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram356_run0 0 0 0 7 (54718741201399) false).map Grid.toRows)
private def box27031_7_gram356_left : Option (Grid 12) := box27031_7_gram356_leftRows.map Grid.ofRows
private theorem box27031_7_gram356_left_eq : splitChild? row27031Orientation.signs box27031_7_gram356_run0 0 0 0 7 (54718741201399) false = box27031_7_gram356_left := by decide +kernel

private def box27031_7_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram356_run0 0 0 0 7 (54718741201399) true).map Grid.toRows)
private def box27031_7_gram356_right : Option (Grid 12) := box27031_7_gram356_rightRows.map Grid.ofRows
private theorem box27031_7_gram356_right_eq : splitChild? row27031Orientation.signs box27031_7_gram356_run0 0 0 0 7 (54718741201399) true = box27031_7_gram356_right := by decide +kernel

private def box27031_7_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram356_left.bind (run row27031Orientation.signs 14 0xa09790a4a9749041a94074a990a7a497a974917474a0a47071407130))).map Grid.toRows)
private def box27031_7_gram357_run0 : Option (Grid 12) := box27031_7_gram357_run0Rows.map Grid.ofRows
private theorem box27031_7_gram357_run0_eq : (box27031_7_gram356_left.bind (run row27031Orientation.signs 14 0xa09790a4a9749041a94074a990a7a497a974917474a0a47071407130)) = box27031_7_gram357_run0 := by decide +kernel

private theorem box27031_7_gram357_run : box27031_7_gram356_left.bind (run row27031Orientation.signs 14 0xa09790a4a9749041a94074a990a7a497a974917474a0a47071407130) = box27031_7_gram357_run0 :=
  box27031_7_gram357_run0_eq

def box27031_7_gram357 : Tree 12 := .close 14 0xa09790a4a9749041a94074a990a7a497a974917474a0a47071407130
private theorem box27031_7_gram357_checked : box27031_7_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram356_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram357_run (by decide +kernel)

private def box27031_7_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram356_right.bind (run row27031Orientation.signs 7 0x21309174327073407140713073a0))).map Grid.toRows)
private def box27031_7_gram358_run0 : Option (Grid 12) := box27031_7_gram358_run0Rows.map Grid.ofRows
private theorem box27031_7_gram358_run0_eq : (box27031_7_gram356_right.bind (run row27031Orientation.signs 7 0x21309174327073407140713073a0)) = box27031_7_gram358_run0 := by decide +kernel

private theorem box27031_7_gram358_run : box27031_7_gram356_right.bind (run row27031Orientation.signs 7 0x21309174327073407140713073a0) = box27031_7_gram358_run0 :=
  box27031_7_gram358_run0_eq

private def box27031_7_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram358_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram358_left : Option (Grid 12) := box27031_7_gram358_leftRows.map Grid.ofRows
private theorem box27031_7_gram358_left_eq : splitChild? row27031Orientation.signs box27031_7_gram358_run0 0 0 0 10 (5657509607259) false = box27031_7_gram358_left := by decide +kernel

private def box27031_7_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram358_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram358_right : Option (Grid 12) := box27031_7_gram358_rightRows.map Grid.ofRows
private theorem box27031_7_gram358_right_eq : splitChild? row27031Orientation.signs box27031_7_gram358_run0 0 0 0 10 (5657509607259) true = box27031_7_gram358_right := by decide +kernel

private def box27031_7_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram358_left.bind (run row27031Orientation.signs 12 0x429792a1a940a140907292a1a97142a021a0a470a270a140))).map Grid.toRows)
private def box27031_7_gram359_run0 : Option (Grid 12) := box27031_7_gram359_run0Rows.map Grid.ofRows
private theorem box27031_7_gram359_run0_eq : (box27031_7_gram358_left.bind (run row27031Orientation.signs 12 0x429792a1a940a140907292a1a97142a021a0a470a270a140)) = box27031_7_gram359_run0 := by decide +kernel

private theorem box27031_7_gram359_run : box27031_7_gram358_left.bind (run row27031Orientation.signs 12 0x429792a1a940a140907292a1a97142a021a0a470a270a140) = box27031_7_gram359_run0 :=
  box27031_7_gram359_run0_eq

def box27031_7_gram359 : Tree 12 := .close 12 0x429792a1a940a140907292a1a97142a021a0a470a270a140
private theorem box27031_7_gram359_checked : box27031_7_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram358_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram359_run (by decide +kernel)

private def box27031_7_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram358_right.bind (run row27031Orientation.signs 32 0xa094a9749074907292a1a97174a0a940a497a940907292818270804387a084a0804384a082a0804384a0804384a0804384a0804384a080a321a0a270a340a140))).map Grid.toRows)
private def box27031_7_gram360_run0 : Option (Grid 12) := box27031_7_gram360_run0Rows.map Grid.ofRows
private theorem box27031_7_gram360_run0_eq : (box27031_7_gram358_right.bind (run row27031Orientation.signs 32 0xa094a9749074907292a1a97174a0a940a497a940907292818270804387a084a0804384a082a0804384a0804384a0804384a0804384a080a321a0a270a340a140)) = box27031_7_gram360_run0 := by decide +kernel

private theorem box27031_7_gram360_run : box27031_7_gram358_right.bind (run row27031Orientation.signs 32 0xa094a9749074907292a1a97174a0a940a497a940907292818270804387a084a0804384a082a0804384a0804384a0804384a0804384a080a321a0a270a340a140) = box27031_7_gram360_run0 :=
  box27031_7_gram360_run0_eq

def box27031_7_gram360 : Tree 12 := .close 32 0xa094a9749074907292a1a97174a0a940a497a940907292818270804387a084a0804384a082a0804384a0804384a0804384a0804384a080a321a0a270a340a140
private theorem box27031_7_gram360_checked : box27031_7_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram358_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram360_run (by decide +kernel)

def box27031_7_gram358 : Tree 12 := .split 7 0x21309174327073407140713073a0 0 10 (5657509607259) box27031_7_gram359 box27031_7_gram360
private theorem box27031_7_gram358_checked : box27031_7_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram356_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram358_run box27031_7_gram358_left_eq box27031_7_gram358_right_eq box27031_7_gram359_checked box27031_7_gram360_checked

def box27031_7_gram356 : Tree 12 := .split 2 0x73a0a470 0 7 (54718741201399) box27031_7_gram357 box27031_7_gram358
private theorem box27031_7_gram356_checked : box27031_7_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram346_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram356_run box27031_7_gram356_left_eq box27031_7_gram356_right_eq box27031_7_gram357_checked box27031_7_gram358_checked

def box27031_7_gram346 : Tree 12 := .split 1 0xa430 4 7 (-160344178163677) box27031_7_gram347 box27031_7_gram356
private theorem box27031_7_gram346_checked : box27031_7_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram345_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram346_run box27031_7_gram346_left_eq box27031_7_gram346_right_eq box27031_7_gram347_checked box27031_7_gram356_checked

private def box27031_7_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram345_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430))).map Grid.toRows)
private def box27031_7_gram361_run0 : Option (Grid 12) := box27031_7_gram361_run0Rows.map Grid.ofRows
private theorem box27031_7_gram361_run0_eq : (box27031_7_gram345_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430)) = box27031_7_gram361_run0 := by decide +kernel

private theorem box27031_7_gram361_run : box27031_7_gram345_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430) = box27031_7_gram361_run0 :=
  box27031_7_gram361_run0_eq

private def box27031_7_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram361_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram361_left : Option (Grid 12) := box27031_7_gram361_leftRows.map Grid.ofRows
private theorem box27031_7_gram361_left_eq : splitChild? row27031Orientation.signs box27031_7_gram361_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram361_left := by decide +kernel

private def box27031_7_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram361_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram361_right : Option (Grid 12) := box27031_7_gram361_rightRows.map Grid.ofRows
private theorem box27031_7_gram361_right_eq : splitChild? row27031Orientation.signs box27031_7_gram361_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram361_right := by decide +kernel

private def box27031_7_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram361_left.bind (run row27031Orientation.signs 4 0x54a1a140a4977340))).map Grid.toRows)
private def box27031_7_gram362_run0 : Option (Grid 12) := box27031_7_gram362_run0Rows.map Grid.ofRows
private theorem box27031_7_gram362_run0_eq : (box27031_7_gram361_left.bind (run row27031Orientation.signs 4 0x54a1a140a4977340)) = box27031_7_gram362_run0 := by decide +kernel

private theorem box27031_7_gram362_run : box27031_7_gram361_left.bind (run row27031Orientation.signs 4 0x54a1a140a4977340) = box27031_7_gram362_run0 :=
  box27031_7_gram362_run0_eq

private def box27031_7_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram362_run0 0 0 0 7 (54718741201399) false).map Grid.toRows)
private def box27031_7_gram362_left : Option (Grid 12) := box27031_7_gram362_leftRows.map Grid.ofRows
private theorem box27031_7_gram362_left_eq : splitChild? row27031Orientation.signs box27031_7_gram362_run0 0 0 0 7 (54718741201399) false = box27031_7_gram362_left := by decide +kernel

private def box27031_7_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram362_run0 0 0 0 7 (54718741201399) true).map Grid.toRows)
private def box27031_7_gram362_right : Option (Grid 12) := box27031_7_gram362_rightRows.map Grid.ofRows
private theorem box27031_7_gram362_right_eq : splitChild? row27031Orientation.signs box27031_7_gram362_run0 0 0 0 7 (54718741201399) true = box27031_7_gram362_right := by decide +kernel

private def box27031_7_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram362_left.bind (run row27031Orientation.signs 9 0x541050a49041541050a49174907271407130))).map Grid.toRows)
private def box27031_7_gram363_run0 : Option (Grid 12) := box27031_7_gram363_run0Rows.map Grid.ofRows
private theorem box27031_7_gram363_run0_eq : (box27031_7_gram362_left.bind (run row27031Orientation.signs 9 0x541050a49041541050a49174907271407130)) = box27031_7_gram363_run0 := by decide +kernel

private theorem box27031_7_gram363_run : box27031_7_gram362_left.bind (run row27031Orientation.signs 9 0x541050a49041541050a49174907271407130) = box27031_7_gram363_run0 :=
  box27031_7_gram363_run0_eq

private def box27031_7_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram363_run0 0 0 0 10 (52857705163089) false).map Grid.toRows)
private def box27031_7_gram363_left : Option (Grid 12) := box27031_7_gram363_leftRows.map Grid.ofRows
private theorem box27031_7_gram363_left_eq : splitChild? row27031Orientation.signs box27031_7_gram363_run0 0 0 0 10 (52857705163089) false = box27031_7_gram363_left := by decide +kernel

private def box27031_7_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram363_run0 0 0 0 10 (52857705163089) true).map Grid.toRows)
private def box27031_7_gram363_right : Option (Grid 12) := box27031_7_gram363_rightRows.map Grid.ofRows
private theorem box27031_7_gram363_right_eq : splitChild? row27031Orientation.signs box27031_7_gram363_run0 0 0 0 10 (52857705163089) true = box27031_7_gram363_right := by decide +kernel

private def box27031_7_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram363_left.bind (run row27031Orientation.signs 3 0xa497a940a470))).map Grid.toRows)
private def box27031_7_gram364_run0 : Option (Grid 12) := box27031_7_gram364_run0Rows.map Grid.ofRows
private theorem box27031_7_gram364_run0_eq : (box27031_7_gram363_left.bind (run row27031Orientation.signs 3 0xa497a940a470)) = box27031_7_gram364_run0 := by decide +kernel

private theorem box27031_7_gram364_run : box27031_7_gram363_left.bind (run row27031Orientation.signs 3 0xa497a940a470) = box27031_7_gram364_run0 :=
  box27031_7_gram364_run0_eq

def box27031_7_gram364 : Tree 12 := .close 3 0xa497a940a470
private theorem box27031_7_gram364_checked : box27031_7_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram363_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram364_run (by decide +kernel)

private def box27031_7_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram363_right.bind (run row27031Orientation.signs 3 0xa05454a0a430))).map Grid.toRows)
private def box27031_7_gram365_run0 : Option (Grid 12) := box27031_7_gram365_run0Rows.map Grid.ofRows
private theorem box27031_7_gram365_run0_eq : (box27031_7_gram363_right.bind (run row27031Orientation.signs 3 0xa05454a0a430)) = box27031_7_gram365_run0 := by decide +kernel

private theorem box27031_7_gram365_run : box27031_7_gram363_right.bind (run row27031Orientation.signs 3 0xa05454a0a430) = box27031_7_gram365_run0 :=
  box27031_7_gram365_run0_eq

def box27031_7_gram365 : Tree 12 := .close 3 0xa05454a0a430
private theorem box27031_7_gram365_checked : box27031_7_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram363_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram365_run (by decide +kernel)

def box27031_7_gram363 : Tree 12 := .split 9 0x541050a49041541050a49174907271407130 0 10 (52857705163089) box27031_7_gram364 box27031_7_gram365
private theorem box27031_7_gram363_checked : box27031_7_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram362_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram363_run box27031_7_gram363_left_eq box27031_7_gram363_right_eq box27031_7_gram364_checked box27031_7_gram365_checked

private def box27031_7_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram362_right.bind (run row27031Orientation.signs 8 0x541050a4541050a49041917471407130))).map Grid.toRows)
private def box27031_7_gram366_run0 : Option (Grid 12) := box27031_7_gram366_run0Rows.map Grid.ofRows
private theorem box27031_7_gram366_run0_eq : (box27031_7_gram362_right.bind (run row27031Orientation.signs 8 0x541050a4541050a49041917471407130)) = box27031_7_gram366_run0 := by decide +kernel

private theorem box27031_7_gram366_run : box27031_7_gram362_right.bind (run row27031Orientation.signs 8 0x541050a4541050a49041917471407130) = box27031_7_gram366_run0 :=
  box27031_7_gram366_run0_eq

private def box27031_7_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram366_run0 0 0 0 10 (52857705163089) false).map Grid.toRows)
private def box27031_7_gram366_left : Option (Grid 12) := box27031_7_gram366_leftRows.map Grid.ofRows
private theorem box27031_7_gram366_left_eq : splitChild? row27031Orientation.signs box27031_7_gram366_run0 0 0 0 10 (52857705163089) false = box27031_7_gram366_left := by decide +kernel

private def box27031_7_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram366_run0 0 0 0 10 (52857705163089) true).map Grid.toRows)
private def box27031_7_gram366_right : Option (Grid 12) := box27031_7_gram366_rightRows.map Grid.ofRows
private theorem box27031_7_gram366_right_eq : splitChild? row27031Orientation.signs box27031_7_gram366_run0 0 0 0 10 (52857705163089) true = box27031_7_gram366_right := by decide +kernel

private def box27031_7_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram366_left.bind (run row27031Orientation.signs 10 0x541050a4541050a475a373a042a032a0a270a340))).map Grid.toRows)
private def box27031_7_gram367_run0 : Option (Grid 12) := box27031_7_gram367_run0Rows.map Grid.ofRows
private theorem box27031_7_gram367_run0_eq : (box27031_7_gram366_left.bind (run row27031Orientation.signs 10 0x541050a4541050a475a373a042a032a0a270a340)) = box27031_7_gram367_run0 := by decide +kernel

private theorem box27031_7_gram367_run : box27031_7_gram366_left.bind (run row27031Orientation.signs 10 0x541050a4541050a475a373a042a032a0a270a340) = box27031_7_gram367_run0 :=
  box27031_7_gram367_run0_eq

private def box27031_7_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram367_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram367_left : Option (Grid 12) := box27031_7_gram367_leftRows.map Grid.ofRows
private theorem box27031_7_gram367_left_eq : splitChild? row27031Orientation.signs box27031_7_gram367_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram367_left := by decide +kernel

private def box27031_7_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram367_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram367_right : Option (Grid 12) := box27031_7_gram367_rightRows.map Grid.ofRows
private theorem box27031_7_gram367_right_eq : splitChild? row27031Orientation.signs box27031_7_gram367_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram367_right := by decide +kernel

private def box27031_7_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram367_left.bind (run row27031Orientation.signs 5 0x9072924090a4a974a470))).map Grid.toRows)
private def box27031_7_gram368_run0 : Option (Grid 12) := box27031_7_gram368_run0Rows.map Grid.ofRows
private theorem box27031_7_gram368_run0_eq : (box27031_7_gram367_left.bind (run row27031Orientation.signs 5 0x9072924090a4a974a470)) = box27031_7_gram368_run0 := by decide +kernel

private theorem box27031_7_gram368_run : box27031_7_gram367_left.bind (run row27031Orientation.signs 5 0x9072924090a4a974a470) = box27031_7_gram368_run0 :=
  box27031_7_gram368_run0_eq

def box27031_7_gram368 : Tree 12 := .close 5 0x9072924090a4a974a470
private theorem box27031_7_gram368_checked : box27031_7_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram367_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram368_run (by decide +kernel)

private def box27031_7_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram367_right.bind (run row27031Orientation.signs 12 0x742042979275957475a352a3957142703270754073407140))).map Grid.toRows)
private def box27031_7_gram369_run0 : Option (Grid 12) := box27031_7_gram369_run0Rows.map Grid.ofRows
private theorem box27031_7_gram369_run0_eq : (box27031_7_gram367_right.bind (run row27031Orientation.signs 12 0x742042979275957475a352a3957142703270754073407140)) = box27031_7_gram369_run0 := by decide +kernel

private theorem box27031_7_gram369_run : box27031_7_gram367_right.bind (run row27031Orientation.signs 12 0x742042979275957475a352a3957142703270754073407140) = box27031_7_gram369_run0 :=
  box27031_7_gram369_run0_eq

def box27031_7_gram369 : Tree 12 := .close 12 0x742042979275957475a352a3957142703270754073407140
private theorem box27031_7_gram369_checked : box27031_7_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram367_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram369_run (by decide +kernel)

def box27031_7_gram367 : Tree 12 := .split 10 0x541050a4541050a475a373a042a032a0a270a340 4 7 (-183543774278827) box27031_7_gram368 box27031_7_gram369
private theorem box27031_7_gram367_checked : box27031_7_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram366_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram367_run box27031_7_gram367_left_eq box27031_7_gram367_right_eq box27031_7_gram368_checked box27031_7_gram369_checked

private def box27031_7_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram366_right.bind (run row27031Orientation.signs 3 0xa05454a0a430))).map Grid.toRows)
private def box27031_7_gram370_run0 : Option (Grid 12) := box27031_7_gram370_run0Rows.map Grid.ofRows
private theorem box27031_7_gram370_run0_eq : (box27031_7_gram366_right.bind (run row27031Orientation.signs 3 0xa05454a0a430)) = box27031_7_gram370_run0 := by decide +kernel

private theorem box27031_7_gram370_run : box27031_7_gram366_right.bind (run row27031Orientation.signs 3 0xa05454a0a430) = box27031_7_gram370_run0 :=
  box27031_7_gram370_run0_eq

def box27031_7_gram370 : Tree 12 := .close 3 0xa05454a0a430
private theorem box27031_7_gram370_checked : box27031_7_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram366_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram370_run (by decide +kernel)

def box27031_7_gram366 : Tree 12 := .split 8 0x541050a4541050a49041917471407130 0 10 (52857705163089) box27031_7_gram367 box27031_7_gram370
private theorem box27031_7_gram366_checked : box27031_7_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram362_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram366_run box27031_7_gram366_left_eq box27031_7_gram366_right_eq box27031_7_gram367_checked box27031_7_gram370_checked

def box27031_7_gram362 : Tree 12 := .split 4 0x54a1a140a4977340 0 7 (54718741201399) box27031_7_gram363 box27031_7_gram366
private theorem box27031_7_gram362_checked : box27031_7_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram361_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram362_run box27031_7_gram362_left_eq box27031_7_gram362_right_eq box27031_7_gram363_checked box27031_7_gram366_checked

private theorem box27031_7_gram371_run : box27031_7_gram361_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram361_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram361_right

private def box27031_7_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram361_right 0 0 0 7 (54718741201399) false).map Grid.toRows)
private def box27031_7_gram371_left : Option (Grid 12) := box27031_7_gram371_leftRows.map Grid.ofRows
private theorem box27031_7_gram371_left_eq : splitChild? row27031Orientation.signs box27031_7_gram361_right 0 0 0 7 (54718741201399) false = box27031_7_gram371_left := by decide +kernel

private def box27031_7_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram361_right 0 0 0 7 (54718741201399) true).map Grid.toRows)
private def box27031_7_gram371_right : Option (Grid 12) := box27031_7_gram371_rightRows.map Grid.ofRows
private theorem box27031_7_gram371_right_eq : splitChild? row27031Orientation.signs box27031_7_gram361_right 0 0 0 7 (54718741201399) true = box27031_7_gram371_right := by decide +kernel

private def box27031_7_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram371_left.bind (run row27031Orientation.signs 9 0x3210213091745073a4703270734071407130))).map Grid.toRows)
private def box27031_7_gram372_run0 : Option (Grid 12) := box27031_7_gram372_run0Rows.map Grid.ofRows
private theorem box27031_7_gram372_run0_eq : (box27031_7_gram371_left.bind (run row27031Orientation.signs 9 0x3210213091745073a4703270734071407130)) = box27031_7_gram372_run0 := by decide +kernel

private theorem box27031_7_gram372_run : box27031_7_gram371_left.bind (run row27031Orientation.signs 9 0x3210213091745073a4703270734071407130) = box27031_7_gram372_run0 :=
  box27031_7_gram372_run0_eq

private def box27031_7_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram372_run0 0 0 0 10 (52857705163089) false).map Grid.toRows)
private def box27031_7_gram372_left : Option (Grid 12) := box27031_7_gram372_leftRows.map Grid.ofRows
private theorem box27031_7_gram372_left_eq : splitChild? row27031Orientation.signs box27031_7_gram372_run0 0 0 0 10 (52857705163089) false = box27031_7_gram372_left := by decide +kernel

private def box27031_7_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram372_run0 0 0 0 10 (52857705163089) true).map Grid.toRows)
private def box27031_7_gram372_right : Option (Grid 12) := box27031_7_gram372_rightRows.map Grid.ofRows
private theorem box27031_7_gram372_right_eq : splitChild? row27031Orientation.signs box27031_7_gram372_run0 0 0 0 10 (52857705163089) true = box27031_7_gram372_right := by decide +kernel

private def box27031_7_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram372_left.bind (run row27031Orientation.signs 32 0x32404230429792a3a9734231a970935490439541541095a750a4935495417540541095a750a493417540541091a450a4541050a4a97454a1a470a270a340a140))).map Grid.toRows)
private def box27031_7_gram373_run0 : Option (Grid 12) := box27031_7_gram373_run0Rows.map Grid.ofRows
private theorem box27031_7_gram373_run0_eq : (box27031_7_gram372_left.bind (run row27031Orientation.signs 32 0x32404230429792a3a9734231a970935490439541541095a750a4935495417540541095a750a493417540541091a450a4541050a4a97454a1a470a270a340a140)) = box27031_7_gram373_run0 := by decide +kernel

private theorem box27031_7_gram373_run : box27031_7_gram372_left.bind (run row27031Orientation.signs 32 0x32404230429792a3a9734231a970935490439541541095a750a4935495417540541095a750a493417540541091a450a4541050a4a97454a1a470a270a340a140) = box27031_7_gram373_run0 :=
  box27031_7_gram373_run0_eq

def box27031_7_gram373 : Tree 12 := .close 32 0x32404230429792a3a9734231a970935490439541541095a750a4935495417540541095a750a493417540541091a450a4541050a4a97454a1a470a270a340a140
private theorem box27031_7_gram373_checked : box27031_7_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram372_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram373_run (by decide +kernel)

private def box27031_7_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram372_right.bind (run row27031Orientation.signs 5 0x40a554a1a45154a0a140))).map Grid.toRows)
private def box27031_7_gram374_run0 : Option (Grid 12) := box27031_7_gram374_run0Rows.map Grid.ofRows
private theorem box27031_7_gram374_run0_eq : (box27031_7_gram372_right.bind (run row27031Orientation.signs 5 0x40a554a1a45154a0a140)) = box27031_7_gram374_run0 := by decide +kernel

private theorem box27031_7_gram374_run : box27031_7_gram372_right.bind (run row27031Orientation.signs 5 0x40a554a1a45154a0a140) = box27031_7_gram374_run0 :=
  box27031_7_gram374_run0_eq

def box27031_7_gram374 : Tree 12 := .close 5 0x40a554a1a45154a0a140
private theorem box27031_7_gram374_checked : box27031_7_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram372_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram374_run (by decide +kernel)

def box27031_7_gram372 : Tree 12 := .split 9 0x3210213091745073a4703270734071407130 0 10 (52857705163089) box27031_7_gram373 box27031_7_gram374
private theorem box27031_7_gram372_checked : box27031_7_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram371_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram372_run box27031_7_gram372_left_eq box27031_7_gram372_right_eq box27031_7_gram373_checked box27031_7_gram374_checked

private def box27031_7_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram371_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_7_gram375_run0 : Option (Grid 12) := box27031_7_gram375_run0Rows.map Grid.ofRows
private theorem box27031_7_gram375_run0_eq : (box27031_7_gram371_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_7_gram375_run0 := by decide +kernel

private theorem box27031_7_gram375_run : box27031_7_gram371_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_7_gram375_run0 :=
  box27031_7_gram375_run0_eq

private def box27031_7_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram375_run0 0 0 0 10 (52857705163089) false).map Grid.toRows)
private def box27031_7_gram375_left : Option (Grid 12) := box27031_7_gram375_leftRows.map Grid.ofRows
private theorem box27031_7_gram375_left_eq : splitChild? row27031Orientation.signs box27031_7_gram375_run0 0 0 0 10 (52857705163089) false = box27031_7_gram375_left := by decide +kernel

private def box27031_7_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram375_run0 0 0 0 10 (52857705163089) true).map Grid.toRows)
private def box27031_7_gram375_right : Option (Grid 12) := box27031_7_gram375_rightRows.map Grid.ofRows
private theorem box27031_7_gram375_right_eq : splitChild? row27031Orientation.signs box27031_7_gram375_run0 0 0 0 10 (52857705163089) true = box27031_7_gram375_right := by decide +kernel

private def box27031_7_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram375_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_7_gram376_run0 : Option (Grid 12) := box27031_7_gram376_run0Rows.map Grid.ofRows
private theorem box27031_7_gram376_run0_eq : (box27031_7_gram375_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_7_gram376_run0 := by decide +kernel

private theorem box27031_7_gram376_run : box27031_7_gram375_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_7_gram376_run0 :=
  box27031_7_gram376_run0_eq

private def box27031_7_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram376_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram376_left : Option (Grid 12) := box27031_7_gram376_leftRows.map Grid.ofRows
private theorem box27031_7_gram376_left_eq : splitChild? row27031Orientation.signs box27031_7_gram376_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram376_left := by decide +kernel

private def box27031_7_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram376_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram376_right : Option (Grid 12) := box27031_7_gram376_rightRows.map Grid.ofRows
private theorem box27031_7_gram376_right_eq : splitChild? row27031Orientation.signs box27031_7_gram376_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram376_right := by decide +kernel

private def box27031_7_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram376_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_7_gram377_run0 : Option (Grid 12) := box27031_7_gram377_run0Rows.map Grid.ofRows
private theorem box27031_7_gram377_run0_eq : (box27031_7_gram376_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_7_gram377_run0 := by decide +kernel

private theorem box27031_7_gram377_run : box27031_7_gram376_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_7_gram377_run0 :=
  box27031_7_gram377_run0_eq

def box27031_7_gram377 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_7_gram377_checked : box27031_7_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram376_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram377_run (by decide +kernel)

private def box27031_7_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram376_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_7_gram378_run0 : Option (Grid 12) := box27031_7_gram378_run0Rows.map Grid.ofRows
private theorem box27031_7_gram378_run0_eq : (box27031_7_gram376_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_7_gram378_run0 := by decide +kernel

private theorem box27031_7_gram378_run : box27031_7_gram376_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_7_gram378_run0 :=
  box27031_7_gram378_run0_eq

def box27031_7_gram378 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_7_gram378_checked : box27031_7_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram376_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram378_run (by decide +kernel)

def box27031_7_gram376 : Tree 12 := .split 1 0xa270 4 7 (-137144582048528) box27031_7_gram377 box27031_7_gram378
private theorem box27031_7_gram376_checked : box27031_7_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram375_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram376_run box27031_7_gram376_left_eq box27031_7_gram376_right_eq box27031_7_gram377_checked box27031_7_gram378_checked

private def box27031_7_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram375_right.bind (run row27031Orientation.signs 27 0xa05454a05410a49750a4a940541050a4907254a1a4515021a1402130321092a7a974a451a1402130a451a14032a0a470a270a430a130))).map Grid.toRows)
private def box27031_7_gram379_run0 : Option (Grid 12) := box27031_7_gram379_run0Rows.map Grid.ofRows
private theorem box27031_7_gram379_run0_eq : (box27031_7_gram375_right.bind (run row27031Orientation.signs 27 0xa05454a05410a49750a4a940541050a4907254a1a4515021a1402130321092a7a974a451a1402130a451a14032a0a470a270a430a130)) = box27031_7_gram379_run0 := by decide +kernel

private theorem box27031_7_gram379_run : box27031_7_gram375_right.bind (run row27031Orientation.signs 27 0xa05454a05410a49750a4a940541050a4907254a1a4515021a1402130321092a7a974a451a1402130a451a14032a0a470a270a430a130) = box27031_7_gram379_run0 :=
  box27031_7_gram379_run0_eq

def box27031_7_gram379 : Tree 12 := .close 27 0xa05454a05410a49750a4a940541050a4907254a1a4515021a1402130321092a7a974a451a1402130a451a14032a0a470a270a430a130
private theorem box27031_7_gram379_checked : box27031_7_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram375_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram379_run (by decide +kernel)

def box27031_7_gram375 : Tree 12 := .split 4 0x9041917471407130 0 10 (52857705163089) box27031_7_gram376 box27031_7_gram379
private theorem box27031_7_gram375_checked : box27031_7_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram371_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram375_run box27031_7_gram375_left_eq box27031_7_gram375_right_eq box27031_7_gram376_checked box27031_7_gram379_checked

def box27031_7_gram371 : Tree 12 := .split 0 0x0 0 7 (54718741201399) box27031_7_gram372 box27031_7_gram375
private theorem box27031_7_gram371_checked : box27031_7_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram361_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram371_run box27031_7_gram371_left_eq box27031_7_gram371_right_eq box27031_7_gram372_checked box27031_7_gram375_checked

def box27031_7_gram361 : Tree 12 := .split 5 0xa120213073a032a0a430 4 7 (-160344178163677) box27031_7_gram362 box27031_7_gram371
private theorem box27031_7_gram361_checked : box27031_7_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram345_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram361_run box27031_7_gram361_left_eq box27031_7_gram361_right_eq box27031_7_gram362_checked box27031_7_gram371_checked

def box27031_7_gram345 : Tree 12 := .split 3 0x907242707340 0 10 (29257607385174) box27031_7_gram346 box27031_7_gram361
private theorem box27031_7_gram345_checked : box27031_7_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram344_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram345_run box27031_7_gram345_left_eq box27031_7_gram345_right_eq box27031_7_gram346_checked box27031_7_gram361_checked

private theorem box27031_7_gram380_run : box27031_7_gram344_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram344_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram344_right

private def box27031_7_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram344_right 0 0 0 10 (29257607385174) false).map Grid.toRows)
private def box27031_7_gram380_left : Option (Grid 12) := box27031_7_gram380_leftRows.map Grid.ofRows
private theorem box27031_7_gram380_left_eq : splitChild? row27031Orientation.signs box27031_7_gram344_right 0 0 0 10 (29257607385174) false = box27031_7_gram380_left := by decide +kernel

private def box27031_7_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram344_right 0 0 0 10 (29257607385174) true).map Grid.toRows)
private def box27031_7_gram380_right : Option (Grid 12) := box27031_7_gram380_rightRows.map Grid.ofRows
private theorem box27031_7_gram380_right_eq : splitChild? row27031Orientation.signs box27031_7_gram344_right 0 0 0 10 (29257607385174) true = box27031_7_gram380_right := by decide +kernel

private def box27031_7_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram380_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram381_run0 : Option (Grid 12) := box27031_7_gram381_run0Rows.map Grid.ofRows
private theorem box27031_7_gram381_run0_eq : (box27031_7_gram380_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram381_run0 := by decide +kernel

private theorem box27031_7_gram381_run : box27031_7_gram380_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram381_run0 :=
  box27031_7_gram381_run0_eq

private def box27031_7_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram381_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram381_left : Option (Grid 12) := box27031_7_gram381_leftRows.map Grid.ofRows
private theorem box27031_7_gram381_left_eq : splitChild? row27031Orientation.signs box27031_7_gram381_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram381_left := by decide +kernel

private def box27031_7_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram381_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram381_right : Option (Grid 12) := box27031_7_gram381_rightRows.map Grid.ofRows
private theorem box27031_7_gram381_right_eq : splitChild? row27031Orientation.signs box27031_7_gram381_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram381_right := by decide +kernel

private def box27031_7_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram381_left.bind (run row27031Orientation.signs 3 0x42a7a4977194))).map Grid.toRows)
private def box27031_7_gram382_run0 : Option (Grid 12) := box27031_7_gram382_run0Rows.map Grid.ofRows
private theorem box27031_7_gram382_run0_eq : (box27031_7_gram381_left.bind (run row27031Orientation.signs 3 0x42a7a4977194)) = box27031_7_gram382_run0 := by decide +kernel

private theorem box27031_7_gram382_run : box27031_7_gram381_left.bind (run row27031Orientation.signs 3 0x42a7a4977194) = box27031_7_gram382_run0 :=
  box27031_7_gram382_run0_eq

private def box27031_7_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram382_run0 0 0 0 7 (121209284418691) false).map Grid.toRows)
private def box27031_7_gram382_left : Option (Grid 12) := box27031_7_gram382_leftRows.map Grid.ofRows
private theorem box27031_7_gram382_left_eq : splitChild? row27031Orientation.signs box27031_7_gram382_run0 0 0 0 7 (121209284418691) false = box27031_7_gram382_left := by decide +kernel

private def box27031_7_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram382_run0 0 0 0 7 (121209284418691) true).map Grid.toRows)
private def box27031_7_gram382_right : Option (Grid 12) := box27031_7_gram382_rightRows.map Grid.ofRows
private theorem box27031_7_gram382_right_eq : splitChild? row27031Orientation.signs box27031_7_gram382_run0 0 0 0 7 (121209284418691) true = box27031_7_gram382_right := by decide +kernel

private def box27031_7_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram382_left.bind (run row27031Orientation.signs 3 0x917490727140))).map Grid.toRows)
private def box27031_7_gram383_run0 : Option (Grid 12) := box27031_7_gram383_run0Rows.map Grid.ofRows
private theorem box27031_7_gram383_run0_eq : (box27031_7_gram382_left.bind (run row27031Orientation.signs 3 0x917490727140)) = box27031_7_gram383_run0 := by decide +kernel

private theorem box27031_7_gram383_run : box27031_7_gram382_left.bind (run row27031Orientation.signs 3 0x917490727140) = box27031_7_gram383_run0 :=
  box27031_7_gram383_run0_eq

private def box27031_7_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram383_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram383_left : Option (Grid 12) := box27031_7_gram383_leftRows.map Grid.ofRows
private theorem box27031_7_gram383_left_eq : splitChild? row27031Orientation.signs box27031_7_gram383_run0 0 0 0 10 (5657509607259) false = box27031_7_gram383_left := by decide +kernel

private def box27031_7_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram383_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram383_right : Option (Grid 12) := box27031_7_gram383_rightRows.map Grid.ofRows
private theorem box27031_7_gram383_right_eq : splitChild? row27031Orientation.signs box27031_7_gram383_run0 0 0 0 10 (5657509607259) true = box27031_7_gram383_right := by decide +kernel

private def box27031_7_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram383_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_7_gram384_run0 : Option (Grid 12) := box27031_7_gram384_run0Rows.map Grid.ofRows
private theorem box27031_7_gram384_run0_eq : (box27031_7_gram383_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_7_gram384_run0 := by decide +kernel

private theorem box27031_7_gram384_run : box27031_7_gram383_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_7_gram384_run0 :=
  box27031_7_gram384_run0_eq

private def box27031_7_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram384_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram384_left : Option (Grid 12) := box27031_7_gram384_leftRows.map Grid.ofRows
private theorem box27031_7_gram384_left_eq : splitChild? row27031Orientation.signs box27031_7_gram384_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram384_left := by decide +kernel

private def box27031_7_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram384_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram384_right : Option (Grid 12) := box27031_7_gram384_rightRows.map Grid.ofRows
private theorem box27031_7_gram384_right_eq : splitChild? row27031Orientation.signs box27031_7_gram384_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram384_right := by decide +kernel

private def box27031_7_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram384_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470))).map Grid.toRows)
private def box27031_7_gram385_run0 : Option (Grid 12) := box27031_7_gram385_run0Rows.map Grid.ofRows
private theorem box27031_7_gram385_run0_eq : (box27031_7_gram384_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470)) = box27031_7_gram385_run0 := by decide +kernel

private theorem box27031_7_gram385_run : box27031_7_gram384_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470) = box27031_7_gram385_run0 :=
  box27031_7_gram385_run0_eq

def box27031_7_gram385 : Tree 12 := .close 7 0xa094a974907292a7a497a974a470
private theorem box27031_7_gram385_checked : box27031_7_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram384_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram385_run (by decide +kernel)

private def box27031_7_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram384_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140))).map Grid.toRows)
private def box27031_7_gram386_run0 : Option (Grid 12) := box27031_7_gram386_run0Rows.map Grid.ofRows
private theorem box27031_7_gram386_run0_eq : (box27031_7_gram384_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140)) = box27031_7_gram386_run0 := by decide +kernel

private theorem box27031_7_gram386_run : box27031_7_gram384_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140) = box27031_7_gram386_run0 :=
  box27031_7_gram386_run0_eq

def box27031_7_gram386 : Tree 12 := .close 7 0x907292a090a4a9749071a4707140
private theorem box27031_7_gram386_checked : box27031_7_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram384_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram386_run (by decide +kernel)

def box27031_7_gram384 : Tree 12 := .split 1 0xa270 4 7 (-183543774278827) box27031_7_gram385 box27031_7_gram386
private theorem box27031_7_gram384_checked : box27031_7_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram383_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram384_run box27031_7_gram384_left_eq box27031_7_gram384_right_eq box27031_7_gram385_checked box27031_7_gram386_checked

private def box27031_7_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram383_right.bind (run row27031Orientation.signs 3 0x90a7a270a430))).map Grid.toRows)
private def box27031_7_gram387_run0 : Option (Grid 12) := box27031_7_gram387_run0Rows.map Grid.ofRows
private theorem box27031_7_gram387_run0_eq : (box27031_7_gram383_right.bind (run row27031Orientation.signs 3 0x90a7a270a430)) = box27031_7_gram387_run0 := by decide +kernel

private theorem box27031_7_gram387_run : box27031_7_gram383_right.bind (run row27031Orientation.signs 3 0x90a7a270a430) = box27031_7_gram387_run0 :=
  box27031_7_gram387_run0_eq

private def box27031_7_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram387_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram387_left : Option (Grid 12) := box27031_7_gram387_leftRows.map Grid.ofRows
private theorem box27031_7_gram387_left_eq : splitChild? row27031Orientation.signs box27031_7_gram387_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram387_left := by decide +kernel

private def box27031_7_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram387_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram387_right : Option (Grid 12) := box27031_7_gram387_rightRows.map Grid.ofRows
private theorem box27031_7_gram387_right_eq : splitChild? row27031Orientation.signs box27031_7_gram387_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram387_right := by decide +kernel

private def box27031_7_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram387_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_7_gram388_run0 : Option (Grid 12) := box27031_7_gram388_run0Rows.map Grid.ofRows
private theorem box27031_7_gram388_run0_eq : (box27031_7_gram387_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_7_gram388_run0 := by decide +kernel

private theorem box27031_7_gram388_run : box27031_7_gram387_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_7_gram388_run0 :=
  box27031_7_gram388_run0_eq

def box27031_7_gram388 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_7_gram388_checked : box27031_7_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram387_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram388_run (by decide +kernel)

private def box27031_7_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram387_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_7_gram389_run0 : Option (Grid 12) := box27031_7_gram389_run0Rows.map Grid.ofRows
private theorem box27031_7_gram389_run0_eq : (box27031_7_gram387_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_7_gram389_run0 := by decide +kernel

private theorem box27031_7_gram389_run : box27031_7_gram387_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_7_gram389_run0 :=
  box27031_7_gram389_run0_eq

def box27031_7_gram389 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_7_gram389_checked : box27031_7_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram387_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram389_run (by decide +kernel)

def box27031_7_gram387 : Tree 12 := .split 3 0x90a7a270a430 4 7 (-183543774278827) box27031_7_gram388 box27031_7_gram389
private theorem box27031_7_gram387_checked : box27031_7_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram383_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram387_run box27031_7_gram387_left_eq box27031_7_gram387_right_eq box27031_7_gram388_checked box27031_7_gram389_checked

def box27031_7_gram383 : Tree 12 := .split 3 0x917490727140 0 10 (5657509607259) box27031_7_gram384 box27031_7_gram387
private theorem box27031_7_gram383_checked : box27031_7_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram382_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram383_run box27031_7_gram383_left_eq box27031_7_gram383_right_eq box27031_7_gram384_checked box27031_7_gram387_checked

private def box27031_7_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram382_right.bind (run row27031Orientation.signs 5 0xa47090a7a97470a2a470))).map Grid.toRows)
private def box27031_7_gram390_run0 : Option (Grid 12) := box27031_7_gram390_run0Rows.map Grid.ofRows
private theorem box27031_7_gram390_run0_eq : (box27031_7_gram382_right.bind (run row27031Orientation.signs 5 0xa47090a7a97470a2a470)) = box27031_7_gram390_run0 := by decide +kernel

private theorem box27031_7_gram390_run : box27031_7_gram382_right.bind (run row27031Orientation.signs 5 0xa47090a7a97470a2a470) = box27031_7_gram390_run0 :=
  box27031_7_gram390_run0_eq

private def box27031_7_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram390_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram390_left : Option (Grid 12) := box27031_7_gram390_leftRows.map Grid.ofRows
private theorem box27031_7_gram390_left_eq : splitChild? row27031Orientation.signs box27031_7_gram390_run0 0 0 0 10 (5657509607259) false = box27031_7_gram390_left := by decide +kernel

private def box27031_7_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram390_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram390_right : Option (Grid 12) := box27031_7_gram390_rightRows.map Grid.ofRows
private theorem box27031_7_gram390_right_eq : splitChild? row27031Orientation.signs box27031_7_gram390_run0 0 0 0 10 (5657509607259) true = box27031_7_gram390_right := by decide +kernel

private def box27031_7_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram390_left.bind (run row27031Orientation.signs 10 0xa940a42042979072924090a4a97442a0a270a430))).map Grid.toRows)
private def box27031_7_gram391_run0 : Option (Grid 12) := box27031_7_gram391_run0Rows.map Grid.ofRows
private theorem box27031_7_gram391_run0_eq : (box27031_7_gram390_left.bind (run row27031Orientation.signs 10 0xa940a42042979072924090a4a97442a0a270a430)) = box27031_7_gram391_run0 := by decide +kernel

private theorem box27031_7_gram391_run : box27031_7_gram390_left.bind (run row27031Orientation.signs 10 0xa940a42042979072924090a4a97442a0a270a430) = box27031_7_gram391_run0 :=
  box27031_7_gram391_run0_eq

def box27031_7_gram391 : Tree 12 := .close 10 0xa940a42042979072924090a4a97442a0a270a430
private theorem box27031_7_gram391_checked : box27031_7_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram390_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram391_run (by decide +kernel)

private def box27031_7_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram390_right.bind (run row27031Orientation.signs 7 0x907292a790a4a974a470a270a430))).map Grid.toRows)
private def box27031_7_gram392_run0 : Option (Grid 12) := box27031_7_gram392_run0Rows.map Grid.ofRows
private theorem box27031_7_gram392_run0_eq : (box27031_7_gram390_right.bind (run row27031Orientation.signs 7 0x907292a790a4a974a470a270a430)) = box27031_7_gram392_run0 := by decide +kernel

private theorem box27031_7_gram392_run : box27031_7_gram390_right.bind (run row27031Orientation.signs 7 0x907292a790a4a974a470a270a430) = box27031_7_gram392_run0 :=
  box27031_7_gram392_run0_eq

def box27031_7_gram392 : Tree 12 := .close 7 0x907292a790a4a974a470a270a430
private theorem box27031_7_gram392_checked : box27031_7_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram390_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram392_run (by decide +kernel)

def box27031_7_gram390 : Tree 12 := .split 5 0xa47090a7a97470a2a470 0 10 (5657509607259) box27031_7_gram391 box27031_7_gram392
private theorem box27031_7_gram390_checked : box27031_7_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram382_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram390_run box27031_7_gram390_left_eq box27031_7_gram390_right_eq box27031_7_gram391_checked box27031_7_gram392_checked

def box27031_7_gram382 : Tree 12 := .split 3 0x42a7a4977194 0 7 (121209284418691) box27031_7_gram383 box27031_7_gram390
private theorem box27031_7_gram382_checked : box27031_7_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram381_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram382_run box27031_7_gram382_left_eq box27031_7_gram382_right_eq box27031_7_gram383_checked box27031_7_gram390_checked

private theorem box27031_7_gram393_run : box27031_7_gram381_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram381_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram381_right

private def box27031_7_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram381_right 0 0 0 7 (121209284418691) false).map Grid.toRows)
private def box27031_7_gram393_left : Option (Grid 12) := box27031_7_gram393_leftRows.map Grid.ofRows
private theorem box27031_7_gram393_left_eq : splitChild? row27031Orientation.signs box27031_7_gram381_right 0 0 0 7 (121209284418691) false = box27031_7_gram393_left := by decide +kernel

private def box27031_7_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram381_right 0 0 0 7 (121209284418691) true).map Grid.toRows)
private def box27031_7_gram393_right : Option (Grid 12) := box27031_7_gram393_rightRows.map Grid.ofRows
private theorem box27031_7_gram393_right_eq : splitChild? row27031Orientation.signs box27031_7_gram381_right 0 0 0 7 (121209284418691) true = box27031_7_gram393_right := by decide +kernel

private def box27031_7_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram393_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_7_gram394_run0 : Option (Grid 12) := box27031_7_gram394_run0Rows.map Grid.ofRows
private theorem box27031_7_gram394_run0_eq : (box27031_7_gram393_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_7_gram394_run0 := by decide +kernel

private theorem box27031_7_gram394_run : box27031_7_gram393_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_7_gram394_run0 :=
  box27031_7_gram394_run0_eq

private def box27031_7_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram394_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram394_left : Option (Grid 12) := box27031_7_gram394_leftRows.map Grid.ofRows
private theorem box27031_7_gram394_left_eq : splitChild? row27031Orientation.signs box27031_7_gram394_run0 0 0 0 10 (5657509607259) false = box27031_7_gram394_left := by decide +kernel

private def box27031_7_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram394_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram394_right : Option (Grid 12) := box27031_7_gram394_rightRows.map Grid.ofRows
private theorem box27031_7_gram394_right_eq : splitChild? row27031Orientation.signs box27031_7_gram394_run0 0 0 0 10 (5657509607259) true = box27031_7_gram394_right := by decide +kernel

private def box27031_7_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram394_left.bind (run row27031Orientation.signs 15 0x429792a1a940907292a1a971917421a0a1407140713073a042a0a470a270))).map Grid.toRows)
private def box27031_7_gram395_run0 : Option (Grid 12) := box27031_7_gram395_run0Rows.map Grid.ofRows
private theorem box27031_7_gram395_run0_eq : (box27031_7_gram394_left.bind (run row27031Orientation.signs 15 0x429792a1a940907292a1a971917421a0a1407140713073a042a0a470a270)) = box27031_7_gram395_run0 := by decide +kernel

private theorem box27031_7_gram395_run : box27031_7_gram394_left.bind (run row27031Orientation.signs 15 0x429792a1a940907292a1a971917421a0a1407140713073a042a0a470a270) = box27031_7_gram395_run0 :=
  box27031_7_gram395_run0_eq

def box27031_7_gram395 : Tree 12 := .close 15 0x429792a1a940907292a1a971917421a0a1407140713073a042a0a470a270
private theorem box27031_7_gram395_checked : box27031_7_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram394_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram395_run (by decide +kernel)

private def box27031_7_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram394_right.bind (run row27031Orientation.signs 4 0x9174713073a0a270))).map Grid.toRows)
private def box27031_7_gram396_run0 : Option (Grid 12) := box27031_7_gram396_run0Rows.map Grid.ofRows
private theorem box27031_7_gram396_run0_eq : (box27031_7_gram394_right.bind (run row27031Orientation.signs 4 0x9174713073a0a270)) = box27031_7_gram396_run0 := by decide +kernel

private theorem box27031_7_gram396_run : box27031_7_gram394_right.bind (run row27031Orientation.signs 4 0x9174713073a0a270) = box27031_7_gram396_run0 :=
  box27031_7_gram396_run0_eq

private def box27031_7_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram396_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram396_left : Option (Grid 12) := box27031_7_gram396_leftRows.map Grid.ofRows
private theorem box27031_7_gram396_left_eq : splitChild? row27031Orientation.signs box27031_7_gram396_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram396_left := by decide +kernel

private def box27031_7_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram396_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram396_right : Option (Grid 12) := box27031_7_gram396_rightRows.map Grid.ofRows
private theorem box27031_7_gram396_right_eq : splitChild? row27031Orientation.signs box27031_7_gram396_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram396_right := by decide +kernel

private def box27031_7_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram396_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_7_gram397_run0 : Option (Grid 12) := box27031_7_gram397_run0Rows.map Grid.ofRows
private theorem box27031_7_gram397_run0_eq : (box27031_7_gram396_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_7_gram397_run0 := by decide +kernel

private theorem box27031_7_gram397_run : box27031_7_gram396_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_7_gram397_run0 :=
  box27031_7_gram397_run0_eq

def box27031_7_gram397 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_7_gram397_checked : box27031_7_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram396_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram397_run (by decide +kernel)

private def box27031_7_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram396_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_7_gram398_run0 : Option (Grid 12) := box27031_7_gram398_run0Rows.map Grid.ofRows
private theorem box27031_7_gram398_run0_eq : (box27031_7_gram396_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_7_gram398_run0 := by decide +kernel

private theorem box27031_7_gram398_run : box27031_7_gram396_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_7_gram398_run0 :=
  box27031_7_gram398_run0_eq

def box27031_7_gram398 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_7_gram398_checked : box27031_7_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram396_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram398_run (by decide +kernel)

def box27031_7_gram396 : Tree 12 := .split 4 0x9174713073a0a270 4 7 (-137144582048528) box27031_7_gram397 box27031_7_gram398
private theorem box27031_7_gram396_checked : box27031_7_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram394_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram396_run box27031_7_gram396_left_eq box27031_7_gram396_right_eq box27031_7_gram397_checked box27031_7_gram398_checked

def box27031_7_gram394 : Tree 12 := .split 1 0x7340 0 10 (5657509607259) box27031_7_gram395 box27031_7_gram396
private theorem box27031_7_gram394_checked : box27031_7_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram393_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram394_run box27031_7_gram394_left_eq box27031_7_gram394_right_eq box27031_7_gram395_checked box27031_7_gram396_checked

private def box27031_7_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram393_right.bind (run row27031Orientation.signs 1 0x70a2))).map Grid.toRows)
private def box27031_7_gram399_run0 : Option (Grid 12) := box27031_7_gram399_run0Rows.map Grid.ofRows
private theorem box27031_7_gram399_run0_eq : (box27031_7_gram393_right.bind (run row27031Orientation.signs 1 0x70a2)) = box27031_7_gram399_run0 := by decide +kernel

private theorem box27031_7_gram399_run : box27031_7_gram393_right.bind (run row27031Orientation.signs 1 0x70a2) = box27031_7_gram399_run0 :=
  box27031_7_gram399_run0_eq

private def box27031_7_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram399_run0 0 0 0 10 (5657509607259) false).map Grid.toRows)
private def box27031_7_gram399_left : Option (Grid 12) := box27031_7_gram399_leftRows.map Grid.ofRows
private theorem box27031_7_gram399_left_eq : splitChild? row27031Orientation.signs box27031_7_gram399_run0 0 0 0 10 (5657509607259) false = box27031_7_gram399_left := by decide +kernel

private def box27031_7_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram399_run0 0 0 0 10 (5657509607259) true).map Grid.toRows)
private def box27031_7_gram399_right : Option (Grid 12) := box27031_7_gram399_rightRows.map Grid.ofRows
private theorem box27031_7_gram399_right_eq : splitChild? row27031Orientation.signs box27031_7_gram399_run0 0 0 0 10 (5657509607259) true = box27031_7_gram399_right := by decide +kernel

private def box27031_7_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram399_left.bind (run row27031Orientation.signs 10 0x9174907271407130a270734070a273a0a270a430))).map Grid.toRows)
private def box27031_7_gram400_run0 : Option (Grid 12) := box27031_7_gram400_run0Rows.map Grid.ofRows
private theorem box27031_7_gram400_run0_eq : (box27031_7_gram399_left.bind (run row27031Orientation.signs 10 0x9174907271407130a270734070a273a0a270a430)) = box27031_7_gram400_run0 := by decide +kernel

private theorem box27031_7_gram400_run : box27031_7_gram399_left.bind (run row27031Orientation.signs 10 0x9174907271407130a270734070a273a0a270a430) = box27031_7_gram400_run0 :=
  box27031_7_gram400_run0_eq

private def box27031_7_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram400_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram400_left : Option (Grid 12) := box27031_7_gram400_leftRows.map Grid.ofRows
private theorem box27031_7_gram400_left_eq : splitChild? row27031Orientation.signs box27031_7_gram400_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram400_left := by decide +kernel

private def box27031_7_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram400_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram400_right : Option (Grid 12) := box27031_7_gram400_rightRows.map Grid.ofRows
private theorem box27031_7_gram400_right_eq : splitChild? row27031Orientation.signs box27031_7_gram400_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram400_right := by decide +kernel

private def box27031_7_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram400_left.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_7_gram401_run0 : Option (Grid 12) := box27031_7_gram401_run0Rows.map Grid.ofRows
private theorem box27031_7_gram401_run0_eq : (box27031_7_gram400_left.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140)) = box27031_7_gram401_run0 := by decide +kernel

private theorem box27031_7_gram401_run : box27031_7_gram400_left.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140) = box27031_7_gram401_run0 :=
  box27031_7_gram401_run0_eq

def box27031_7_gram401 : Tree 12 := .close 9 0x9074907292a092a790a4a9749071a4707140
private theorem box27031_7_gram401_checked : box27031_7_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram400_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram401_run (by decide +kernel)

private def box27031_7_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram400_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_7_gram402_run0 : Option (Grid 12) := box27031_7_gram402_run0Rows.map Grid.ofRows
private theorem box27031_7_gram402_run0_eq : (box27031_7_gram400_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_7_gram402_run0 := by decide +kernel

private theorem box27031_7_gram402_run : box27031_7_gram400_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_7_gram402_run0 :=
  box27031_7_gram402_run0_eq

def box27031_7_gram402 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_7_gram402_checked : box27031_7_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram400_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram402_run (by decide +kernel)

def box27031_7_gram400 : Tree 12 := .split 10 0x9174907271407130a270734070a273a0a270a430 4 7 (-137144582048528) box27031_7_gram401 box27031_7_gram402
private theorem box27031_7_gram400_checked : box27031_7_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram399_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram400_run box27031_7_gram400_left_eq box27031_7_gram400_right_eq box27031_7_gram401_checked box27031_7_gram402_checked

private def box27031_7_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram399_right.bind (run row27031Orientation.signs 11 0x7420429770a242a092a7a270a97470a2a470a270a430))).map Grid.toRows)
private def box27031_7_gram403_run0 : Option (Grid 12) := box27031_7_gram403_run0Rows.map Grid.ofRows
private theorem box27031_7_gram403_run0_eq : (box27031_7_gram399_right.bind (run row27031Orientation.signs 11 0x7420429770a242a092a7a270a97470a2a470a270a430)) = box27031_7_gram403_run0 := by decide +kernel

private theorem box27031_7_gram403_run : box27031_7_gram399_right.bind (run row27031Orientation.signs 11 0x7420429770a242a092a7a270a97470a2a470a270a430) = box27031_7_gram403_run0 :=
  box27031_7_gram403_run0_eq

def box27031_7_gram403 : Tree 12 := .close 11 0x7420429770a242a092a7a270a97470a2a470a270a430
private theorem box27031_7_gram403_checked : box27031_7_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram399_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram403_run (by decide +kernel)

def box27031_7_gram399 : Tree 12 := .split 1 0x70a2 0 10 (5657509607259) box27031_7_gram400 box27031_7_gram403
private theorem box27031_7_gram399_checked : box27031_7_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram393_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram399_run box27031_7_gram399_left_eq box27031_7_gram399_right_eq box27031_7_gram400_checked box27031_7_gram403_checked

def box27031_7_gram393 : Tree 12 := .split 0 0x0 0 7 (121209284418691) box27031_7_gram394 box27031_7_gram399
private theorem box27031_7_gram393_checked : box27031_7_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram381_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram393_run box27031_7_gram393_left_eq box27031_7_gram393_right_eq box27031_7_gram394_checked box27031_7_gram399_checked

def box27031_7_gram381 : Tree 12 := .split 1 0xa430 4 7 (-160344178163677) box27031_7_gram382 box27031_7_gram393
private theorem box27031_7_gram381_checked : box27031_7_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram380_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram381_run box27031_7_gram381_left_eq box27031_7_gram381_right_eq box27031_7_gram382_checked box27031_7_gram393_checked

private def box27031_7_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram380_right.bind (run row27031Orientation.signs 13 0x713070a2a270a3407340a120a470213070a273a032a0a430a230))).map Grid.toRows)
private def box27031_7_gram404_run0 : Option (Grid 12) := box27031_7_gram404_run0Rows.map Grid.ofRows
private theorem box27031_7_gram404_run0_eq : (box27031_7_gram380_right.bind (run row27031Orientation.signs 13 0x713070a2a270a3407340a120a470213070a273a032a0a430a230)) = box27031_7_gram404_run0 := by decide +kernel

private theorem box27031_7_gram404_run : box27031_7_gram380_right.bind (run row27031Orientation.signs 13 0x713070a2a270a3407340a120a470213070a273a032a0a430a230) = box27031_7_gram404_run0 :=
  box27031_7_gram404_run0_eq

private def box27031_7_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram404_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram404_left : Option (Grid 12) := box27031_7_gram404_leftRows.map Grid.ofRows
private theorem box27031_7_gram404_left_eq : splitChild? row27031Orientation.signs box27031_7_gram404_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram404_left := by decide +kernel

private def box27031_7_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram404_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram404_right : Option (Grid 12) := box27031_7_gram404_rightRows.map Grid.ofRows
private theorem box27031_7_gram404_right_eq : splitChild? row27031Orientation.signs box27031_7_gram404_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram404_right := by decide +kernel

private def box27031_7_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram404_left.bind (run row27031Orientation.signs 31 0x40a550a4a094a9749072a490a940541050a492a3a27370a2907293a032707340541092a790a450a4a27370a254a1a340a14090a7a974a273a47032707340))).map Grid.toRows)
private def box27031_7_gram405_run0 : Option (Grid 12) := box27031_7_gram405_run0Rows.map Grid.ofRows
private theorem box27031_7_gram405_run0_eq : (box27031_7_gram404_left.bind (run row27031Orientation.signs 31 0x40a550a4a094a9749072a490a940541050a492a3a27370a2907293a032707340541092a790a450a4a27370a254a1a340a14090a7a974a273a47032707340)) = box27031_7_gram405_run0 := by decide +kernel

private theorem box27031_7_gram405_run : box27031_7_gram404_left.bind (run row27031Orientation.signs 31 0x40a550a4a094a9749072a490a940541050a492a3a27370a2907293a032707340541092a790a450a4a27370a254a1a340a14090a7a974a273a47032707340) = box27031_7_gram405_run0 :=
  box27031_7_gram405_run0_eq

def box27031_7_gram405 : Tree 12 := .close 31 0x40a550a4a094a9749072a490a940541050a492a3a27370a2907293a032707340541092a790a450a4a27370a254a1a340a14090a7a974a273a47032707340
private theorem box27031_7_gram405_checked : box27031_7_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram404_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram405_run (by decide +kernel)

private theorem box27031_7_gram406_run : box27031_7_gram404_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram404_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram404_right

private def box27031_7_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram404_right 0 0 0 10 (52857705163089) false).map Grid.toRows)
private def box27031_7_gram406_left : Option (Grid 12) := box27031_7_gram406_leftRows.map Grid.ofRows
private theorem box27031_7_gram406_left_eq : splitChild? row27031Orientation.signs box27031_7_gram404_right 0 0 0 10 (52857705163089) false = box27031_7_gram406_left := by decide +kernel

private def box27031_7_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram404_right 0 0 0 10 (52857705163089) true).map Grid.toRows)
private def box27031_7_gram406_right : Option (Grid 12) := box27031_7_gram406_rightRows.map Grid.ofRows
private theorem box27031_7_gram406_right_eq : splitChild? row27031Orientation.signs box27031_7_gram404_right 0 0 0 10 (52857705163089) true = box27031_7_gram406_right := by decide +kernel

private def box27031_7_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram406_left.bind (run row27031Orientation.signs 13 0x70a29041a470a27070a2a270917470a2a270714070a2a270a430))).map Grid.toRows)
private def box27031_7_gram407_run0 : Option (Grid 12) := box27031_7_gram407_run0Rows.map Grid.ofRows
private theorem box27031_7_gram407_run0_eq : (box27031_7_gram406_left.bind (run row27031Orientation.signs 13 0x70a29041a470a27070a2a270917470a2a270714070a2a270a430)) = box27031_7_gram407_run0 := by decide +kernel

private theorem box27031_7_gram407_run : box27031_7_gram406_left.bind (run row27031Orientation.signs 13 0x70a29041a470a27070a2a270917470a2a270714070a2a270a430) = box27031_7_gram407_run0 :=
  box27031_7_gram407_run0_eq

private def box27031_7_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram407_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram407_left : Option (Grid 12) := box27031_7_gram407_leftRows.map Grid.ofRows
private theorem box27031_7_gram407_left_eq : splitChild? row27031Orientation.signs box27031_7_gram407_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram407_left := by decide +kernel

private def box27031_7_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram407_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram407_right : Option (Grid 12) := box27031_7_gram407_rightRows.map Grid.ofRows
private theorem box27031_7_gram407_right_eq : splitChild? row27031Orientation.signs box27031_7_gram407_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram407_right := by decide +kernel

private def box27031_7_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram407_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_7_gram408_run0 : Option (Grid 12) := box27031_7_gram408_run0Rows.map Grid.ofRows
private theorem box27031_7_gram408_run0_eq : (box27031_7_gram407_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_7_gram408_run0 := by decide +kernel

private theorem box27031_7_gram408_run : box27031_7_gram407_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_7_gram408_run0 :=
  box27031_7_gram408_run0_eq

def box27031_7_gram408 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_7_gram408_checked : box27031_7_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram407_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram408_run (by decide +kernel)

private def box27031_7_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram407_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974))).map Grid.toRows)
private def box27031_7_gram409_run0 : Option (Grid 12) := box27031_7_gram409_run0Rows.map Grid.ofRows
private theorem box27031_7_gram409_run0_eq : (box27031_7_gram407_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974)) = box27031_7_gram409_run0 := by decide +kernel

private theorem box27031_7_gram409_run : box27031_7_gram407_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974) = box27031_7_gram409_run0 :=
  box27031_7_gram409_run0_eq

def box27031_7_gram409 : Tree 12 := .close 5 0x9074907292a790a4a974
private theorem box27031_7_gram409_checked : box27031_7_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram407_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram409_run (by decide +kernel)

def box27031_7_gram407 : Tree 12 := .split 13 0x70a29041a470a27070a2a270917470a2a270714070a2a270a430 4 7 (-137144582048528) box27031_7_gram408 box27031_7_gram409
private theorem box27031_7_gram407_checked : box27031_7_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram406_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram407_run box27031_7_gram407_left_eq box27031_7_gram407_right_eq box27031_7_gram408_checked box27031_7_gram409_checked

private def box27031_7_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram406_right.bind (run row27031Orientation.signs 9 0xa05454a0541050a454a1a470a140a430a130))).map Grid.toRows)
private def box27031_7_gram410_run0 : Option (Grid 12) := box27031_7_gram410_run0Rows.map Grid.ofRows
private theorem box27031_7_gram410_run0_eq : (box27031_7_gram406_right.bind (run row27031Orientation.signs 9 0xa05454a0541050a454a1a470a140a430a130)) = box27031_7_gram410_run0 := by decide +kernel

private theorem box27031_7_gram410_run : box27031_7_gram406_right.bind (run row27031Orientation.signs 9 0xa05454a0541050a454a1a470a140a430a130) = box27031_7_gram410_run0 :=
  box27031_7_gram410_run0_eq

def box27031_7_gram410 : Tree 12 := .close 9 0xa05454a0541050a454a1a470a140a430a130
private theorem box27031_7_gram410_checked : box27031_7_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram406_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram410_run (by decide +kernel)

def box27031_7_gram406 : Tree 12 := .split 0 0x0 0 10 (52857705163089) box27031_7_gram407 box27031_7_gram410
private theorem box27031_7_gram406_checked : box27031_7_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram404_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram406_run box27031_7_gram406_left_eq box27031_7_gram406_right_eq box27031_7_gram407_checked box27031_7_gram410_checked

def box27031_7_gram404 : Tree 12 := .split 13 0x713070a2a270a3407340a120a470213070a273a032a0a430a230 4 7 (-160344178163677) box27031_7_gram405 box27031_7_gram406
private theorem box27031_7_gram404_checked : box27031_7_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram380_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram404_run box27031_7_gram404_left_eq box27031_7_gram404_right_eq box27031_7_gram405_checked box27031_7_gram406_checked

def box27031_7_gram380 : Tree 12 := .split 0 0x0 0 10 (29257607385174) box27031_7_gram381 box27031_7_gram404
private theorem box27031_7_gram380_checked : box27031_7_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram344_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram380_run box27031_7_gram380_left_eq box27031_7_gram380_right_eq box27031_7_gram381_checked box27031_7_gram404_checked

def box27031_7_gram344 : Tree 12 := .split 1 0xa497 0 7 (88290880930018) box27031_7_gram345 box27031_7_gram380
theorem box27031_7_gram344_checked : box27031_7_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram343_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram344_run box27031_7_gram344_left_eq box27031_7_gram344_right_eq box27031_7_gram345_checked box27031_7_gram380_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
