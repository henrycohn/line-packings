module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram347_run : box27686_8_gram346_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram346_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram346_left

private def box27686_8_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram346_left 0 0 3 7 (60859746385644) false).map Grid.toRows)
private def box27686_8_gram347_left : Option (Grid 12) := box27686_8_gram347_leftRows.map Grid.ofRows
private theorem box27686_8_gram347_left_eq : splitChild? row27686Orientation.signs box27686_8_gram346_left 0 0 3 7 (60859746385644) false = box27686_8_gram347_left := by decide +kernel

private def box27686_8_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram346_left 0 0 3 7 (60859746385644) true).map Grid.toRows)
private def box27686_8_gram347_right : Option (Grid 12) := box27686_8_gram347_rightRows.map Grid.ofRows
private theorem box27686_8_gram347_right_eq : splitChild? row27686Orientation.signs box27686_8_gram346_left 0 0 3 7 (60859746385644) true = box27686_8_gram347_right := by decide +kernel

private def box27686_8_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram347_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_8_gram348_run0 : Option (Grid 12) := box27686_8_gram348_run0Rows.map Grid.ofRows
private theorem box27686_8_gram348_run0_eq : (box27686_8_gram347_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_8_gram348_run0 := by decide +kernel

private theorem box27686_8_gram348_run : box27686_8_gram347_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_8_gram348_run0 :=
  box27686_8_gram348_run0_eq

private def box27686_8_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram348_run0 0 0 1 10 (64791291125860) false).map Grid.toRows)
private def box27686_8_gram348_left : Option (Grid 12) := box27686_8_gram348_leftRows.map Grid.ofRows
private theorem box27686_8_gram348_left_eq : splitChild? row27686Orientation.signs box27686_8_gram348_run0 0 0 1 10 (64791291125860) false = box27686_8_gram348_left := by decide +kernel

private def box27686_8_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram348_run0 0 0 1 10 (64791291125860) true).map Grid.toRows)
private def box27686_8_gram348_right : Option (Grid 12) := box27686_8_gram348_rightRows.map Grid.ofRows
private theorem box27686_8_gram348_right_eq : splitChild? row27686Orientation.signs box27686_8_gram348_run0 0 0 1 10 (64791291125860) true = box27686_8_gram348_right := by decide +kernel

private theorem box27686_8_gram349_run : box27686_8_gram348_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram348_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram348_left

private def box27686_8_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram348_left 0 0 1 7 (-156091656736394) false).map Grid.toRows)
private def box27686_8_gram349_left : Option (Grid 12) := box27686_8_gram349_leftRows.map Grid.ofRows
private theorem box27686_8_gram349_left_eq : splitChild? row27686Orientation.signs box27686_8_gram348_left 0 0 1 7 (-156091656736394) false = box27686_8_gram349_left := by decide +kernel

private def box27686_8_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram348_left 0 0 1 7 (-156091656736394) true).map Grid.toRows)
private def box27686_8_gram349_right : Option (Grid 12) := box27686_8_gram349_rightRows.map Grid.ofRows
private theorem box27686_8_gram349_right_eq : splitChild? row27686Orientation.signs box27686_8_gram348_left 0 0 1 7 (-156091656736394) true = box27686_8_gram349_right := by decide +kernel

private def box27686_8_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram349_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_8_gram350_run0 : Option (Grid 12) := box27686_8_gram350_run0Rows.map Grid.ofRows
private theorem box27686_8_gram350_run0_eq : (box27686_8_gram349_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_8_gram350_run0 := by decide +kernel

private theorem box27686_8_gram350_run : box27686_8_gram349_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_8_gram350_run0 :=
  box27686_8_gram350_run0_eq

def box27686_8_gram350 : Tree 12 := .close 2 0x31203271
private theorem box27686_8_gram350_checked : box27686_8_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram349_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram350_run (by decide +kernel)

private def box27686_8_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram349_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_8_gram351_run0 : Option (Grid 12) := box27686_8_gram351_run0Rows.map Grid.ofRows
private theorem box27686_8_gram351_run0_eq : (box27686_8_gram349_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_8_gram351_run0 := by decide +kernel

private theorem box27686_8_gram351_run : box27686_8_gram349_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_8_gram351_run0 :=
  box27686_8_gram351_run0_eq

private def box27686_8_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram351_run0 0 0 3 7 (36761313329966) false).map Grid.toRows)
private def box27686_8_gram351_left : Option (Grid 12) := box27686_8_gram351_leftRows.map Grid.ofRows
private theorem box27686_8_gram351_left_eq : splitChild? row27686Orientation.signs box27686_8_gram351_run0 0 0 3 7 (36761313329966) false = box27686_8_gram351_left := by decide +kernel

private def box27686_8_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram351_run0 0 0 3 7 (36761313329966) true).map Grid.toRows)
private def box27686_8_gram351_right : Option (Grid 12) := box27686_8_gram351_rightRows.map Grid.ofRows
private theorem box27686_8_gram351_right_eq : splitChild? row27686Orientation.signs box27686_8_gram351_run0 0 0 3 7 (36761313329966) true = box27686_8_gram351_right := by decide +kernel

private theorem box27686_8_gram352_run : box27686_8_gram351_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram351_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram351_left

private def box27686_8_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram351_left 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram352_left : Option (Grid 12) := box27686_8_gram352_leftRows.map Grid.ofRows
private theorem box27686_8_gram352_left_eq : splitChild? row27686Orientation.signs box27686_8_gram351_left 0 0 1 10 (41348115526885) false = box27686_8_gram352_left := by decide +kernel

private def box27686_8_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram351_left 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram352_right : Option (Grid 12) := box27686_8_gram352_rightRows.map Grid.ofRows
private theorem box27686_8_gram352_right_eq : splitChild? row27686Orientation.signs box27686_8_gram351_left 0 0 1 10 (41348115526885) true = box27686_8_gram352_right := by decide +kernel

private def box27686_8_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram352_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471))).map Grid.toRows)
private def box27686_8_gram353_run0 : Option (Grid 12) := box27686_8_gram353_run0Rows.map Grid.ofRows
private theorem box27686_8_gram353_run0_eq : (box27686_8_gram352_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471)) = box27686_8_gram353_run0 := by decide +kernel

private theorem box27686_8_gram353_run : box27686_8_gram352_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471) = box27686_8_gram353_run0 :=
  box27686_8_gram353_run0_eq

private def box27686_8_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram353_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram353_left : Option (Grid 12) := box27686_8_gram353_leftRows.map Grid.ofRows
private theorem box27686_8_gram353_left_eq : splitChild? row27686Orientation.signs box27686_8_gram353_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram353_left := by decide +kernel

private def box27686_8_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram353_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram353_right : Option (Grid 12) := box27686_8_gram353_rightRows.map Grid.ofRows
private theorem box27686_8_gram353_right_eq : splitChild? row27686Orientation.signs box27686_8_gram353_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram353_right := by decide +kernel

private def box27686_8_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram353_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031))).map Grid.toRows)
private def box27686_8_gram354_run0 : Option (Grid 12) := box27686_8_gram354_run0Rows.map Grid.ofRows
private theorem box27686_8_gram354_run0_eq : (box27686_8_gram353_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031)) = box27686_8_gram354_run0 := by decide +kernel

private theorem box27686_8_gram354_run : box27686_8_gram353_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031) = box27686_8_gram354_run0 :=
  box27686_8_gram354_run0_eq

def box27686_8_gram354 : Tree 12 := .close 11 0x987387a198718741974084a184a59174a47154717031
private theorem box27686_8_gram354_checked : box27686_8_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram353_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram354_run (by decide +kernel)

private theorem box27686_8_gram355_run : box27686_8_gram353_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram353_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram353_right

private def box27686_8_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram353_right 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram355_left : Option (Grid 12) := box27686_8_gram355_leftRows.map Grid.ofRows
private theorem box27686_8_gram355_left_eq : splitChild? row27686Orientation.signs box27686_8_gram353_right 0 0 3 7 (24712096802127) false = box27686_8_gram355_left := by decide +kernel

private def box27686_8_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram353_right 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram355_right : Option (Grid 12) := box27686_8_gram355_rightRows.map Grid.ofRows
private theorem box27686_8_gram355_right_eq : splitChild? row27686Orientation.signs box27686_8_gram353_right 0 0 3 7 (24712096802127) true = box27686_8_gram355_right := by decide +kernel

private def box27686_8_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram355_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3419740437143707031))).map Grid.toRows)
private def box27686_8_gram356_run0 : Option (Grid 12) := box27686_8_gram356_run0Rows.map Grid.ofRows
private theorem box27686_8_gram356_run0_eq : (box27686_8_gram355_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3419740437143707031)) = box27686_8_gram356_run0 := by decide +kernel

private theorem box27686_8_gram356_run : box27686_8_gram355_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3419740437143707031) = box27686_8_gram356_run0 :=
  box27686_8_gram356_run0_eq

def box27686_8_gram356 : Tree 12 := .close 9 0x987387a1987187a3a3419740437143707031
private theorem box27686_8_gram356_checked : box27686_8_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram355_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram356_run (by decide +kernel)

private def box27686_8_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram355_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_8_gram357_run0 : Option (Grid 12) := box27686_8_gram357_run0Rows.map Grid.ofRows
private theorem box27686_8_gram357_run0_eq : (box27686_8_gram355_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_8_gram357_run0 := by decide +kernel

private theorem box27686_8_gram357_run : box27686_8_gram355_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_8_gram357_run0 :=
  box27686_8_gram357_run0_eq

def box27686_8_gram357 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_8_gram357_checked : box27686_8_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram355_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram357_run (by decide +kernel)

def box27686_8_gram355 : Tree 12 := .split 0 0x0 3 7 (24712096802127) box27686_8_gram356 box27686_8_gram357
private theorem box27686_8_gram355_checked : box27686_8_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram353_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram355_run box27686_8_gram355_left_eq box27686_8_gram355_right_eq box27686_8_gram356_checked box27686_8_gram357_checked

def box27686_8_gram353 : Tree 12 := .split 4 0xa34185a154a1a471 1 7 (-133884649530103) box27686_8_gram354 box27686_8_gram355
private theorem box27686_8_gram353_checked : box27686_8_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram352_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram353_run box27686_8_gram353_left_eq box27686_8_gram353_right_eq box27686_8_gram354_checked box27686_8_gram355_checked

private def box27686_8_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram352_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_8_gram358_run0 : Option (Grid 12) := box27686_8_gram358_run0Rows.map Grid.ofRows
private theorem box27686_8_gram358_run0_eq : (box27686_8_gram352_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_8_gram358_run0 := by decide +kernel

private theorem box27686_8_gram358_run : box27686_8_gram352_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_8_gram358_run0 :=
  box27686_8_gram358_run0_eq

private def box27686_8_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram358_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram358_left : Option (Grid 12) := box27686_8_gram358_leftRows.map Grid.ofRows
private theorem box27686_8_gram358_left_eq : splitChild? row27686Orientation.signs box27686_8_gram358_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram358_left := by decide +kernel

private def box27686_8_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram358_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram358_right : Option (Grid 12) := box27686_8_gram358_rightRows.map Grid.ofRows
private theorem box27686_8_gram358_right_eq : splitChild? row27686Orientation.signs box27686_8_gram358_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram358_right := by decide +kernel

private def box27686_8_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram358_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031))).map Grid.toRows)
private def box27686_8_gram359_run0 : Option (Grid 12) := box27686_8_gram359_run0Rows.map Grid.ofRows
private theorem box27686_8_gram359_run0_eq : (box27686_8_gram358_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031)) = box27686_8_gram359_run0 := by decide +kernel

private theorem box27686_8_gram359_run : box27686_8_gram358_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031) = box27686_8_gram359_run0 :=
  box27686_8_gram359_run0_eq

def box27686_8_gram359 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414370a4717031
private theorem box27686_8_gram359_checked : box27686_8_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram359_run (by decide +kernel)

private def box27686_8_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram358_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a4717031))).map Grid.toRows)
private def box27686_8_gram360_run0 : Option (Grid 12) := box27686_8_gram360_run0Rows.map Grid.ofRows
private theorem box27686_8_gram360_run0_eq : (box27686_8_gram358_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a4717031)) = box27686_8_gram360_run0 := by decide +kernel

private theorem box27686_8_gram360_run : box27686_8_gram358_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a4717031) = box27686_8_gram360_run0 :=
  box27686_8_gram360_run0_eq

def box27686_8_gram360 : Tree 12 := .close 10 0x987387a19871974087a3a34143714370a4717031
private theorem box27686_8_gram360_checked : box27686_8_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram358_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram360_run (by decide +kernel)

def box27686_8_gram358 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133884649530103) box27686_8_gram359 box27686_8_gram360
private theorem box27686_8_gram358_checked : box27686_8_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram358_run box27686_8_gram358_left_eq box27686_8_gram358_right_eq box27686_8_gram359_checked box27686_8_gram360_checked

def box27686_8_gram352 : Tree 12 := .split 0 0x0 1 10 (41348115526885) box27686_8_gram353 box27686_8_gram358
private theorem box27686_8_gram352_checked : box27686_8_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram351_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram352_run box27686_8_gram352_left_eq box27686_8_gram352_right_eq box27686_8_gram353_checked box27686_8_gram358_checked

private def box27686_8_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram351_right.bind (run row27686Orientation.signs 6 0x321021303210923021303271))).map Grid.toRows)
private def box27686_8_gram361_run0 : Option (Grid 12) := box27686_8_gram361_run0Rows.map Grid.ofRows
private theorem box27686_8_gram361_run0_eq : (box27686_8_gram351_right.bind (run row27686Orientation.signs 6 0x321021303210923021303271)) = box27686_8_gram361_run0 := by decide +kernel

private theorem box27686_8_gram361_run : box27686_8_gram351_right.bind (run row27686Orientation.signs 6 0x321021303210923021303271) = box27686_8_gram361_run0 :=
  box27686_8_gram361_run0_eq

private def box27686_8_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram361_run0 0 0 1 10 (41348115526885) false).map Grid.toRows)
private def box27686_8_gram361_left : Option (Grid 12) := box27686_8_gram361_leftRows.map Grid.ofRows
private theorem box27686_8_gram361_left_eq : splitChild? row27686Orientation.signs box27686_8_gram361_run0 0 0 1 10 (41348115526885) false = box27686_8_gram361_left := by decide +kernel

private def box27686_8_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram361_run0 0 0 1 10 (41348115526885) true).map Grid.toRows)
private def box27686_8_gram361_right : Option (Grid 12) := box27686_8_gram361_rightRows.map Grid.ofRows
private theorem box27686_8_gram361_right_eq : splitChild? row27686Orientation.signs box27686_8_gram361_run0 0 0 1 10 (41348115526885) true = box27686_8_gram361_right := by decide +kernel

private def box27686_8_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram361_left.bind (run row27686Orientation.signs 3 0x85a154a1a251))).map Grid.toRows)
private def box27686_8_gram362_run0 : Option (Grid 12) := box27686_8_gram362_run0Rows.map Grid.ofRows
private theorem box27686_8_gram362_run0_eq : (box27686_8_gram361_left.bind (run row27686Orientation.signs 3 0x85a154a1a251)) = box27686_8_gram362_run0 := by decide +kernel

private theorem box27686_8_gram362_run : box27686_8_gram361_left.bind (run row27686Orientation.signs 3 0x85a154a1a251) = box27686_8_gram362_run0 :=
  box27686_8_gram362_run0_eq

private def box27686_8_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram362_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram362_left : Option (Grid 12) := box27686_8_gram362_leftRows.map Grid.ofRows
private theorem box27686_8_gram362_left_eq : splitChild? row27686Orientation.signs box27686_8_gram362_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram362_left := by decide +kernel

private def box27686_8_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram362_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram362_right : Option (Grid 12) := box27686_8_gram362_rightRows.map Grid.ofRows
private theorem box27686_8_gram362_right_eq : splitChild? row27686Orientation.signs box27686_8_gram362_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram362_right := by decide +kernel

private def box27686_8_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram362_left.bind (run row27686Orientation.signs 10 0xa281a2512130321082a782732173a27132718731))).map Grid.toRows)
private def box27686_8_gram363_run0 : Option (Grid 12) := box27686_8_gram363_run0Rows.map Grid.ofRows
private theorem box27686_8_gram363_run0_eq : (box27686_8_gram362_left.bind (run row27686Orientation.signs 10 0xa281a2512130321082a782732173a27132718731)) = box27686_8_gram363_run0 := by decide +kernel

private theorem box27686_8_gram363_run : box27686_8_gram362_left.bind (run row27686Orientation.signs 10 0xa281a2512130321082a782732173a27132718731) = box27686_8_gram363_run0 :=
  box27686_8_gram363_run0_eq

def box27686_8_gram363 : Tree 12 := .close 10 0xa281a2512130321082a782732173a27132718731
private theorem box27686_8_gram363_checked : box27686_8_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram362_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram363_run (by decide +kernel)

private def box27686_8_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram362_right.bind (run row27686Orientation.signs 5 0x75a1a47154714371a271))).map Grid.toRows)
private def box27686_8_gram364_run0 : Option (Grid 12) := box27686_8_gram364_run0Rows.map Grid.ofRows
private theorem box27686_8_gram364_run0_eq : (box27686_8_gram362_right.bind (run row27686Orientation.signs 5 0x75a1a47154714371a271)) = box27686_8_gram364_run0 := by decide +kernel

private theorem box27686_8_gram364_run : box27686_8_gram362_right.bind (run row27686Orientation.signs 5 0x75a1a47154714371a271) = box27686_8_gram364_run0 :=
  box27686_8_gram364_run0_eq

private def box27686_8_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram364_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram364_left : Option (Grid 12) := box27686_8_gram364_leftRows.map Grid.ofRows
private theorem box27686_8_gram364_left_eq : splitChild? row27686Orientation.signs box27686_8_gram364_run0 0 0 3 7 (48810529857805) false = box27686_8_gram364_left := by decide +kernel

private def box27686_8_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram364_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram364_right : Option (Grid 12) := box27686_8_gram364_rightRows.map Grid.ofRows
private theorem box27686_8_gram364_right_eq : splitChild? row27686Orientation.signs box27686_8_gram364_run0 0 0 3 7 (48810529857805) true = box27686_8_gram364_right := by decide +kernel

private def box27686_8_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram364_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031))).map Grid.toRows)
private def box27686_8_gram365_run0 : Option (Grid 12) := box27686_8_gram365_run0Rows.map Grid.ofRows
private theorem box27686_8_gram365_run0_eq : (box27686_8_gram364_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031)) = box27686_8_gram365_run0 := by decide +kernel

private theorem box27686_8_gram365_run : box27686_8_gram364_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031) = box27686_8_gram365_run0 :=
  box27686_8_gram365_run0_eq

def box27686_8_gram365 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3417031
private theorem box27686_8_gram365_checked : box27686_8_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram365_run (by decide +kernel)

private def box27686_8_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram364_right.bind (run row27686Orientation.signs 28 0x90a880a7a094a983a083a07380739852873282a152a1a371a271a251a94195419231a3212130321082a79573827391732173327187317031))).map Grid.toRows)
private def box27686_8_gram366_run0 : Option (Grid 12) := box27686_8_gram366_run0Rows.map Grid.ofRows
private theorem box27686_8_gram366_run0_eq : (box27686_8_gram364_right.bind (run row27686Orientation.signs 28 0x90a880a7a094a983a083a07380739852873282a152a1a371a271a251a94195419231a3212130321082a79573827391732173327187317031)) = box27686_8_gram366_run0 := by decide +kernel

private theorem box27686_8_gram366_run : box27686_8_gram364_right.bind (run row27686Orientation.signs 28 0x90a880a7a094a983a083a07380739852873282a152a1a371a271a251a94195419231a3212130321082a79573827391732173327187317031) = box27686_8_gram366_run0 :=
  box27686_8_gram366_run0_eq

def box27686_8_gram366 : Tree 12 := .close 28 0x90a880a7a094a983a083a07380739852873282a152a1a371a271a251a94195419231a3212130321082a79573827391732173327187317031
private theorem box27686_8_gram366_checked : box27686_8_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram364_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram366_run (by decide +kernel)

def box27686_8_gram364 : Tree 12 := .split 5 0x75a1a47154714371a271 3 7 (48810529857805) box27686_8_gram365 box27686_8_gram366
private theorem box27686_8_gram364_checked : box27686_8_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram364_run box27686_8_gram364_left_eq box27686_8_gram364_right_eq box27686_8_gram365_checked box27686_8_gram366_checked

def box27686_8_gram362 : Tree 12 := .split 3 0x85a154a1a251 1 7 (-133884649530103) box27686_8_gram363 box27686_8_gram364
private theorem box27686_8_gram362_checked : box27686_8_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram361_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram362_run box27686_8_gram362_left_eq box27686_8_gram362_right_eq box27686_8_gram363_checked box27686_8_gram364_checked

private theorem box27686_8_gram367_run : box27686_8_gram361_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram361_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram361_right

private def box27686_8_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram361_right 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram367_left : Option (Grid 12) := box27686_8_gram367_leftRows.map Grid.ofRows
private theorem box27686_8_gram367_left_eq : splitChild? row27686Orientation.signs box27686_8_gram361_right 0 0 1 7 (-133884649530103) false = box27686_8_gram367_left := by decide +kernel

private def box27686_8_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram361_right 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram367_right : Option (Grid 12) := box27686_8_gram367_rightRows.map Grid.ofRows
private theorem box27686_8_gram367_right_eq : splitChild? row27686Orientation.signs box27686_8_gram361_right 0 0 1 7 (-133884649530103) true = box27686_8_gram367_right := by decide +kernel

private def box27686_8_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram367_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a941a3419870437097402130321021738073a471327187317031))).map Grid.toRows)
private def box27686_8_gram368_run0 : Option (Grid 12) := box27686_8_gram368_run0Rows.map Grid.ofRows
private theorem box27686_8_gram368_run0_eq : (box27686_8_gram367_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a941a3419870437097402130321021738073a471327187317031)) = box27686_8_gram368_run0 := by decide +kernel

private theorem box27686_8_gram368_run : box27686_8_gram367_left.bind (run row27686Orientation.signs 18 0xa094a983a073a372a271a941a3419870437097402130321021738073a471327187317031) = box27686_8_gram368_run0 :=
  box27686_8_gram368_run0_eq

def box27686_8_gram368 : Tree 12 := .close 18 0xa094a983a073a372a271a941a3419870437097402130321021738073a471327187317031
private theorem box27686_8_gram368_checked : box27686_8_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram367_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram368_run (by decide +kernel)

private def box27686_8_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram367_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471))).map Grid.toRows)
private def box27686_8_gram369_run0 : Option (Grid 12) := box27686_8_gram369_run0Rows.map Grid.ofRows
private theorem box27686_8_gram369_run0_eq : (box27686_8_gram367_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471)) = box27686_8_gram369_run0 := by decide +kernel

private theorem box27686_8_gram369_run : box27686_8_gram367_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471) = box27686_8_gram369_run0 :=
  box27686_8_gram369_run0_eq

private def box27686_8_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram369_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram369_left : Option (Grid 12) := box27686_8_gram369_leftRows.map Grid.ofRows
private theorem box27686_8_gram369_left_eq : splitChild? row27686Orientation.signs box27686_8_gram369_run0 0 0 3 7 (48810529857805) false = box27686_8_gram369_left := by decide +kernel

private def box27686_8_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram369_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram369_right : Option (Grid 12) := box27686_8_gram369_rightRows.map Grid.ofRows
private theorem box27686_8_gram369_right_eq : splitChild? row27686Orientation.signs box27686_8_gram369_run0 0 0 3 7 (48810529857805) true = box27686_8_gram369_right := by decide +kernel

private def box27686_8_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram369_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_8_gram370_run0 : Option (Grid 12) := box27686_8_gram370_run0Rows.map Grid.ofRows
private theorem box27686_8_gram370_run0_eq : (box27686_8_gram369_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_8_gram370_run0 := by decide +kernel

private theorem box27686_8_gram370_run : box27686_8_gram369_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_8_gram370_run0 :=
  box27686_8_gram370_run0_eq

def box27686_8_gram370 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_8_gram370_checked : box27686_8_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram370_run (by decide +kernel)

private def box27686_8_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram369_right.bind (run row27686Orientation.signs 26 0xa84184a08490983084a5849385738073873282a1a27198302130321082738073213087a3a083a273a073a3714371327187317031))).map Grid.toRows)
private def box27686_8_gram371_run0 : Option (Grid 12) := box27686_8_gram371_run0Rows.map Grid.ofRows
private theorem box27686_8_gram371_run0_eq : (box27686_8_gram369_right.bind (run row27686Orientation.signs 26 0xa84184a08490983084a5849385738073873282a1a27198302130321082738073213087a3a083a273a073a3714371327187317031)) = box27686_8_gram371_run0 := by decide +kernel

private theorem box27686_8_gram371_run : box27686_8_gram369_right.bind (run row27686Orientation.signs 26 0xa84184a08490983084a5849385738073873282a1a27198302130321082738073213087a3a083a273a073a3714371327187317031) = box27686_8_gram371_run0 :=
  box27686_8_gram371_run0_eq

def box27686_8_gram371 : Tree 12 := .close 26 0xa84184a08490983084a5849385738073873282a1a27198302130321082738073213087a3a083a273a073a3714371327187317031
private theorem box27686_8_gram371_checked : box27686_8_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram369_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram371_run (by decide +kernel)

def box27686_8_gram369 : Tree 12 := .split 5 0xa341435175a154a1a471 3 7 (48810529857805) box27686_8_gram370 box27686_8_gram371
private theorem box27686_8_gram369_checked : box27686_8_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram367_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram369_run box27686_8_gram369_left_eq box27686_8_gram369_right_eq box27686_8_gram370_checked box27686_8_gram371_checked

def box27686_8_gram367 : Tree 12 := .split 0 0x0 1 7 (-133884649530103) box27686_8_gram368 box27686_8_gram369
private theorem box27686_8_gram367_checked : box27686_8_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram361_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram367_run box27686_8_gram367_left_eq box27686_8_gram367_right_eq box27686_8_gram368_checked box27686_8_gram369_checked

def box27686_8_gram361 : Tree 12 := .split 6 0x321021303210923021303271 1 10 (41348115526885) box27686_8_gram362 box27686_8_gram367
private theorem box27686_8_gram361_checked : box27686_8_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram361_run box27686_8_gram361_left_eq box27686_8_gram361_right_eq box27686_8_gram362_checked box27686_8_gram367_checked

def box27686_8_gram351 : Tree 12 := .split 1 0x9741 3 7 (36761313329966) box27686_8_gram352 box27686_8_gram361
private theorem box27686_8_gram351_checked : box27686_8_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram351_run box27686_8_gram351_left_eq box27686_8_gram351_right_eq box27686_8_gram352_checked box27686_8_gram361_checked

def box27686_8_gram349 : Tree 12 := .split 0 0x0 1 7 (-156091656736394) box27686_8_gram350 box27686_8_gram351
private theorem box27686_8_gram349_checked : box27686_8_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram348_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram349_run box27686_8_gram349_left_eq box27686_8_gram349_right_eq box27686_8_gram350_checked box27686_8_gram351_checked

private theorem box27686_8_gram372_run : box27686_8_gram348_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram348_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram348_right

private def box27686_8_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram348_right 0 0 1 7 (-156091656736394) false).map Grid.toRows)
private def box27686_8_gram372_left : Option (Grid 12) := box27686_8_gram372_leftRows.map Grid.ofRows
private theorem box27686_8_gram372_left_eq : splitChild? row27686Orientation.signs box27686_8_gram348_right 0 0 1 7 (-156091656736394) false = box27686_8_gram372_left := by decide +kernel

private def box27686_8_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram348_right 0 0 1 7 (-156091656736394) true).map Grid.toRows)
private def box27686_8_gram372_right : Option (Grid 12) := box27686_8_gram372_rightRows.map Grid.ofRows
private theorem box27686_8_gram372_right_eq : splitChild? row27686Orientation.signs box27686_8_gram348_right 0 0 1 7 (-156091656736394) true = box27686_8_gram372_right := by decide +kernel

private def box27686_8_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram372_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_8_gram373_run0 : Option (Grid 12) := box27686_8_gram373_run0Rows.map Grid.ofRows
private theorem box27686_8_gram373_run0_eq : (box27686_8_gram372_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_8_gram373_run0 := by decide +kernel

private theorem box27686_8_gram373_run : box27686_8_gram372_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_8_gram373_run0 :=
  box27686_8_gram373_run0_eq

def box27686_8_gram373 : Tree 12 := .close 2 0x31203271
private theorem box27686_8_gram373_checked : box27686_8_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram372_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram373_run (by decide +kernel)

private def box27686_8_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram372_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_8_gram374_run0 : Option (Grid 12) := box27686_8_gram374_run0Rows.map Grid.ofRows
private theorem box27686_8_gram374_run0_eq : (box27686_8_gram372_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_8_gram374_run0 := by decide +kernel

private theorem box27686_8_gram374_run : box27686_8_gram372_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_8_gram374_run0 :=
  box27686_8_gram374_run0_eq

private def box27686_8_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram374_run0 0 0 3 7 (36761313329966) false).map Grid.toRows)
private def box27686_8_gram374_left : Option (Grid 12) := box27686_8_gram374_leftRows.map Grid.ofRows
private theorem box27686_8_gram374_left_eq : splitChild? row27686Orientation.signs box27686_8_gram374_run0 0 0 3 7 (36761313329966) false = box27686_8_gram374_left := by decide +kernel

private def box27686_8_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram374_run0 0 0 3 7 (36761313329966) true).map Grid.toRows)
private def box27686_8_gram374_right : Option (Grid 12) := box27686_8_gram374_rightRows.map Grid.ofRows
private theorem box27686_8_gram374_right_eq : splitChild? row27686Orientation.signs box27686_8_gram374_run0 0 0 3 7 (36761313329966) true = box27686_8_gram374_right := by decide +kernel

private theorem box27686_8_gram375_run : box27686_8_gram374_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram374_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram374_left

private def box27686_8_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram374_left 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram375_left : Option (Grid 12) := box27686_8_gram375_leftRows.map Grid.ofRows
private theorem box27686_8_gram375_left_eq : splitChild? row27686Orientation.signs box27686_8_gram374_left 0 0 1 10 (88234466724835) false = box27686_8_gram375_left := by decide +kernel

private def box27686_8_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram374_left 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram375_right : Option (Grid 12) := box27686_8_gram375_rightRows.map Grid.ofRows
private theorem box27686_8_gram375_right_eq : splitChild? row27686Orientation.signs box27686_8_gram374_left 0 0 1 10 (88234466724835) true = box27686_8_gram375_right := by decide +kernel

private def box27686_8_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram375_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_8_gram376_run0 : Option (Grid 12) := box27686_8_gram376_run0Rows.map Grid.ofRows
private theorem box27686_8_gram376_run0_eq : (box27686_8_gram375_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_8_gram376_run0 := by decide +kernel

private theorem box27686_8_gram376_run : box27686_8_gram375_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_8_gram376_run0 :=
  box27686_8_gram376_run0_eq

private def box27686_8_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram376_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram376_left : Option (Grid 12) := box27686_8_gram376_leftRows.map Grid.ofRows
private theorem box27686_8_gram376_left_eq : splitChild? row27686Orientation.signs box27686_8_gram376_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram376_left := by decide +kernel

private def box27686_8_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram376_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram376_right : Option (Grid 12) := box27686_8_gram376_rightRows.map Grid.ofRows
private theorem box27686_8_gram376_right_eq : splitChild? row27686Orientation.signs box27686_8_gram376_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram376_right := by decide +kernel

private def box27686_8_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram376_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031))).map Grid.toRows)
private def box27686_8_gram377_run0 : Option (Grid 12) := box27686_8_gram377_run0Rows.map Grid.ofRows
private theorem box27686_8_gram377_run0_eq : (box27686_8_gram376_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031)) = box27686_8_gram377_run0 := by decide +kernel

private theorem box27686_8_gram377_run : box27686_8_gram376_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031) = box27686_8_gram377_run0 :=
  box27686_8_gram377_run0_eq

def box27686_8_gram377 : Tree 12 := .close 10 0x987387a19870974087a3a34143714370a4717031
private theorem box27686_8_gram377_checked : box27686_8_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram376_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram377_run (by decide +kernel)

private def box27686_8_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram376_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_8_gram378_run0 : Option (Grid 12) := box27686_8_gram378_run0Rows.map Grid.ofRows
private theorem box27686_8_gram378_run0_eq : (box27686_8_gram376_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031)) = box27686_8_gram378_run0 := by decide +kernel

private theorem box27686_8_gram378_run : box27686_8_gram376_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031) = box27686_8_gram378_run0 :=
  box27686_8_gram378_run0_eq

def box27686_8_gram378 : Tree 12 := .close 10 0x987387a19871974087a3a3414031a47143717031
private theorem box27686_8_gram378_checked : box27686_8_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram376_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram378_run (by decide +kernel)

def box27686_8_gram376 : Tree 12 := .split 2 0x435154a1 1 7 (-133884649530103) box27686_8_gram377 box27686_8_gram378
private theorem box27686_8_gram376_checked : box27686_8_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram375_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram376_run box27686_8_gram376_left_eq box27686_8_gram376_right_eq box27686_8_gram377_checked box27686_8_gram378_checked

private def box27686_8_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram375_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_8_gram379_run0 : Option (Grid 12) := box27686_8_gram379_run0Rows.map Grid.ofRows
private theorem box27686_8_gram379_run0_eq : (box27686_8_gram375_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_8_gram379_run0 := by decide +kernel

private theorem box27686_8_gram379_run : box27686_8_gram375_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_8_gram379_run0 :=
  box27686_8_gram379_run0_eq

private def box27686_8_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram379_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram379_left : Option (Grid 12) := box27686_8_gram379_leftRows.map Grid.ofRows
private theorem box27686_8_gram379_left_eq : splitChild? row27686Orientation.signs box27686_8_gram379_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram379_left := by decide +kernel

private def box27686_8_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram379_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram379_right : Option (Grid 12) := box27686_8_gram379_rightRows.map Grid.ofRows
private theorem box27686_8_gram379_right_eq : splitChild? row27686Orientation.signs box27686_8_gram379_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram379_right := by decide +kernel

private def box27686_8_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram379_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490a940a983987090738073974087a3a073a051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_8_gram380_run0 : Option (Grid 12) := box27686_8_gram380_run0Rows.map Grid.ofRows
private theorem box27686_8_gram380_run0_eq : (box27686_8_gram379_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490a940a983987090738073974087a3a073a051a3414031507375a1a47143717031)) = box27686_8_gram380_run0 := by decide +kernel

private theorem box27686_8_gram380_run : box27686_8_gram379_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490a940a983987090738073974087a3a073a051a3414031507375a1a47143717031) = box27686_8_gram380_run0 :=
  box27686_8_gram380_run0_eq

def box27686_8_gram380 : Tree 12 := .close 21 0xa094a983a073a341a490a940a983987090738073974087a3a073a051a3414031507375a1a47143717031
private theorem box27686_8_gram380_checked : box27686_8_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram379_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram380_run (by decide +kernel)

private def box27686_8_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram379_right.bind (run row27686Orientation.signs 21 0xa087a09470948793a9839783807387a19871974087a39173a051a34140319740507375a1a47143717031))).map Grid.toRows)
private def box27686_8_gram381_run0 : Option (Grid 12) := box27686_8_gram381_run0Rows.map Grid.ofRows
private theorem box27686_8_gram381_run0_eq : (box27686_8_gram379_right.bind (run row27686Orientation.signs 21 0xa087a09470948793a9839783807387a19871974087a39173a051a34140319740507375a1a47143717031)) = box27686_8_gram381_run0 := by decide +kernel

private theorem box27686_8_gram381_run : box27686_8_gram379_right.bind (run row27686Orientation.signs 21 0xa087a09470948793a9839783807387a19871974087a39173a051a34140319740507375a1a47143717031) = box27686_8_gram381_run0 :=
  box27686_8_gram381_run0_eq

def box27686_8_gram381 : Tree 12 := .close 21 0xa087a09470948793a9839783807387a19871974087a39173a051a34140319740507375a1a47143717031
private theorem box27686_8_gram381_checked : box27686_8_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram379_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram381_run (by decide +kernel)

def box27686_8_gram379 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133884649530103) box27686_8_gram380 box27686_8_gram381
private theorem box27686_8_gram379_checked : box27686_8_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram375_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram379_run box27686_8_gram379_left_eq box27686_8_gram379_right_eq box27686_8_gram380_checked box27686_8_gram381_checked

def box27686_8_gram375 : Tree 12 := .split 0 0x0 1 10 (88234466724835) box27686_8_gram376 box27686_8_gram379
private theorem box27686_8_gram375_checked : box27686_8_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram374_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram375_run box27686_8_gram375_left_eq box27686_8_gram375_right_eq box27686_8_gram376_checked box27686_8_gram379_checked

private def box27686_8_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram374_right.bind (run row27686Orientation.signs 3 0x321021737031))).map Grid.toRows)
private def box27686_8_gram382_run0 : Option (Grid 12) := box27686_8_gram382_run0Rows.map Grid.ofRows
private theorem box27686_8_gram382_run0_eq : (box27686_8_gram374_right.bind (run row27686Orientation.signs 3 0x321021737031)) = box27686_8_gram382_run0 := by decide +kernel

private theorem box27686_8_gram382_run : box27686_8_gram374_right.bind (run row27686Orientation.signs 3 0x321021737031) = box27686_8_gram382_run0 :=
  box27686_8_gram382_run0_eq

private def box27686_8_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram382_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram382_left : Option (Grid 12) := box27686_8_gram382_leftRows.map Grid.ofRows
private theorem box27686_8_gram382_left_eq : splitChild? row27686Orientation.signs box27686_8_gram382_run0 0 0 1 10 (88234466724835) false = box27686_8_gram382_left := by decide +kernel

private def box27686_8_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram382_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram382_right : Option (Grid 12) := box27686_8_gram382_rightRows.map Grid.ofRows
private theorem box27686_8_gram382_right_eq : splitChild? row27686Orientation.signs box27686_8_gram382_run0 0 0 1 10 (88234466724835) true = box27686_8_gram382_right := by decide +kernel

private def box27686_8_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram382_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_8_gram383_run0 : Option (Grid 12) := box27686_8_gram383_run0Rows.map Grid.ofRows
private theorem box27686_8_gram383_run0_eq : (box27686_8_gram382_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_8_gram383_run0 := by decide +kernel

private theorem box27686_8_gram383_run : box27686_8_gram382_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_8_gram383_run0 :=
  box27686_8_gram383_run0_eq

private def box27686_8_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram383_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram383_left : Option (Grid 12) := box27686_8_gram383_leftRows.map Grid.ofRows
private theorem box27686_8_gram383_left_eq : splitChild? row27686Orientation.signs box27686_8_gram383_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram383_left := by decide +kernel

private def box27686_8_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram383_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram383_right : Option (Grid 12) := box27686_8_gram383_rightRows.map Grid.ofRows
private theorem box27686_8_gram383_right_eq : splitChild? row27686Orientation.signs box27686_8_gram383_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram383_right := by decide +kernel

private def box27686_8_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram383_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a051a941a341a3219870974021303210a27321738073507375a1a4714371a27132717031))).map Grid.toRows)
private def box27686_8_gram384_run0 : Option (Grid 12) := box27686_8_gram384_run0Rows.map Grid.ofRows
private theorem box27686_8_gram384_run0_eq : (box27686_8_gram383_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a051a941a341a3219870974021303210a27321738073507375a1a4714371a27132717031)) = box27686_8_gram384_run0 := by decide +kernel

private theorem box27686_8_gram384_run : box27686_8_gram383_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a051a941a341a3219870974021303210a27321738073507375a1a4714371a27132717031) = box27686_8_gram384_run0 :=
  box27686_8_gram384_run0_eq

def box27686_8_gram384 : Tree 12 := .close 22 0xa094a983a0739073a051a941a341a3219870974021303210a27321738073507375a1a4714371a27132717031
private theorem box27686_8_gram384_checked : box27686_8_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram383_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram384_run (by decide +kernel)

private def box27686_8_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram383_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_8_gram385_run0 : Option (Grid 12) := box27686_8_gram385_run0Rows.map Grid.ofRows
private theorem box27686_8_gram385_run0_eq : (box27686_8_gram383_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371)) = box27686_8_gram385_run0 := by decide +kernel

private theorem box27686_8_gram385_run : box27686_8_gram383_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371) = box27686_8_gram385_run0 :=
  box27686_8_gram385_run0_eq

def box27686_8_gram385 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414031a4714371
private theorem box27686_8_gram385_checked : box27686_8_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram383_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram385_run (by decide +kernel)

def box27686_8_gram383 : Tree 12 := .split 4 0xa341435154a1a471 1 7 (-133884649530103) box27686_8_gram384 box27686_8_gram385
private theorem box27686_8_gram383_checked : box27686_8_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram383_run box27686_8_gram383_left_eq box27686_8_gram383_right_eq box27686_8_gram384_checked box27686_8_gram385_checked

private def box27686_8_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram382_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941))).map Grid.toRows)
private def box27686_8_gram386_run0 : Option (Grid 12) := box27686_8_gram386_run0Rows.map Grid.ofRows
private theorem box27686_8_gram386_run0_eq : (box27686_8_gram382_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941)) = box27686_8_gram386_run0 := by decide +kernel

private theorem box27686_8_gram386_run : box27686_8_gram382_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941) = box27686_8_gram386_run0 :=
  box27686_8_gram386_run0_eq

private def box27686_8_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram386_run0 0 0 1 7 (-133884649530103) false).map Grid.toRows)
private def box27686_8_gram386_left : Option (Grid 12) := box27686_8_gram386_leftRows.map Grid.ofRows
private theorem box27686_8_gram386_left_eq : splitChild? row27686Orientation.signs box27686_8_gram386_run0 0 0 1 7 (-133884649530103) false = box27686_8_gram386_left := by decide +kernel

private def box27686_8_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram386_run0 0 0 1 7 (-133884649530103) true).map Grid.toRows)
private def box27686_8_gram386_right : Option (Grid 12) := box27686_8_gram386_rightRows.map Grid.ofRows
private theorem box27686_8_gram386_right_eq : splitChild? row27686Orientation.signs box27686_8_gram386_run0 0 0 1 7 (-133884649530103) true = box27686_8_gram386_right := by decide +kernel

private def box27686_8_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram386_left.bind (run row27686Orientation.signs 14 0xa9839871a34187a09870a370a94097409173a0738073a47143717031))).map Grid.toRows)
private def box27686_8_gram387_run0 : Option (Grid 12) := box27686_8_gram387_run0Rows.map Grid.ofRows
private theorem box27686_8_gram387_run0_eq : (box27686_8_gram386_left.bind (run row27686Orientation.signs 14 0xa9839871a34187a09870a370a94097409173a0738073a47143717031)) = box27686_8_gram387_run0 := by decide +kernel

private theorem box27686_8_gram387_run : box27686_8_gram386_left.bind (run row27686Orientation.signs 14 0xa9839871a34187a09870a370a94097409173a0738073a47143717031) = box27686_8_gram387_run0 :=
  box27686_8_gram387_run0_eq

def box27686_8_gram387 : Tree 12 := .close 14 0xa9839871a34187a09870a370a94097409173a0738073a47143717031
private theorem box27686_8_gram387_checked : box27686_8_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram386_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram387_run (by decide +kernel)

private def box27686_8_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram386_right.bind (run row27686Orientation.signs 6 0x87a3a341435154a1a4714371))).map Grid.toRows)
private def box27686_8_gram388_run0 : Option (Grid 12) := box27686_8_gram388_run0Rows.map Grid.ofRows
private theorem box27686_8_gram388_run0_eq : (box27686_8_gram386_right.bind (run row27686Orientation.signs 6 0x87a3a341435154a1a4714371)) = box27686_8_gram388_run0 := by decide +kernel

private theorem box27686_8_gram388_run : box27686_8_gram386_right.bind (run row27686Orientation.signs 6 0x87a3a341435154a1a4714371) = box27686_8_gram388_run0 :=
  box27686_8_gram388_run0_eq

private def box27686_8_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram388_run0 0 0 3 7 (48810529857805) false).map Grid.toRows)
private def box27686_8_gram388_left : Option (Grid 12) := box27686_8_gram388_leftRows.map Grid.ofRows
private theorem box27686_8_gram388_left_eq : splitChild? row27686Orientation.signs box27686_8_gram388_run0 0 0 3 7 (48810529857805) false = box27686_8_gram388_left := by decide +kernel

private def box27686_8_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram388_run0 0 0 3 7 (48810529857805) true).map Grid.toRows)
private def box27686_8_gram388_right : Option (Grid 12) := box27686_8_gram388_rightRows.map Grid.ofRows
private theorem box27686_8_gram388_right_eq : splitChild? row27686Orientation.signs box27686_8_gram388_run0 0 0 3 7 (48810529857805) true = box27686_8_gram388_right := by decide +kernel

private def box27686_8_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram388_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031))).map Grid.toRows)
private def box27686_8_gram389_run0 : Option (Grid 12) := box27686_8_gram389_run0Rows.map Grid.ofRows
private theorem box27686_8_gram389_run0_eq : (box27686_8_gram388_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031)) = box27686_8_gram389_run0 := by decide +kernel

private theorem box27686_8_gram389_run : box27686_8_gram388_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031) = box27686_8_gram389_run0 :=
  box27686_8_gram389_run0_eq

def box27686_8_gram389 : Tree 12 := .close 9 0x987387a19870974087a380a3a073a3717031
private theorem box27686_8_gram389_checked : box27686_8_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram388_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram389_run (by decide +kernel)

private def box27686_8_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram388_right.bind (run row27686Orientation.signs 10 0x987387a1987187a097409173a073807387317031))).map Grid.toRows)
private def box27686_8_gram390_run0 : Option (Grid 12) := box27686_8_gram390_run0Rows.map Grid.ofRows
private theorem box27686_8_gram390_run0_eq : (box27686_8_gram388_right.bind (run row27686Orientation.signs 10 0x987387a1987187a097409173a073807387317031)) = box27686_8_gram390_run0 := by decide +kernel

private theorem box27686_8_gram390_run : box27686_8_gram388_right.bind (run row27686Orientation.signs 10 0x987387a1987187a097409173a073807387317031) = box27686_8_gram390_run0 :=
  box27686_8_gram390_run0_eq

def box27686_8_gram390 : Tree 12 := .close 10 0x987387a1987187a097409173a073807387317031
private theorem box27686_8_gram390_checked : box27686_8_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram388_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram390_run (by decide +kernel)

def box27686_8_gram388 : Tree 12 := .split 6 0x87a3a341435154a1a4714371 3 7 (48810529857805) box27686_8_gram389 box27686_8_gram390
private theorem box27686_8_gram388_checked : box27686_8_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram386_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram388_run box27686_8_gram388_left_eq box27686_8_gram388_right_eq box27686_8_gram389_checked box27686_8_gram390_checked

def box27686_8_gram386 : Tree 12 := .split 5 0xa051a341507375a1a941 1 7 (-133884649530103) box27686_8_gram387 box27686_8_gram388
private theorem box27686_8_gram386_checked : box27686_8_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram382_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram386_run box27686_8_gram386_left_eq box27686_8_gram386_right_eq box27686_8_gram387_checked box27686_8_gram388_checked

def box27686_8_gram382 : Tree 12 := .split 3 0x321021737031 1 10 (88234466724835) box27686_8_gram383 box27686_8_gram386
private theorem box27686_8_gram382_checked : box27686_8_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram382_run box27686_8_gram382_left_eq box27686_8_gram382_right_eq box27686_8_gram383_checked box27686_8_gram386_checked

def box27686_8_gram374 : Tree 12 := .split 2 0xa4719741 3 7 (36761313329966) box27686_8_gram375 box27686_8_gram382
private theorem box27686_8_gram374_checked : box27686_8_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram372_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram374_run box27686_8_gram374_left_eq box27686_8_gram374_right_eq box27686_8_gram375_checked box27686_8_gram382_checked

def box27686_8_gram372 : Tree 12 := .split 0 0x0 1 7 (-156091656736394) box27686_8_gram373 box27686_8_gram374
private theorem box27686_8_gram372_checked : box27686_8_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram348_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram372_run box27686_8_gram372_left_eq box27686_8_gram372_right_eq box27686_8_gram373_checked box27686_8_gram374_checked

def box27686_8_gram348 : Tree 12 := .split 1 0x9173 1 10 (64791291125860) box27686_8_gram349 box27686_8_gram372
private theorem box27686_8_gram348_checked : box27686_8_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram347_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram348_run box27686_8_gram348_left_eq box27686_8_gram348_right_eq box27686_8_gram349_checked box27686_8_gram372_checked

private def box27686_8_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram347_right.bind (run row27686Orientation.signs 32 0x321082738073437270324371a271427197418731923170317321713242312130321021303210a27391734371732150217130213032107031923082302130321021733271))).map Grid.toRows)
private def box27686_8_gram391_run0 : Option (Grid 12) := box27686_8_gram391_run0Rows.map Grid.ofRows
private theorem box27686_8_gram391_run0_eq : (box27686_8_gram347_right.bind (run row27686Orientation.signs 32 0x321082738073437270324371a271427197418731923170317321713242312130321021303210a27391734371732150217130213032107031923082302130321021733271)) = box27686_8_gram391_run0 := by decide +kernel

private def box27686_8_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram391_run0.bind (run row27686Orientation.signs 2 0x32108273))).map Grid.toRows)
private def box27686_8_gram391_run32 : Option (Grid 12) := box27686_8_gram391_run32Rows.map Grid.ofRows
private theorem box27686_8_gram391_run32_eq : (box27686_8_gram391_run0.bind (run row27686Orientation.signs 2 0x32108273)) = box27686_8_gram391_run32 := by decide +kernel

private theorem box27686_8_gram391_run : box27686_8_gram347_right.bind (run row27686Orientation.signs 34 0x321082738073437270324371a271427197418731923170317321713242312130321021303210a27391734371732150217130213032107031923082302130321021733271) = box27686_8_gram391_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x321082738073437270324371a271427197418731923170317321713242312130321021303210a27391734371732150217130213032107031923082302130321021733271 box27686_8_gram391_run0_eq (box27686_8_gram391_run32_eq)

private def box27686_8_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram391_run32 0 0 1 10 (64791291125860) false).map Grid.toRows)
private def box27686_8_gram391_left : Option (Grid 12) := box27686_8_gram391_leftRows.map Grid.ofRows
private theorem box27686_8_gram391_left_eq : splitChild? row27686Orientation.signs box27686_8_gram391_run32 0 0 1 10 (64791291125860) false = box27686_8_gram391_left := by decide +kernel

private def box27686_8_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram391_run32 0 0 1 10 (64791291125860) true).map Grid.toRows)
private def box27686_8_gram391_right : Option (Grid 12) := box27686_8_gram391_rightRows.map Grid.ofRows
private theorem box27686_8_gram391_right_eq : splitChild? row27686Orientation.signs box27686_8_gram391_run32 0 0 1 10 (64791291125860) true = box27686_8_gram391_right := by decide +kernel

private def box27686_8_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram391_left.bind (run row27686Orientation.signs 6 0x9174978387a2983282a1a281))).map Grid.toRows)
private def box27686_8_gram392_run0 : Option (Grid 12) := box27686_8_gram392_run0Rows.map Grid.ofRows
private theorem box27686_8_gram392_run0_eq : (box27686_8_gram391_left.bind (run row27686Orientation.signs 6 0x9174978387a2983282a1a281)) = box27686_8_gram392_run0 := by decide +kernel

private theorem box27686_8_gram392_run : box27686_8_gram391_left.bind (run row27686Orientation.signs 6 0x9174978387a2983282a1a281) = box27686_8_gram392_run0 :=
  box27686_8_gram392_run0_eq

def box27686_8_gram392 : Tree 12 := .close 6 0x9174978387a2983282a1a281
private theorem box27686_8_gram392_checked : box27686_8_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram392_run (by decide +kernel)

private def box27686_8_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram391_right.bind (run row27686Orientation.signs 31 0xa980a94040a990a840a8a09884a7a9839873807398a087a0a49084909870a9408493a983a0738073a32187a098709740a073a471a271a051a9414031a321))).map Grid.toRows)
private def box27686_8_gram393_run0 : Option (Grid 12) := box27686_8_gram393_run0Rows.map Grid.ofRows
private theorem box27686_8_gram393_run0_eq : (box27686_8_gram391_right.bind (run row27686Orientation.signs 31 0xa980a94040a990a840a8a09884a7a9839873807398a087a0a49084909870a9408493a983a0738073a32187a098709740a073a471a271a051a9414031a321)) = box27686_8_gram393_run0 := by decide +kernel

private theorem box27686_8_gram393_run : box27686_8_gram391_right.bind (run row27686Orientation.signs 31 0xa980a94040a990a840a8a09884a7a9839873807398a087a0a49084909870a9408493a983a0738073a32187a098709740a073a471a271a051a9414031a321) = box27686_8_gram393_run0 :=
  box27686_8_gram393_run0_eq

def box27686_8_gram393 : Tree 12 := .close 31 0xa980a94040a990a840a8a09884a7a9839873807398a087a0a49084909870a9408493a983a0738073a32187a098709740a073a471a271a051a9414031a321
private theorem box27686_8_gram393_checked : box27686_8_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram391_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram393_run (by decide +kernel)

def box27686_8_gram391 : Tree 12 := .split 34 0x321082738073437270324371a271427197418731923170317321713242312130321021303210a27391734371732150217130213032107031923082302130321021733271 1 10 (64791291125860) box27686_8_gram392 box27686_8_gram393
private theorem box27686_8_gram391_checked : box27686_8_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram347_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram391_run box27686_8_gram391_left_eq box27686_8_gram391_right_eq box27686_8_gram392_checked box27686_8_gram393_checked

def box27686_8_gram347 : Tree 12 := .split 0 0x0 3 7 (60859746385644) box27686_8_gram348 box27686_8_gram391
theorem box27686_8_gram347_checked : box27686_8_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram346_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram347_run box27686_8_gram347_left_eq box27686_8_gram347_right_eq box27686_8_gram348_checked box27686_8_gram391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
