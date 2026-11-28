module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram369_run : box27686_9_gram368_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram368_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram368_left

private def box27686_9_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram368_left 0 0 3 7 (61209304010476) false).map Grid.toRows)
private def box27686_9_gram369_left : Option (Grid 12) := box27686_9_gram369_leftRows.map Grid.ofRows
private theorem box27686_9_gram369_left_eq : splitChild? row27686Orientation.signs box27686_9_gram368_left 0 0 3 7 (61209304010476) false = box27686_9_gram369_left := by decide +kernel

private def box27686_9_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram368_left 0 0 3 7 (61209304010476) true).map Grid.toRows)
private def box27686_9_gram369_right : Option (Grid 12) := box27686_9_gram369_rightRows.map Grid.ofRows
private theorem box27686_9_gram369_right_eq : splitChild? row27686Orientation.signs box27686_9_gram368_left 0 0 3 7 (61209304010476) true = box27686_9_gram369_right := by decide +kernel

private def box27686_9_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram369_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_9_gram370_run0 : Option (Grid 12) := box27686_9_gram370_run0Rows.map Grid.ofRows
private theorem box27686_9_gram370_run0_eq : (box27686_9_gram369_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_9_gram370_run0 := by decide +kernel

private theorem box27686_9_gram370_run : box27686_9_gram369_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_9_gram370_run0 :=
  box27686_9_gram370_run0_eq

private def box27686_9_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram370_run0 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram370_left : Option (Grid 12) := box27686_9_gram370_leftRows.map Grid.ofRows
private theorem box27686_9_gram370_left_eq : splitChild? row27686Orientation.signs box27686_9_gram370_run0 0 0 1 10 (65241769148657) false = box27686_9_gram370_left := by decide +kernel

private def box27686_9_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram370_run0 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram370_right : Option (Grid 12) := box27686_9_gram370_rightRows.map Grid.ofRows
private theorem box27686_9_gram370_right_eq : splitChild? row27686Orientation.signs box27686_9_gram370_run0 0 0 1 10 (65241769148657) true = box27686_9_gram370_right := by decide +kernel

private theorem box27686_9_gram371_run : box27686_9_gram370_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram370_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram370_left

private def box27686_9_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram370_left 0 0 1 7 (-155722442809718) false).map Grid.toRows)
private def box27686_9_gram371_left : Option (Grid 12) := box27686_9_gram371_leftRows.map Grid.ofRows
private theorem box27686_9_gram371_left_eq : splitChild? row27686Orientation.signs box27686_9_gram370_left 0 0 1 7 (-155722442809718) false = box27686_9_gram371_left := by decide +kernel

private def box27686_9_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram370_left 0 0 1 7 (-155722442809718) true).map Grid.toRows)
private def box27686_9_gram371_right : Option (Grid 12) := box27686_9_gram371_rightRows.map Grid.ofRows
private theorem box27686_9_gram371_right_eq : splitChild? row27686Orientation.signs box27686_9_gram370_left 0 0 1 7 (-155722442809718) true = box27686_9_gram371_right := by decide +kernel

private def box27686_9_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram371_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_9_gram372_run0 : Option (Grid 12) := box27686_9_gram372_run0Rows.map Grid.ofRows
private theorem box27686_9_gram372_run0_eq : (box27686_9_gram371_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_9_gram372_run0 := by decide +kernel

private theorem box27686_9_gram372_run : box27686_9_gram371_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_9_gram372_run0 :=
  box27686_9_gram372_run0_eq

def box27686_9_gram372 : Tree 12 := .close 2 0x31203271
private theorem box27686_9_gram372_checked : box27686_9_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram371_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram372_run (by decide +kernel)

private def box27686_9_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram371_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_9_gram373_run0 : Option (Grid 12) := box27686_9_gram373_run0Rows.map Grid.ofRows
private theorem box27686_9_gram373_run0_eq : (box27686_9_gram371_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_9_gram373_run0 := by decide +kernel

private theorem box27686_9_gram373_run : box27686_9_gram371_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_9_gram373_run0 :=
  box27686_9_gram373_run0_eq

private def box27686_9_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram373_run0 0 0 3 7 (37138344233359) false).map Grid.toRows)
private def box27686_9_gram373_left : Option (Grid 12) := box27686_9_gram373_leftRows.map Grid.ofRows
private theorem box27686_9_gram373_left_eq : splitChild? row27686Orientation.signs box27686_9_gram373_run0 0 0 3 7 (37138344233359) false = box27686_9_gram373_left := by decide +kernel

private def box27686_9_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram373_run0 0 0 3 7 (37138344233359) true).map Grid.toRows)
private def box27686_9_gram373_right : Option (Grid 12) := box27686_9_gram373_rightRows.map Grid.ofRows
private theorem box27686_9_gram373_right_eq : splitChild? row27686Orientation.signs box27686_9_gram373_run0 0 0 3 7 (37138344233359) true = box27686_9_gram373_right := by decide +kernel

private theorem box27686_9_gram374_run : box27686_9_gram373_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram373_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram373_left

private def box27686_9_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram373_left 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram374_left : Option (Grid 12) := box27686_9_gram374_leftRows.map Grid.ofRows
private theorem box27686_9_gram374_left_eq : splitChild? row27686Orientation.signs box27686_9_gram373_left 0 0 1 10 (41842886894570) false = box27686_9_gram374_left := by decide +kernel

private def box27686_9_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram373_left 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram374_right : Option (Grid 12) := box27686_9_gram374_rightRows.map Grid.ofRows
private theorem box27686_9_gram374_right_eq : splitChild? row27686Orientation.signs box27686_9_gram373_left 0 0 1 10 (41842886894570) true = box27686_9_gram374_right := by decide +kernel

private def box27686_9_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram374_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471))).map Grid.toRows)
private def box27686_9_gram375_run0 : Option (Grid 12) := box27686_9_gram375_run0Rows.map Grid.ofRows
private theorem box27686_9_gram375_run0_eq : (box27686_9_gram374_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471)) = box27686_9_gram375_run0 := by decide +kernel

private theorem box27686_9_gram375_run : box27686_9_gram374_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471) = box27686_9_gram375_run0 :=
  box27686_9_gram375_run0_eq

private def box27686_9_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram375_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram375_left : Option (Grid 12) := box27686_9_gram375_leftRows.map Grid.ofRows
private theorem box27686_9_gram375_left_eq : splitChild? row27686Orientation.signs box27686_9_gram375_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram375_left := by decide +kernel

private def box27686_9_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram375_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram375_right : Option (Grid 12) := box27686_9_gram375_rightRows.map Grid.ofRows
private theorem box27686_9_gram375_right_eq : splitChild? row27686Orientation.signs box27686_9_gram375_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram375_right := by decide +kernel

private def box27686_9_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram375_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031))).map Grid.toRows)
private def box27686_9_gram376_run0 : Option (Grid 12) := box27686_9_gram376_run0Rows.map Grid.ofRows
private theorem box27686_9_gram376_run0_eq : (box27686_9_gram375_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031)) = box27686_9_gram376_run0 := by decide +kernel

private theorem box27686_9_gram376_run : box27686_9_gram375_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031) = box27686_9_gram376_run0 :=
  box27686_9_gram376_run0_eq

def box27686_9_gram376 : Tree 12 := .close 11 0x987387a198718741974084a184a59174a47154717031
private theorem box27686_9_gram376_checked : box27686_9_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram376_run (by decide +kernel)

private theorem box27686_9_gram377_run : box27686_9_gram375_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram375_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram375_right

private def box27686_9_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram375_right 0 0 3 7 (25102864344801) false).map Grid.toRows)
private def box27686_9_gram377_left : Option (Grid 12) := box27686_9_gram377_leftRows.map Grid.ofRows
private theorem box27686_9_gram377_left_eq : splitChild? row27686Orientation.signs box27686_9_gram375_right 0 0 3 7 (25102864344801) false = box27686_9_gram377_left := by decide +kernel

private def box27686_9_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram375_right 0 0 3 7 (25102864344801) true).map Grid.toRows)
private def box27686_9_gram377_right : Option (Grid 12) := box27686_9_gram377_rightRows.map Grid.ofRows
private theorem box27686_9_gram377_right_eq : splitChild? row27686Orientation.signs box27686_9_gram375_right 0 0 3 7 (25102864344801) true = box27686_9_gram377_right := by decide +kernel

private def box27686_9_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram377_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3419740437143707031))).map Grid.toRows)
private def box27686_9_gram378_run0 : Option (Grid 12) := box27686_9_gram378_run0Rows.map Grid.ofRows
private theorem box27686_9_gram378_run0_eq : (box27686_9_gram377_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3419740437143707031)) = box27686_9_gram378_run0 := by decide +kernel

private theorem box27686_9_gram378_run : box27686_9_gram377_left.bind (run row27686Orientation.signs 9 0x987387a1987187a3a3419740437143707031) = box27686_9_gram378_run0 :=
  box27686_9_gram378_run0_eq

def box27686_9_gram378 : Tree 12 := .close 9 0x987387a1987187a3a3419740437143707031
private theorem box27686_9_gram378_checked : box27686_9_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram377_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram378_run (by decide +kernel)

private def box27686_9_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram377_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_9_gram379_run0 : Option (Grid 12) := box27686_9_gram379_run0Rows.map Grid.ofRows
private theorem box27686_9_gram379_run0_eq : (box27686_9_gram377_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_9_gram379_run0 := by decide +kernel

private theorem box27686_9_gram379_run : box27686_9_gram377_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_9_gram379_run0 :=
  box27686_9_gram379_run0_eq

def box27686_9_gram379 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_9_gram379_checked : box27686_9_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram377_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram379_run (by decide +kernel)

def box27686_9_gram377 : Tree 12 := .split 0 0x0 3 7 (25102864344801) box27686_9_gram378 box27686_9_gram379
private theorem box27686_9_gram377_checked : box27686_9_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram375_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram377_run box27686_9_gram377_left_eq box27686_9_gram377_right_eq box27686_9_gram378_checked box27686_9_gram379_checked

def box27686_9_gram375 : Tree 12 := .split 4 0xa34185a154a1a471 1 7 (-133880988233275) box27686_9_gram376 box27686_9_gram377
private theorem box27686_9_gram375_checked : box27686_9_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram374_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram375_run box27686_9_gram375_left_eq box27686_9_gram375_right_eq box27686_9_gram376_checked box27686_9_gram377_checked

private def box27686_9_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram374_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_9_gram380_run0 : Option (Grid 12) := box27686_9_gram380_run0Rows.map Grid.ofRows
private theorem box27686_9_gram380_run0_eq : (box27686_9_gram374_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_9_gram380_run0 := by decide +kernel

private theorem box27686_9_gram380_run : box27686_9_gram374_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_9_gram380_run0 :=
  box27686_9_gram380_run0_eq

private def box27686_9_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram380_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram380_left : Option (Grid 12) := box27686_9_gram380_leftRows.map Grid.ofRows
private theorem box27686_9_gram380_left_eq : splitChild? row27686Orientation.signs box27686_9_gram380_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram380_left := by decide +kernel

private def box27686_9_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram380_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram380_right : Option (Grid 12) := box27686_9_gram380_rightRows.map Grid.ofRows
private theorem box27686_9_gram380_right_eq : splitChild? row27686Orientation.signs box27686_9_gram380_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram380_right := by decide +kernel

private def box27686_9_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram380_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031))).map Grid.toRows)
private def box27686_9_gram381_run0 : Option (Grid 12) := box27686_9_gram381_run0Rows.map Grid.ofRows
private theorem box27686_9_gram381_run0_eq : (box27686_9_gram380_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031)) = box27686_9_gram381_run0 := by decide +kernel

private theorem box27686_9_gram381_run : box27686_9_gram380_left.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414370a4717031) = box27686_9_gram381_run0 :=
  box27686_9_gram381_run0_eq

def box27686_9_gram381 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414370a4717031
private theorem box27686_9_gram381_checked : box27686_9_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram380_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram381_run (by decide +kernel)

private def box27686_9_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram380_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a341403191734371437097407031))).map Grid.toRows)
private def box27686_9_gram382_run0 : Option (Grid 12) := box27686_9_gram382_run0Rows.map Grid.ofRows
private theorem box27686_9_gram382_run0_eq : (box27686_9_gram380_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a341403191734371437097407031)) = box27686_9_gram382_run0 := by decide +kernel

private theorem box27686_9_gram382_run : box27686_9_gram380_right.bind (run row27686Orientation.signs 12 0x987387a19871974087a3a341403191734371437097407031) = box27686_9_gram382_run0 :=
  box27686_9_gram382_run0_eq

def box27686_9_gram382 : Tree 12 := .close 12 0x987387a19871974087a3a341403191734371437097407031
private theorem box27686_9_gram382_checked : box27686_9_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram380_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram382_run (by decide +kernel)

def box27686_9_gram380 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133880988233275) box27686_9_gram381 box27686_9_gram382
private theorem box27686_9_gram380_checked : box27686_9_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram380_run box27686_9_gram380_left_eq box27686_9_gram380_right_eq box27686_9_gram381_checked box27686_9_gram382_checked

def box27686_9_gram374 : Tree 12 := .split 0 0x0 1 10 (41842886894570) box27686_9_gram375 box27686_9_gram380
private theorem box27686_9_gram374_checked : box27686_9_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram373_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram374_run box27686_9_gram374_left_eq box27686_9_gram374_right_eq box27686_9_gram375_checked box27686_9_gram380_checked

private def box27686_9_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram373_right.bind (run row27686Orientation.signs 8 0x32102130321092302130321021303271))).map Grid.toRows)
private def box27686_9_gram383_run0 : Option (Grid 12) := box27686_9_gram383_run0Rows.map Grid.ofRows
private theorem box27686_9_gram383_run0_eq : (box27686_9_gram373_right.bind (run row27686Orientation.signs 8 0x32102130321092302130321021303271)) = box27686_9_gram383_run0 := by decide +kernel

private theorem box27686_9_gram383_run : box27686_9_gram373_right.bind (run row27686Orientation.signs 8 0x32102130321092302130321021303271) = box27686_9_gram383_run0 :=
  box27686_9_gram383_run0_eq

private def box27686_9_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram383_run0 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram383_left : Option (Grid 12) := box27686_9_gram383_leftRows.map Grid.ofRows
private theorem box27686_9_gram383_left_eq : splitChild? row27686Orientation.signs box27686_9_gram383_run0 0 0 1 10 (41842886894570) false = box27686_9_gram383_left := by decide +kernel

private def box27686_9_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram383_run0 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram383_right : Option (Grid 12) := box27686_9_gram383_rightRows.map Grid.ofRows
private theorem box27686_9_gram383_right_eq : splitChild? row27686Orientation.signs box27686_9_gram383_run0 0 0 1 10 (41842886894570) true = box27686_9_gram383_right := by decide +kernel

private def box27686_9_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram383_left.bind (run row27686Orientation.signs 3 0x85a154a1a251))).map Grid.toRows)
private def box27686_9_gram384_run0 : Option (Grid 12) := box27686_9_gram384_run0Rows.map Grid.ofRows
private theorem box27686_9_gram384_run0_eq : (box27686_9_gram383_left.bind (run row27686Orientation.signs 3 0x85a154a1a251)) = box27686_9_gram384_run0 := by decide +kernel

private theorem box27686_9_gram384_run : box27686_9_gram383_left.bind (run row27686Orientation.signs 3 0x85a154a1a251) = box27686_9_gram384_run0 :=
  box27686_9_gram384_run0_eq

private def box27686_9_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram384_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram384_left : Option (Grid 12) := box27686_9_gram384_leftRows.map Grid.ofRows
private theorem box27686_9_gram384_left_eq : splitChild? row27686Orientation.signs box27686_9_gram384_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram384_left := by decide +kernel

private def box27686_9_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram384_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram384_right : Option (Grid 12) := box27686_9_gram384_rightRows.map Grid.ofRows
private theorem box27686_9_gram384_right_eq : splitChild? row27686Orientation.signs box27686_9_gram384_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram384_right := by decide +kernel

private def box27686_9_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram384_left.bind (run row27686Orientation.signs 8 0x321021a882a782732173a27132718731))).map Grid.toRows)
private def box27686_9_gram385_run0 : Option (Grid 12) := box27686_9_gram385_run0Rows.map Grid.ofRows
private theorem box27686_9_gram385_run0_eq : (box27686_9_gram384_left.bind (run row27686Orientation.signs 8 0x321021a882a782732173a27132718731)) = box27686_9_gram385_run0 := by decide +kernel

private theorem box27686_9_gram385_run : box27686_9_gram384_left.bind (run row27686Orientation.signs 8 0x321021a882a782732173a27132718731) = box27686_9_gram385_run0 :=
  box27686_9_gram385_run0_eq

def box27686_9_gram385 : Tree 12 := .close 8 0x321021a882a782732173a27132718731
private theorem box27686_9_gram385_checked : box27686_9_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram384_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram385_run (by decide +kernel)

private def box27686_9_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram384_right.bind (run row27686Orientation.signs 4 0xa47154714371a271))).map Grid.toRows)
private def box27686_9_gram386_run0 : Option (Grid 12) := box27686_9_gram386_run0Rows.map Grid.ofRows
private theorem box27686_9_gram386_run0_eq : (box27686_9_gram384_right.bind (run row27686Orientation.signs 4 0xa47154714371a271)) = box27686_9_gram386_run0 := by decide +kernel

private theorem box27686_9_gram386_run : box27686_9_gram384_right.bind (run row27686Orientation.signs 4 0xa47154714371a271) = box27686_9_gram386_run0 :=
  box27686_9_gram386_run0_eq

private def box27686_9_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram386_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram386_left : Option (Grid 12) := box27686_9_gram386_leftRows.map Grid.ofRows
private theorem box27686_9_gram386_left_eq : splitChild? row27686Orientation.signs box27686_9_gram386_run0 0 0 3 7 (49173824121917) false = box27686_9_gram386_left := by decide +kernel

private def box27686_9_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram386_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram386_right : Option (Grid 12) := box27686_9_gram386_rightRows.map Grid.ofRows
private theorem box27686_9_gram386_right_eq : splitChild? row27686Orientation.signs box27686_9_gram386_run0 0 0 3 7 (49173824121917) true = box27686_9_gram386_right := by decide +kernel

private def box27686_9_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram386_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031))).map Grid.toRows)
private def box27686_9_gram387_run0 : Option (Grid 12) := box27686_9_gram387_run0Rows.map Grid.ofRows
private theorem box27686_9_gram387_run0_eq : (box27686_9_gram386_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031)) = box27686_9_gram387_run0 := by decide +kernel

private theorem box27686_9_gram387_run : box27686_9_gram386_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031) = box27686_9_gram387_run0 :=
  box27686_9_gram387_run0_eq

def box27686_9_gram387 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3417031
private theorem box27686_9_gram387_checked : box27686_9_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram386_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram387_run (by decide +kernel)

private def box27686_9_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram386_right.bind (run row27686Orientation.signs 26 0x70a8a09880a7a094a983a083a07380739852873282a152a1a281a371a251a94195419231a321213082a782739173327187317031))).map Grid.toRows)
private def box27686_9_gram388_run0 : Option (Grid 12) := box27686_9_gram388_run0Rows.map Grid.ofRows
private theorem box27686_9_gram388_run0_eq : (box27686_9_gram386_right.bind (run row27686Orientation.signs 26 0x70a8a09880a7a094a983a083a07380739852873282a152a1a281a371a251a94195419231a321213082a782739173327187317031)) = box27686_9_gram388_run0 := by decide +kernel

private theorem box27686_9_gram388_run : box27686_9_gram386_right.bind (run row27686Orientation.signs 26 0x70a8a09880a7a094a983a083a07380739852873282a152a1a281a371a251a94195419231a321213082a782739173327187317031) = box27686_9_gram388_run0 :=
  box27686_9_gram388_run0_eq

def box27686_9_gram388 : Tree 12 := .close 26 0x70a8a09880a7a094a983a083a07380739852873282a152a1a281a371a251a94195419231a321213082a782739173327187317031
private theorem box27686_9_gram388_checked : box27686_9_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram386_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram388_run (by decide +kernel)

def box27686_9_gram386 : Tree 12 := .split 4 0xa47154714371a271 3 7 (49173824121917) box27686_9_gram387 box27686_9_gram388
private theorem box27686_9_gram386_checked : box27686_9_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram384_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram386_run box27686_9_gram386_left_eq box27686_9_gram386_right_eq box27686_9_gram387_checked box27686_9_gram388_checked

def box27686_9_gram384 : Tree 12 := .split 3 0x85a154a1a251 1 7 (-133880988233275) box27686_9_gram385 box27686_9_gram386
private theorem box27686_9_gram384_checked : box27686_9_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram383_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram384_run box27686_9_gram384_left_eq box27686_9_gram384_right_eq box27686_9_gram385_checked box27686_9_gram386_checked

private theorem box27686_9_gram389_run : box27686_9_gram383_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram383_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram383_right

private def box27686_9_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram383_right 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram389_left : Option (Grid 12) := box27686_9_gram389_leftRows.map Grid.ofRows
private theorem box27686_9_gram389_left_eq : splitChild? row27686Orientation.signs box27686_9_gram383_right 0 0 1 7 (-133880988233275) false = box27686_9_gram389_left := by decide +kernel

private def box27686_9_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram383_right 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram389_right : Option (Grid 12) := box27686_9_gram389_rightRows.map Grid.ofRows
private theorem box27686_9_gram389_right_eq : splitChild? row27686Orientation.signs box27686_9_gram383_right 0 0 1 7 (-133880988233275) true = box27686_9_gram389_right := by decide +kernel

private def box27686_9_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram389_left.bind (run row27686Orientation.signs 21 0xa983a372a281a941a3419870437097402130321082a791748273917321738073a471a271327187317031))).map Grid.toRows)
private def box27686_9_gram390_run0 : Option (Grid 12) := box27686_9_gram390_run0Rows.map Grid.ofRows
private theorem box27686_9_gram390_run0_eq : (box27686_9_gram389_left.bind (run row27686Orientation.signs 21 0xa983a372a281a941a3419870437097402130321082a791748273917321738073a471a271327187317031)) = box27686_9_gram390_run0 := by decide +kernel

private theorem box27686_9_gram390_run : box27686_9_gram389_left.bind (run row27686Orientation.signs 21 0xa983a372a281a941a3419870437097402130321082a791748273917321738073a471a271327187317031) = box27686_9_gram390_run0 :=
  box27686_9_gram390_run0_eq

def box27686_9_gram390 : Tree 12 := .close 21 0xa983a372a281a941a3419870437097402130321082a791748273917321738073a471a271327187317031
private theorem box27686_9_gram390_checked : box27686_9_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram389_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram390_run (by decide +kernel)

private def box27686_9_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram389_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471))).map Grid.toRows)
private def box27686_9_gram391_run0 : Option (Grid 12) := box27686_9_gram391_run0Rows.map Grid.ofRows
private theorem box27686_9_gram391_run0_eq : (box27686_9_gram389_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471)) = box27686_9_gram391_run0 := by decide +kernel

private theorem box27686_9_gram391_run : box27686_9_gram389_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471) = box27686_9_gram391_run0 :=
  box27686_9_gram391_run0_eq

private def box27686_9_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram391_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram391_left : Option (Grid 12) := box27686_9_gram391_leftRows.map Grid.ofRows
private theorem box27686_9_gram391_left_eq : splitChild? row27686Orientation.signs box27686_9_gram391_run0 0 0 3 7 (49173824121917) false = box27686_9_gram391_left := by decide +kernel

private def box27686_9_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram391_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram391_right : Option (Grid 12) := box27686_9_gram391_rightRows.map Grid.ofRows
private theorem box27686_9_gram391_right_eq : splitChild? row27686Orientation.signs box27686_9_gram391_run0 0 0 3 7 (49173824121917) true = box27686_9_gram391_right := by decide +kernel

private def box27686_9_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram391_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_9_gram392_run0 : Option (Grid 12) := box27686_9_gram392_run0Rows.map Grid.ofRows
private theorem box27686_9_gram392_run0_eq : (box27686_9_gram391_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_9_gram392_run0 := by decide +kernel

private theorem box27686_9_gram392_run : box27686_9_gram391_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_9_gram392_run0 :=
  box27686_9_gram392_run0_eq

def box27686_9_gram392 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_9_gram392_checked : box27686_9_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram392_run (by decide +kernel)

private def box27686_9_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram391_right.bind (run row27686Orientation.signs 28 0xa84184a084909870974084a58493857380739832873282a1a2719231213032108273213087a3a083a2739173a073a3714371327187317031))).map Grid.toRows)
private def box27686_9_gram393_run0 : Option (Grid 12) := box27686_9_gram393_run0Rows.map Grid.ofRows
private theorem box27686_9_gram393_run0_eq : (box27686_9_gram391_right.bind (run row27686Orientation.signs 28 0xa84184a084909870974084a58493857380739832873282a1a2719231213032108273213087a3a083a2739173a073a3714371327187317031)) = box27686_9_gram393_run0 := by decide +kernel

private theorem box27686_9_gram393_run : box27686_9_gram391_right.bind (run row27686Orientation.signs 28 0xa84184a084909870974084a58493857380739832873282a1a2719231213032108273213087a3a083a2739173a073a3714371327187317031) = box27686_9_gram393_run0 :=
  box27686_9_gram393_run0_eq

def box27686_9_gram393 : Tree 12 := .close 28 0xa84184a084909870974084a58493857380739832873282a1a2719231213032108273213087a3a083a2739173a073a3714371327187317031
private theorem box27686_9_gram393_checked : box27686_9_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram391_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram393_run (by decide +kernel)

def box27686_9_gram391 : Tree 12 := .split 5 0xa341435175a154a1a471 3 7 (49173824121917) box27686_9_gram392 box27686_9_gram393
private theorem box27686_9_gram391_checked : box27686_9_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram389_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram391_run box27686_9_gram391_left_eq box27686_9_gram391_right_eq box27686_9_gram392_checked box27686_9_gram393_checked

def box27686_9_gram389 : Tree 12 := .split 0 0x0 1 7 (-133880988233275) box27686_9_gram390 box27686_9_gram391
private theorem box27686_9_gram389_checked : box27686_9_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram383_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram389_run box27686_9_gram389_left_eq box27686_9_gram389_right_eq box27686_9_gram390_checked box27686_9_gram391_checked

def box27686_9_gram383 : Tree 12 := .split 8 0x32102130321092302130321021303271 1 10 (41842886894570) box27686_9_gram384 box27686_9_gram389
private theorem box27686_9_gram383_checked : box27686_9_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram373_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram383_run box27686_9_gram383_left_eq box27686_9_gram383_right_eq box27686_9_gram384_checked box27686_9_gram389_checked

def box27686_9_gram373 : Tree 12 := .split 1 0x9741 3 7 (37138344233359) box27686_9_gram374 box27686_9_gram383
private theorem box27686_9_gram373_checked : box27686_9_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram373_run box27686_9_gram373_left_eq box27686_9_gram373_right_eq box27686_9_gram374_checked box27686_9_gram383_checked

def box27686_9_gram371 : Tree 12 := .split 0 0x0 1 7 (-155722442809718) box27686_9_gram372 box27686_9_gram373
private theorem box27686_9_gram371_checked : box27686_9_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram371_run box27686_9_gram371_left_eq box27686_9_gram371_right_eq box27686_9_gram372_checked box27686_9_gram373_checked

private theorem box27686_9_gram394_run : box27686_9_gram370_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram370_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram370_right

private def box27686_9_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram370_right 0 0 1 7 (-155722442809718) false).map Grid.toRows)
private def box27686_9_gram394_left : Option (Grid 12) := box27686_9_gram394_leftRows.map Grid.ofRows
private theorem box27686_9_gram394_left_eq : splitChild? row27686Orientation.signs box27686_9_gram370_right 0 0 1 7 (-155722442809718) false = box27686_9_gram394_left := by decide +kernel

private def box27686_9_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram370_right 0 0 1 7 (-155722442809718) true).map Grid.toRows)
private def box27686_9_gram394_right : Option (Grid 12) := box27686_9_gram394_rightRows.map Grid.ofRows
private theorem box27686_9_gram394_right_eq : splitChild? row27686Orientation.signs box27686_9_gram370_right 0 0 1 7 (-155722442809718) true = box27686_9_gram394_right := by decide +kernel

private def box27686_9_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram394_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_9_gram395_run0 : Option (Grid 12) := box27686_9_gram395_run0Rows.map Grid.ofRows
private theorem box27686_9_gram395_run0_eq : (box27686_9_gram394_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_9_gram395_run0 := by decide +kernel

private theorem box27686_9_gram395_run : box27686_9_gram394_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_9_gram395_run0 :=
  box27686_9_gram395_run0_eq

def box27686_9_gram395 : Tree 12 := .close 2 0x31203271
private theorem box27686_9_gram395_checked : box27686_9_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram394_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram395_run (by decide +kernel)

private def box27686_9_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram394_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_9_gram396_run0 : Option (Grid 12) := box27686_9_gram396_run0Rows.map Grid.ofRows
private theorem box27686_9_gram396_run0_eq : (box27686_9_gram394_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_9_gram396_run0 := by decide +kernel

private theorem box27686_9_gram396_run : box27686_9_gram394_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_9_gram396_run0 :=
  box27686_9_gram396_run0_eq

private def box27686_9_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram396_run0 0 0 3 7 (37138344233359) false).map Grid.toRows)
private def box27686_9_gram396_left : Option (Grid 12) := box27686_9_gram396_leftRows.map Grid.ofRows
private theorem box27686_9_gram396_left_eq : splitChild? row27686Orientation.signs box27686_9_gram396_run0 0 0 3 7 (37138344233359) false = box27686_9_gram396_left := by decide +kernel

private def box27686_9_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram396_run0 0 0 3 7 (37138344233359) true).map Grid.toRows)
private def box27686_9_gram396_right : Option (Grid 12) := box27686_9_gram396_rightRows.map Grid.ofRows
private theorem box27686_9_gram396_right_eq : splitChild? row27686Orientation.signs box27686_9_gram396_run0 0 0 3 7 (37138344233359) true = box27686_9_gram396_right := by decide +kernel

private theorem box27686_9_gram397_run : box27686_9_gram396_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram396_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram396_left

private def box27686_9_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram396_left 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram397_left : Option (Grid 12) := box27686_9_gram397_leftRows.map Grid.ofRows
private theorem box27686_9_gram397_left_eq : splitChild? row27686Orientation.signs box27686_9_gram396_left 0 0 1 10 (88640651402743) false = box27686_9_gram397_left := by decide +kernel

private def box27686_9_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram396_left 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram397_right : Option (Grid 12) := box27686_9_gram397_rightRows.map Grid.ofRows
private theorem box27686_9_gram397_right_eq : splitChild? row27686Orientation.signs box27686_9_gram396_left 0 0 1 10 (88640651402743) true = box27686_9_gram397_right := by decide +kernel

private def box27686_9_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram397_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_9_gram398_run0 : Option (Grid 12) := box27686_9_gram398_run0Rows.map Grid.ofRows
private theorem box27686_9_gram398_run0_eq : (box27686_9_gram397_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_9_gram398_run0 := by decide +kernel

private theorem box27686_9_gram398_run : box27686_9_gram397_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_9_gram398_run0 :=
  box27686_9_gram398_run0_eq

private def box27686_9_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram398_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram398_left : Option (Grid 12) := box27686_9_gram398_leftRows.map Grid.ofRows
private theorem box27686_9_gram398_left_eq : splitChild? row27686Orientation.signs box27686_9_gram398_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram398_left := by decide +kernel

private def box27686_9_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram398_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram398_right : Option (Grid 12) := box27686_9_gram398_rightRows.map Grid.ofRows
private theorem box27686_9_gram398_right_eq : splitChild? row27686Orientation.signs box27686_9_gram398_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram398_right := by decide +kernel

private def box27686_9_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram398_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031))).map Grid.toRows)
private def box27686_9_gram399_run0 : Option (Grid 12) := box27686_9_gram399_run0Rows.map Grid.ofRows
private theorem box27686_9_gram399_run0_eq : (box27686_9_gram398_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031)) = box27686_9_gram399_run0 := by decide +kernel

private theorem box27686_9_gram399_run : box27686_9_gram398_left.bind (run row27686Orientation.signs 10 0x987387a19870974087a3a34143714370a4717031) = box27686_9_gram399_run0 :=
  box27686_9_gram399_run0_eq

def box27686_9_gram399 : Tree 12 := .close 10 0x987387a19870974087a3a34143714370a4717031
private theorem box27686_9_gram399_checked : box27686_9_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram398_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram399_run (by decide +kernel)

private def box27686_9_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram398_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_9_gram400_run0 : Option (Grid 12) := box27686_9_gram400_run0Rows.map Grid.ofRows
private theorem box27686_9_gram400_run0_eq : (box27686_9_gram398_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031)) = box27686_9_gram400_run0 := by decide +kernel

private theorem box27686_9_gram400_run : box27686_9_gram398_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031) = box27686_9_gram400_run0 :=
  box27686_9_gram400_run0_eq

def box27686_9_gram400 : Tree 12 := .close 10 0x987387a19871974087a3a3414031a47143717031
private theorem box27686_9_gram400_checked : box27686_9_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram398_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram400_run (by decide +kernel)

def box27686_9_gram398 : Tree 12 := .split 2 0x435154a1 1 7 (-133880988233275) box27686_9_gram399 box27686_9_gram400
private theorem box27686_9_gram398_checked : box27686_9_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram398_run box27686_9_gram398_left_eq box27686_9_gram398_right_eq box27686_9_gram399_checked box27686_9_gram400_checked

private def box27686_9_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram397_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_9_gram401_run0 : Option (Grid 12) := box27686_9_gram401_run0Rows.map Grid.ofRows
private theorem box27686_9_gram401_run0_eq : (box27686_9_gram397_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_9_gram401_run0 := by decide +kernel

private theorem box27686_9_gram401_run : box27686_9_gram397_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_9_gram401_run0 :=
  box27686_9_gram401_run0_eq

private def box27686_9_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram401_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram401_left : Option (Grid 12) := box27686_9_gram401_leftRows.map Grid.ofRows
private theorem box27686_9_gram401_left_eq : splitChild? row27686Orientation.signs box27686_9_gram401_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram401_left := by decide +kernel

private def box27686_9_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram401_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram401_right : Option (Grid 12) := box27686_9_gram401_rightRows.map Grid.ofRows
private theorem box27686_9_gram401_right_eq : splitChild? row27686Orientation.signs box27686_9_gram401_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram401_right := by decide +kernel

private def box27686_9_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram401_left.bind (run row27686Orientation.signs 25 0xa094a983a073a341a49098709740873080a9a983987090738073a940974087a3a073a051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_9_gram402_run0 : Option (Grid 12) := box27686_9_gram402_run0Rows.map Grid.ofRows
private theorem box27686_9_gram402_run0_eq : (box27686_9_gram401_left.bind (run row27686Orientation.signs 25 0xa094a983a073a341a49098709740873080a9a983987090738073a940974087a3a073a051a3414031507375a1a47143717031)) = box27686_9_gram402_run0 := by decide +kernel

private theorem box27686_9_gram402_run : box27686_9_gram401_left.bind (run row27686Orientation.signs 25 0xa094a983a073a341a49098709740873080a9a983987090738073a940974087a3a073a051a3414031507375a1a47143717031) = box27686_9_gram402_run0 :=
  box27686_9_gram402_run0_eq

def box27686_9_gram402 : Tree 12 := .close 25 0xa094a983a073a341a49098709740873080a9a983987090738073a940974087a3a073a051a3414031507375a1a47143717031
private theorem box27686_9_gram402_checked : box27686_9_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram401_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram402_run (by decide +kernel)

private def box27686_9_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram401_right.bind (run row27686Orientation.signs 21 0xa087a09470948793a9839783807387a19871974087a39173a051a341a0414031507375a1a47143717031))).map Grid.toRows)
private def box27686_9_gram403_run0 : Option (Grid 12) := box27686_9_gram403_run0Rows.map Grid.ofRows
private theorem box27686_9_gram403_run0_eq : (box27686_9_gram401_right.bind (run row27686Orientation.signs 21 0xa087a09470948793a9839783807387a19871974087a39173a051a341a0414031507375a1a47143717031)) = box27686_9_gram403_run0 := by decide +kernel

private theorem box27686_9_gram403_run : box27686_9_gram401_right.bind (run row27686Orientation.signs 21 0xa087a09470948793a9839783807387a19871974087a39173a051a341a0414031507375a1a47143717031) = box27686_9_gram403_run0 :=
  box27686_9_gram403_run0_eq

def box27686_9_gram403 : Tree 12 := .close 21 0xa087a09470948793a9839783807387a19871974087a39173a051a341a0414031507375a1a47143717031
private theorem box27686_9_gram403_checked : box27686_9_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram401_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram403_run (by decide +kernel)

def box27686_9_gram401 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133880988233275) box27686_9_gram402 box27686_9_gram403
private theorem box27686_9_gram401_checked : box27686_9_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram397_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram401_run box27686_9_gram401_left_eq box27686_9_gram401_right_eq box27686_9_gram402_checked box27686_9_gram403_checked

def box27686_9_gram397 : Tree 12 := .split 0 0x0 1 10 (88640651402743) box27686_9_gram398 box27686_9_gram401
private theorem box27686_9_gram397_checked : box27686_9_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram396_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram397_run box27686_9_gram397_left_eq box27686_9_gram397_right_eq box27686_9_gram398_checked box27686_9_gram401_checked

private def box27686_9_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram396_right.bind (run row27686Orientation.signs 3 0x321021737031))).map Grid.toRows)
private def box27686_9_gram404_run0 : Option (Grid 12) := box27686_9_gram404_run0Rows.map Grid.ofRows
private theorem box27686_9_gram404_run0_eq : (box27686_9_gram396_right.bind (run row27686Orientation.signs 3 0x321021737031)) = box27686_9_gram404_run0 := by decide +kernel

private theorem box27686_9_gram404_run : box27686_9_gram396_right.bind (run row27686Orientation.signs 3 0x321021737031) = box27686_9_gram404_run0 :=
  box27686_9_gram404_run0_eq

private def box27686_9_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram404_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram404_left : Option (Grid 12) := box27686_9_gram404_leftRows.map Grid.ofRows
private theorem box27686_9_gram404_left_eq : splitChild? row27686Orientation.signs box27686_9_gram404_run0 0 0 1 10 (88640651402743) false = box27686_9_gram404_left := by decide +kernel

private def box27686_9_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram404_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram404_right : Option (Grid 12) := box27686_9_gram404_rightRows.map Grid.ofRows
private theorem box27686_9_gram404_right_eq : splitChild? row27686Orientation.signs box27686_9_gram404_run0 0 0 1 10 (88640651402743) true = box27686_9_gram404_right := by decide +kernel

private def box27686_9_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram404_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_9_gram405_run0 : Option (Grid 12) := box27686_9_gram405_run0Rows.map Grid.ofRows
private theorem box27686_9_gram405_run0_eq : (box27686_9_gram404_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_9_gram405_run0 := by decide +kernel

private theorem box27686_9_gram405_run : box27686_9_gram404_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_9_gram405_run0 :=
  box27686_9_gram405_run0_eq

private def box27686_9_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram405_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram405_left : Option (Grid 12) := box27686_9_gram405_leftRows.map Grid.ofRows
private theorem box27686_9_gram405_left_eq : splitChild? row27686Orientation.signs box27686_9_gram405_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram405_left := by decide +kernel

private def box27686_9_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram405_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram405_right : Option (Grid 12) := box27686_9_gram405_rightRows.map Grid.ofRows
private theorem box27686_9_gram405_right_eq : splitChild? row27686Orientation.signs box27686_9_gram405_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram405_right := by decide +kernel

private def box27686_9_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram405_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a051a941a341a3219870974021303210a27321738073507375a1a4714371a27132717031))).map Grid.toRows)
private def box27686_9_gram406_run0 : Option (Grid 12) := box27686_9_gram406_run0Rows.map Grid.ofRows
private theorem box27686_9_gram406_run0_eq : (box27686_9_gram405_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a051a941a341a3219870974021303210a27321738073507375a1a4714371a27132717031)) = box27686_9_gram406_run0 := by decide +kernel

private theorem box27686_9_gram406_run : box27686_9_gram405_left.bind (run row27686Orientation.signs 22 0xa094a983a0739073a051a941a341a3219870974021303210a27321738073507375a1a4714371a27132717031) = box27686_9_gram406_run0 :=
  box27686_9_gram406_run0_eq

def box27686_9_gram406 : Tree 12 := .close 22 0xa094a983a0739073a051a941a341a3219870974021303210a27321738073507375a1a4714371a27132717031
private theorem box27686_9_gram406_checked : box27686_9_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram405_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram406_run (by decide +kernel)

private def box27686_9_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram405_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_9_gram407_run0 : Option (Grid 12) := box27686_9_gram407_run0Rows.map Grid.ofRows
private theorem box27686_9_gram407_run0_eq : (box27686_9_gram405_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371)) = box27686_9_gram407_run0 := by decide +kernel

private theorem box27686_9_gram407_run : box27686_9_gram405_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371) = box27686_9_gram407_run0 :=
  box27686_9_gram407_run0_eq

def box27686_9_gram407 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414031a4714371
private theorem box27686_9_gram407_checked : box27686_9_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram405_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram407_run (by decide +kernel)

def box27686_9_gram405 : Tree 12 := .split 4 0xa341435154a1a471 1 7 (-133880988233275) box27686_9_gram406 box27686_9_gram407
private theorem box27686_9_gram405_checked : box27686_9_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram404_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram405_run box27686_9_gram405_left_eq box27686_9_gram405_right_eq box27686_9_gram406_checked box27686_9_gram407_checked

private def box27686_9_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram404_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941))).map Grid.toRows)
private def box27686_9_gram408_run0 : Option (Grid 12) := box27686_9_gram408_run0Rows.map Grid.ofRows
private theorem box27686_9_gram408_run0_eq : (box27686_9_gram404_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941)) = box27686_9_gram408_run0 := by decide +kernel

private theorem box27686_9_gram408_run : box27686_9_gram404_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941) = box27686_9_gram408_run0 :=
  box27686_9_gram408_run0_eq

private def box27686_9_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram408_run0 0 0 1 7 (-133880988233275) false).map Grid.toRows)
private def box27686_9_gram408_left : Option (Grid 12) := box27686_9_gram408_leftRows.map Grid.ofRows
private theorem box27686_9_gram408_left_eq : splitChild? row27686Orientation.signs box27686_9_gram408_run0 0 0 1 7 (-133880988233275) false = box27686_9_gram408_left := by decide +kernel

private def box27686_9_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram408_run0 0 0 1 7 (-133880988233275) true).map Grid.toRows)
private def box27686_9_gram408_right : Option (Grid 12) := box27686_9_gram408_rightRows.map Grid.ofRows
private theorem box27686_9_gram408_right_eq : splitChild? row27686Orientation.signs box27686_9_gram408_run0 0 0 1 7 (-133880988233275) true = box27686_9_gram408_right := by decide +kernel

private def box27686_9_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram408_left.bind (run row27686Orientation.signs 14 0xa9839871a34187a09870a370a94097409173a0738073a47143717031))).map Grid.toRows)
private def box27686_9_gram409_run0 : Option (Grid 12) := box27686_9_gram409_run0Rows.map Grid.ofRows
private theorem box27686_9_gram409_run0_eq : (box27686_9_gram408_left.bind (run row27686Orientation.signs 14 0xa9839871a34187a09870a370a94097409173a0738073a47143717031)) = box27686_9_gram409_run0 := by decide +kernel

private theorem box27686_9_gram409_run : box27686_9_gram408_left.bind (run row27686Orientation.signs 14 0xa9839871a34187a09870a370a94097409173a0738073a47143717031) = box27686_9_gram409_run0 :=
  box27686_9_gram409_run0_eq

def box27686_9_gram409 : Tree 12 := .close 14 0xa9839871a34187a09870a370a94097409173a0738073a47143717031
private theorem box27686_9_gram409_checked : box27686_9_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram408_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram409_run (by decide +kernel)

private def box27686_9_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram408_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371))).map Grid.toRows)
private def box27686_9_gram410_run0 : Option (Grid 12) := box27686_9_gram410_run0Rows.map Grid.ofRows
private theorem box27686_9_gram410_run0_eq : (box27686_9_gram408_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371)) = box27686_9_gram410_run0 := by decide +kernel

private theorem box27686_9_gram410_run : box27686_9_gram408_right.bind (run row27686Orientation.signs 7 0x87a3a3414031435154a1a4714371) = box27686_9_gram410_run0 :=
  box27686_9_gram410_run0_eq

private def box27686_9_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram410_run0 0 0 3 7 (49173824121917) false).map Grid.toRows)
private def box27686_9_gram410_left : Option (Grid 12) := box27686_9_gram410_leftRows.map Grid.ofRows
private theorem box27686_9_gram410_left_eq : splitChild? row27686Orientation.signs box27686_9_gram410_run0 0 0 3 7 (49173824121917) false = box27686_9_gram410_left := by decide +kernel

private def box27686_9_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram410_run0 0 0 3 7 (49173824121917) true).map Grid.toRows)
private def box27686_9_gram410_right : Option (Grid 12) := box27686_9_gram410_rightRows.map Grid.ofRows
private theorem box27686_9_gram410_right_eq : splitChild? row27686Orientation.signs box27686_9_gram410_run0 0 0 3 7 (49173824121917) true = box27686_9_gram410_right := by decide +kernel

private def box27686_9_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram410_left.bind (run row27686Orientation.signs 11 0xa983a3419870a940974087a380a3a073a37143717031))).map Grid.toRows)
private def box27686_9_gram411_run0 : Option (Grid 12) := box27686_9_gram411_run0Rows.map Grid.ofRows
private theorem box27686_9_gram411_run0_eq : (box27686_9_gram410_left.bind (run row27686Orientation.signs 11 0xa983a3419870a940974087a380a3a073a37143717031)) = box27686_9_gram411_run0 := by decide +kernel

private theorem box27686_9_gram411_run : box27686_9_gram410_left.bind (run row27686Orientation.signs 11 0xa983a3419870a940974087a380a3a073a37143717031) = box27686_9_gram411_run0 :=
  box27686_9_gram411_run0_eq

def box27686_9_gram411 : Tree 12 := .close 11 0xa983a3419870a940974087a380a3a073a37143717031
private theorem box27686_9_gram411_checked : box27686_9_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram411_run (by decide +kernel)

private def box27686_9_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram410_right.bind (run row27686Orientation.signs 9 0x987387a1987187a097409173a07380737031))).map Grid.toRows)
private def box27686_9_gram412_run0 : Option (Grid 12) := box27686_9_gram412_run0Rows.map Grid.ofRows
private theorem box27686_9_gram412_run0_eq : (box27686_9_gram410_right.bind (run row27686Orientation.signs 9 0x987387a1987187a097409173a07380737031)) = box27686_9_gram412_run0 := by decide +kernel

private theorem box27686_9_gram412_run : box27686_9_gram410_right.bind (run row27686Orientation.signs 9 0x987387a1987187a097409173a07380737031) = box27686_9_gram412_run0 :=
  box27686_9_gram412_run0_eq

def box27686_9_gram412 : Tree 12 := .close 9 0x987387a1987187a097409173a07380737031
private theorem box27686_9_gram412_checked : box27686_9_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram410_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram412_run (by decide +kernel)

def box27686_9_gram410 : Tree 12 := .split 7 0x87a3a3414031435154a1a4714371 3 7 (49173824121917) box27686_9_gram411 box27686_9_gram412
private theorem box27686_9_gram410_checked : box27686_9_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram408_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram410_run box27686_9_gram410_left_eq box27686_9_gram410_right_eq box27686_9_gram411_checked box27686_9_gram412_checked

def box27686_9_gram408 : Tree 12 := .split 5 0xa051a341507375a1a941 1 7 (-133880988233275) box27686_9_gram409 box27686_9_gram410
private theorem box27686_9_gram408_checked : box27686_9_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram404_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram408_run box27686_9_gram408_left_eq box27686_9_gram408_right_eq box27686_9_gram409_checked box27686_9_gram410_checked

def box27686_9_gram404 : Tree 12 := .split 3 0x321021737031 1 10 (88640651402743) box27686_9_gram405 box27686_9_gram408
private theorem box27686_9_gram404_checked : box27686_9_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram404_run box27686_9_gram404_left_eq box27686_9_gram404_right_eq box27686_9_gram405_checked box27686_9_gram408_checked

def box27686_9_gram396 : Tree 12 := .split 2 0xa4719741 3 7 (37138344233359) box27686_9_gram397 box27686_9_gram404
private theorem box27686_9_gram396_checked : box27686_9_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram394_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram396_run box27686_9_gram396_left_eq box27686_9_gram396_right_eq box27686_9_gram397_checked box27686_9_gram404_checked

def box27686_9_gram394 : Tree 12 := .split 0 0x0 1 7 (-155722442809718) box27686_9_gram395 box27686_9_gram396
private theorem box27686_9_gram394_checked : box27686_9_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram370_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram394_run box27686_9_gram394_left_eq box27686_9_gram394_right_eq box27686_9_gram395_checked box27686_9_gram396_checked

def box27686_9_gram370 : Tree 12 := .split 1 0x9173 1 10 (65241769148657) box27686_9_gram371 box27686_9_gram394
private theorem box27686_9_gram370_checked : box27686_9_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram369_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram370_run box27686_9_gram370_left_eq box27686_9_gram370_right_eq box27686_9_gram371_checked box27686_9_gram394_checked

private def box27686_9_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram369_right.bind (run row27686Orientation.signs 32 0x85a787938273917380734372713270324371a2714271703140317321987032108793437271324371427152319870974070314031213032108073756343727132703243714271873170317321632153212130632032108493437271324371427198302130321061738073713242317031732160212130632032104371a251602150217130213032102130321021733271753170317130))).map Grid.toRows)
private def box27686_9_gram413_run0 : Option (Grid 12) := box27686_9_gram413_run0Rows.map Grid.ofRows
private theorem box27686_9_gram413_run0_eq : (box27686_9_gram369_right.bind (run row27686Orientation.signs 32 0x85a787938273917380734372713270324371a2714271703140317321987032108793437271324371427152319870974070314031213032108073756343727132703243714271873170317321632153212130632032108493437271324371427198302130321061738073713242317031732160212130632032104371a251602150217130213032102130321021733271753170317130)) = box27686_9_gram413_run0 := by decide +kernel

private def box27686_9_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram413_run0.bind (run row27686Orientation.signs 32 0x85a787938273917380734372713270324371a271427170314031732198703210879343727132437142715231987097407031403121303210807375634372713270324371427187317031732163215321213063203210))).map Grid.toRows)
private def box27686_9_gram413_run32 : Option (Grid 12) := box27686_9_gram413_run32Rows.map Grid.ofRows
private theorem box27686_9_gram413_run32_eq : (box27686_9_gram413_run0.bind (run row27686Orientation.signs 32 0x85a787938273917380734372713270324371a271427170314031732198703210879343727132437142715231987097407031403121303210807375634372713270324371427187317031732163215321213063203210)) = box27686_9_gram413_run32 := by decide +kernel

private def box27686_9_gram413_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram413_run32.bind (run row27686Orientation.signs 11 0x85a787938273917380734372713270324371a2714271))).map Grid.toRows)
private def box27686_9_gram413_run64 : Option (Grid 12) := box27686_9_gram413_run64Rows.map Grid.ofRows
private theorem box27686_9_gram413_run64_eq : (box27686_9_gram413_run32.bind (run row27686Orientation.signs 11 0x85a787938273917380734372713270324371a2714271)) = box27686_9_gram413_run64 := by decide +kernel

private theorem box27686_9_gram413_run : box27686_9_gram369_right.bind (run row27686Orientation.signs 75 0x85a787938273917380734372713270324371a2714271703140317321987032108793437271324371427152319870974070314031213032108073756343727132703243714271873170317321632153212130632032108493437271324371427198302130321061738073713242317031732160212130632032104371a251602150217130213032102130321021733271753170317130) = box27686_9_gram413_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x85a787938273917380734372713270324371a2714271703140317321987032108793437271324371427152319870974070314031213032108073756343727132703243714271873170317321632153212130632032108493437271324371427198302130321061738073713242317031732160212130632032104371a251602150217130213032102130321021733271753170317130 box27686_9_gram413_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x85a787938273917380734372713270324371a271427170314031732198703210879343727132437142715231987097407031403121303210807375634372713270324371427187317031732163215321213063203210 box27686_9_gram413_run32_eq (box27686_9_gram413_run64_eq))

private def box27686_9_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram413_run64 0 0 1 10 (65241769148657) false).map Grid.toRows)
private def box27686_9_gram413_left : Option (Grid 12) := box27686_9_gram413_leftRows.map Grid.ofRows
private theorem box27686_9_gram413_left_eq : splitChild? row27686Orientation.signs box27686_9_gram413_run64 0 0 1 10 (65241769148657) false = box27686_9_gram413_left := by decide +kernel

private def box27686_9_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram413_run64 0 0 1 10 (65241769148657) true).map Grid.toRows)
private def box27686_9_gram413_right : Option (Grid 12) := box27686_9_gram413_rightRows.map Grid.ofRows
private theorem box27686_9_gram413_right_eq : splitChild? row27686Orientation.signs box27686_9_gram413_run64 0 0 1 10 (65241769148657) true = box27686_9_gram413_right := by decide +kernel

private def box27686_9_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram413_left.bind (run row27686Orientation.signs 3 0x873287a182a1))).map Grid.toRows)
private def box27686_9_gram414_run0 : Option (Grid 12) := box27686_9_gram414_run0Rows.map Grid.ofRows
private theorem box27686_9_gram414_run0_eq : (box27686_9_gram413_left.bind (run row27686Orientation.signs 3 0x873287a182a1)) = box27686_9_gram414_run0 := by decide +kernel

private theorem box27686_9_gram414_run : box27686_9_gram413_left.bind (run row27686Orientation.signs 3 0x873287a182a1) = box27686_9_gram414_run0 :=
  box27686_9_gram414_run0_eq

def box27686_9_gram414 : Tree 12 := .close 3 0x873287a182a1
private theorem box27686_9_gram414_checked : box27686_9_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram413_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram414_run (by decide +kernel)

private def box27686_9_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram413_right.bind (run row27686Orientation.signs 32 0xa983a382a37282a1a281a9409840823084a781a780a4a08487938273a07380734031a32187a0a49084909870a940974084a58793a983a073437254a1a471a2714271a051a941543140318521a32198709740))).map Grid.toRows)
private def box27686_9_gram415_run0 : Option (Grid 12) := box27686_9_gram415_run0Rows.map Grid.ofRows
private theorem box27686_9_gram415_run0_eq : (box27686_9_gram413_right.bind (run row27686Orientation.signs 32 0xa983a382a37282a1a281a9409840823084a781a780a4a08487938273a07380734031a32187a0a49084909870a940974084a58793a983a073437254a1a471a2714271a051a941543140318521a32198709740)) = box27686_9_gram415_run0 := by decide +kernel

private def box27686_9_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram415_run0.bind (run row27686Orientation.signs 9 0xa983a382a37282a1a281a9409840823084a7))).map Grid.toRows)
private def box27686_9_gram415_run32 : Option (Grid 12) := box27686_9_gram415_run32Rows.map Grid.ofRows
private theorem box27686_9_gram415_run32_eq : (box27686_9_gram415_run0.bind (run row27686Orientation.signs 9 0xa983a382a37282a1a281a9409840823084a7)) = box27686_9_gram415_run32 := by decide +kernel

private theorem box27686_9_gram415_run : box27686_9_gram413_right.bind (run row27686Orientation.signs 41 0xa983a382a37282a1a281a9409840823084a781a780a4a08487938273a07380734031a32187a0a49084909870a940974084a58793a983a073437254a1a471a2714271a051a941543140318521a32198709740) = box27686_9_gram415_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa983a382a37282a1a281a9409840823084a781a780a4a08487938273a07380734031a32187a0a49084909870a940974084a58793a983a073437254a1a471a2714271a051a941543140318521a32198709740 box27686_9_gram415_run0_eq (box27686_9_gram415_run32_eq)

def box27686_9_gram415 : Tree 12 := .close 41 0xa983a382a37282a1a281a9409840823084a781a780a4a08487938273a07380734031a32187a0a49084909870a940974084a58793a983a073437254a1a471a2714271a051a941543140318521a32198709740
private theorem box27686_9_gram415_checked : box27686_9_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram413_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram415_run (by decide +kernel)

def box27686_9_gram413 : Tree 12 := .split 75 0x85a787938273917380734372713270324371a2714271703140317321987032108793437271324371427152319870974070314031213032108073756343727132703243714271873170317321632153212130632032108493437271324371427198302130321061738073713242317031732160212130632032104371a251602150217130213032102130321021733271753170317130 1 10 (65241769148657) box27686_9_gram414 box27686_9_gram415
private theorem box27686_9_gram413_checked : box27686_9_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram369_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram413_run box27686_9_gram413_left_eq box27686_9_gram413_right_eq box27686_9_gram414_checked box27686_9_gram415_checked

def box27686_9_gram369 : Tree 12 := .split 0 0x0 3 7 (61209304010476) box27686_9_gram370 box27686_9_gram413
theorem box27686_9_gram369_checked : box27686_9_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram368_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram369_run box27686_9_gram369_left_eq box27686_9_gram369_right_eq box27686_9_gram370_checked box27686_9_gram413_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
