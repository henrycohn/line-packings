module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram369_left.bind (run row27686Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27686_21_gram370_run0 : Option (Grid 12) := box27686_21_gram370_run0Rows.map Grid.ofRows
private theorem box27686_21_gram370_run0_eq : (box27686_21_gram369_left.bind (run row27686Orientation.signs 1 0x75a3)) = box27686_21_gram370_run0 := by decide +kernel

private theorem box27686_21_gram370_run : box27686_21_gram369_left.bind (run row27686Orientation.signs 1 0x75a3) = box27686_21_gram370_run0 :=
  box27686_21_gram370_run0_eq

private def box27686_21_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram370_run0 0 0 1 10 (158706121563174) false).map Grid.toRows)
private def box27686_21_gram370_left : Option (Grid 12) := box27686_21_gram370_leftRows.map Grid.ofRows
private theorem box27686_21_gram370_left_eq : splitChild? row27686Orientation.signs box27686_21_gram370_run0 0 0 1 10 (158706121563174) false = box27686_21_gram370_left := by decide +kernel

private def box27686_21_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram370_run0 0 0 1 10 (158706121563174) true).map Grid.toRows)
private def box27686_21_gram370_right : Option (Grid 12) := box27686_21_gram370_rightRows.map Grid.ofRows
private theorem box27686_21_gram370_right_eq : splitChild? row27686Orientation.signs box27686_21_gram370_run0 0 0 1 10 (158706121563174) true = box27686_21_gram370_right := by decide +kernel

private theorem box27686_21_gram371_run : box27686_21_gram370_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram370_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram370_left

private def box27686_21_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram370_left 0 0 1 7 (-76272423449760) false).map Grid.toRows)
private def box27686_21_gram371_left : Option (Grid 12) := box27686_21_gram371_leftRows.map Grid.ofRows
private theorem box27686_21_gram371_left_eq : splitChild? row27686Orientation.signs box27686_21_gram370_left 0 0 1 7 (-76272423449760) false = box27686_21_gram371_left := by decide +kernel

private def box27686_21_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram370_left 0 0 1 7 (-76272423449760) true).map Grid.toRows)
private def box27686_21_gram371_right : Option (Grid 12) := box27686_21_gram371_rightRows.map Grid.ofRows
private theorem box27686_21_gram371_right_eq : splitChild? row27686Orientation.signs box27686_21_gram370_left 0 0 1 7 (-76272423449760) true = box27686_21_gram371_right := by decide +kernel

private def box27686_21_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram371_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram372_run0 : Option (Grid 12) := box27686_21_gram372_run0Rows.map Grid.ofRows
private theorem box27686_21_gram372_run0_eq : (box27686_21_gram371_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471)) = box27686_21_gram372_run0 := by decide +kernel

private theorem box27686_21_gram372_run : box27686_21_gram371_left.bind (run row27686Orientation.signs 7 0x914343717341437575a154a1a471) = box27686_21_gram372_run0 :=
  box27686_21_gram372_run0_eq

private def box27686_21_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram372_run0 0 0 1 10 (137553630858370) false).map Grid.toRows)
private def box27686_21_gram372_left : Option (Grid 12) := box27686_21_gram372_leftRows.map Grid.ofRows
private theorem box27686_21_gram372_left_eq : splitChild? row27686Orientation.signs box27686_21_gram372_run0 0 0 1 10 (137553630858370) false = box27686_21_gram372_left := by decide +kernel

private def box27686_21_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram372_run0 0 0 1 10 (137553630858370) true).map Grid.toRows)
private def box27686_21_gram372_right : Option (Grid 12) := box27686_21_gram372_rightRows.map Grid.ofRows
private theorem box27686_21_gram372_right_eq : splitChild? row27686Orientation.signs box27686_21_gram372_run0 0 0 1 10 (137553630858370) true = box27686_21_gram372_right := by decide +kernel

private theorem box27686_21_gram373_run : box27686_21_gram372_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram372_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram372_left

private def box27686_21_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram372_left 0 0 1 7 (-96336781801664) false).map Grid.toRows)
private def box27686_21_gram373_left : Option (Grid 12) := box27686_21_gram373_leftRows.map Grid.ofRows
private theorem box27686_21_gram373_left_eq : splitChild? row27686Orientation.signs box27686_21_gram372_left 0 0 1 7 (-96336781801664) false = box27686_21_gram373_left := by decide +kernel

private def box27686_21_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram372_left 0 0 1 7 (-96336781801664) true).map Grid.toRows)
private def box27686_21_gram373_right : Option (Grid 12) := box27686_21_gram373_rightRows.map Grid.ofRows
private theorem box27686_21_gram373_right_eq : splitChild? row27686Orientation.signs box27686_21_gram372_left 0 0 1 7 (-96336781801664) true = box27686_21_gram373_right := by decide +kernel

private def box27686_21_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram373_left.bind (run row27686Orientation.signs 10 0x97409140703140319143a471a371437197417341))).map Grid.toRows)
private def box27686_21_gram374_run0 : Option (Grid 12) := box27686_21_gram374_run0Rows.map Grid.ofRows
private theorem box27686_21_gram374_run0_eq : (box27686_21_gram373_left.bind (run row27686Orientation.signs 10 0x97409140703140319143a471a371437197417341)) = box27686_21_gram374_run0 := by decide +kernel

private theorem box27686_21_gram374_run : box27686_21_gram373_left.bind (run row27686Orientation.signs 10 0x97409140703140319143a471a371437197417341) = box27686_21_gram374_run0 :=
  box27686_21_gram374_run0_eq

private def box27686_21_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram374_run0 0 0 1 10 (126977385505968) false).map Grid.toRows)
private def box27686_21_gram374_left : Option (Grid 12) := box27686_21_gram374_leftRows.map Grid.ofRows
private theorem box27686_21_gram374_left_eq : splitChild? row27686Orientation.signs box27686_21_gram374_run0 0 0 1 10 (126977385505968) false = box27686_21_gram374_left := by decide +kernel

private def box27686_21_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram374_run0 0 0 1 10 (126977385505968) true).map Grid.toRows)
private def box27686_21_gram374_right : Option (Grid 12) := box27686_21_gram374_rightRows.map Grid.ofRows
private theorem box27686_21_gram374_right_eq : splitChild? row27686Orientation.signs box27686_21_gram374_run0 0 0 1 10 (126977385505968) true = box27686_21_gram374_right := by decide +kernel

private def box27686_21_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram374_left.bind (run row27686Orientation.signs 9 0x4173714373a887939871a34187a3a471a341))).map Grid.toRows)
private def box27686_21_gram375_run0 : Option (Grid 12) := box27686_21_gram375_run0Rows.map Grid.ofRows
private theorem box27686_21_gram375_run0_eq : (box27686_21_gram374_left.bind (run row27686Orientation.signs 9 0x4173714373a887939871a34187a3a471a341)) = box27686_21_gram375_run0 := by decide +kernel

private theorem box27686_21_gram375_run : box27686_21_gram374_left.bind (run row27686Orientation.signs 9 0x4173714373a887939871a34187a3a471a341) = box27686_21_gram375_run0 :=
  box27686_21_gram375_run0_eq

def box27686_21_gram375 : Tree 12 := .close 9 0x4173714373a887939871a34187a3a471a341
private theorem box27686_21_gram375_checked : box27686_21_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram374_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram375_run (by decide +kernel)

private theorem box27686_21_gram376_run : box27686_21_gram374_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram374_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram374_right

private def box27686_21_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram374_right 0 0 1 7 (-106368960977616) false).map Grid.toRows)
private def box27686_21_gram376_left : Option (Grid 12) := box27686_21_gram376_leftRows.map Grid.ofRows
private theorem box27686_21_gram376_left_eq : splitChild? row27686Orientation.signs box27686_21_gram374_right 0 0 1 7 (-106368960977616) false = box27686_21_gram376_left := by decide +kernel

private def box27686_21_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram374_right 0 0 1 7 (-106368960977616) true).map Grid.toRows)
private def box27686_21_gram376_right : Option (Grid 12) := box27686_21_gram376_rightRows.map Grid.ofRows
private theorem box27686_21_gram376_right_eq : splitChild? row27686Orientation.signs box27686_21_gram374_right 0 0 1 7 (-106368960977616) true = box27686_21_gram376_right := by decide +kernel

private def box27686_21_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram376_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_21_gram377_run0 : Option (Grid 12) := box27686_21_gram377_run0Rows.map Grid.ofRows
private theorem box27686_21_gram377_run0_eq : (box27686_21_gram376_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_21_gram377_run0 := by decide +kernel

private theorem box27686_21_gram377_run : box27686_21_gram376_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_21_gram377_run0 :=
  box27686_21_gram377_run0_eq

def box27686_21_gram377 : Tree 12 := .close 2 0x71434371
private theorem box27686_21_gram377_checked : box27686_21_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram376_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram377_run (by decide +kernel)

private def box27686_21_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram376_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_21_gram378_run0 : Option (Grid 12) := box27686_21_gram378_run0Rows.map Grid.ofRows
private theorem box27686_21_gram378_run0_eq : (box27686_21_gram376_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_21_gram378_run0 := by decide +kernel

private theorem box27686_21_gram378_run : box27686_21_gram376_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_21_gram378_run0 :=
  box27686_21_gram378_run0_eq

def box27686_21_gram378 : Tree 12 := .close 2 0x71434371
private theorem box27686_21_gram378_checked : box27686_21_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram376_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram378_run (by decide +kernel)

def box27686_21_gram376 : Tree 12 := .split 0 0x0 1 7 (-106368960977616) box27686_21_gram377 box27686_21_gram378
private theorem box27686_21_gram376_checked : box27686_21_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram376_run box27686_21_gram376_left_eq box27686_21_gram376_right_eq box27686_21_gram377_checked box27686_21_gram378_checked

def box27686_21_gram374 : Tree 12 := .split 10 0x97409140703140319143a471a371437197417341 1 10 (126977385505968) box27686_21_gram375 box27686_21_gram376
private theorem box27686_21_gram374_checked : box27686_21_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram373_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram374_run box27686_21_gram374_left_eq box27686_21_gram374_right_eq box27686_21_gram375_checked box27686_21_gram376_checked

private def box27686_21_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram373_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_21_gram379_run0 : Option (Grid 12) := box27686_21_gram379_run0Rows.map Grid.ofRows
private theorem box27686_21_gram379_run0_eq : (box27686_21_gram373_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_21_gram379_run0 := by decide +kernel

private theorem box27686_21_gram379_run : box27686_21_gram373_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_21_gram379_run0 :=
  box27686_21_gram379_run0_eq

def box27686_21_gram379 : Tree 12 := .close 3 0x317443717341
private theorem box27686_21_gram379_checked : box27686_21_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram373_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram379_run (by decide +kernel)

def box27686_21_gram373 : Tree 12 := .split 0 0x0 1 7 (-96336781801664) box27686_21_gram374 box27686_21_gram379
private theorem box27686_21_gram373_checked : box27686_21_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram372_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram373_run box27686_21_gram373_left_eq box27686_21_gram373_right_eq box27686_21_gram374_checked box27686_21_gram379_checked

private def box27686_21_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram372_right.bind (run row27686Orientation.signs 2 0x75a1a931))).map Grid.toRows)
private def box27686_21_gram380_run0 : Option (Grid 12) := box27686_21_gram380_run0Rows.map Grid.ofRows
private theorem box27686_21_gram380_run0_eq : (box27686_21_gram372_right.bind (run row27686Orientation.signs 2 0x75a1a931)) = box27686_21_gram380_run0 := by decide +kernel

private theorem box27686_21_gram380_run : box27686_21_gram372_right.bind (run row27686Orientation.signs 2 0x75a1a931) = box27686_21_gram380_run0 :=
  box27686_21_gram380_run0_eq

private def box27686_21_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram380_run0 0 0 1 7 (-96336781801664) false).map Grid.toRows)
private def box27686_21_gram380_left : Option (Grid 12) := box27686_21_gram380_leftRows.map Grid.ofRows
private theorem box27686_21_gram380_left_eq : splitChild? row27686Orientation.signs box27686_21_gram380_run0 0 0 1 7 (-96336781801664) false = box27686_21_gram380_left := by decide +kernel

private def box27686_21_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram380_run0 0 0 1 7 (-96336781801664) true).map Grid.toRows)
private def box27686_21_gram380_right : Option (Grid 12) := box27686_21_gram380_rightRows.map Grid.ofRows
private theorem box27686_21_gram380_right_eq : splitChild? row27686Orientation.signs box27686_21_gram380_run0 0 0 1 7 (-96336781801664) true = box27686_21_gram380_right := by decide +kernel

private def box27686_21_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram380_left.bind (run row27686Orientation.signs 24 0x8793917332709840974080a384938471a0419831843170314031a94087a3a0739143a471a37153714371974173417031))).map Grid.toRows)
private def box27686_21_gram381_run0 : Option (Grid 12) := box27686_21_gram381_run0Rows.map Grid.ofRows
private theorem box27686_21_gram381_run0_eq : (box27686_21_gram380_left.bind (run row27686Orientation.signs 24 0x8793917332709840974080a384938471a0419831843170314031a94087a3a0739143a471a37153714371974173417031)) = box27686_21_gram381_run0 := by decide +kernel

private theorem box27686_21_gram381_run : box27686_21_gram380_left.bind (run row27686Orientation.signs 24 0x8793917332709840974080a384938471a0419831843170314031a94087a3a0739143a471a37153714371974173417031) = box27686_21_gram381_run0 :=
  box27686_21_gram381_run0_eq

private def box27686_21_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram381_run0 0 0 1 10 (148129876210772) false).map Grid.toRows)
private def box27686_21_gram381_left : Option (Grid 12) := box27686_21_gram381_leftRows.map Grid.ofRows
private theorem box27686_21_gram381_left_eq : splitChild? row27686Orientation.signs box27686_21_gram381_run0 0 0 1 10 (148129876210772) false = box27686_21_gram381_left := by decide +kernel

private def box27686_21_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram381_run0 0 0 1 10 (148129876210772) true).map Grid.toRows)
private def box27686_21_gram381_right : Option (Grid 12) := box27686_21_gram381_rightRows.map Grid.ofRows
private theorem box27686_21_gram381_right_eq : splitChild? row27686Orientation.signs box27686_21_gram381_run0 0 0 1 10 (148129876210772) true = box27686_21_gram381_right := by decide +kernel

private theorem box27686_21_gram382_run : box27686_21_gram381_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram381_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram381_left

private def box27686_21_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram381_left 0 0 1 7 (-106368960977616) false).map Grid.toRows)
private def box27686_21_gram382_left : Option (Grid 12) := box27686_21_gram382_leftRows.map Grid.ofRows
private theorem box27686_21_gram382_left_eq : splitChild? row27686Orientation.signs box27686_21_gram381_left 0 0 1 7 (-106368960977616) false = box27686_21_gram382_left := by decide +kernel

private def box27686_21_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram381_left 0 0 1 7 (-106368960977616) true).map Grid.toRows)
private def box27686_21_gram382_right : Option (Grid 12) := box27686_21_gram382_rightRows.map Grid.ofRows
private theorem box27686_21_gram382_right_eq : splitChild? row27686Orientation.signs box27686_21_gram381_left 0 0 1 7 (-106368960977616) true = box27686_21_gram382_right := by decide +kernel

private def box27686_21_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram382_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_21_gram383_run0 : Option (Grid 12) := box27686_21_gram383_run0Rows.map Grid.ofRows
private theorem box27686_21_gram383_run0_eq : (box27686_21_gram382_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_21_gram383_run0 := by decide +kernel

private theorem box27686_21_gram383_run : box27686_21_gram382_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_21_gram383_run0 :=
  box27686_21_gram383_run0_eq

def box27686_21_gram383 : Tree 12 := .close 2 0x71434371
private theorem box27686_21_gram383_checked : box27686_21_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram382_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram383_run (by decide +kernel)

private def box27686_21_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram382_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_21_gram384_run0 : Option (Grid 12) := box27686_21_gram384_run0Rows.map Grid.ofRows
private theorem box27686_21_gram384_run0_eq : (box27686_21_gram382_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_21_gram384_run0 := by decide +kernel

private theorem box27686_21_gram384_run : box27686_21_gram382_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_21_gram384_run0 :=
  box27686_21_gram384_run0_eq

def box27686_21_gram384 : Tree 12 := .close 2 0x71434371
private theorem box27686_21_gram384_checked : box27686_21_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram384_run (by decide +kernel)

def box27686_21_gram382 : Tree 12 := .split 0 0x0 1 7 (-106368960977616) box27686_21_gram383 box27686_21_gram384
private theorem box27686_21_gram382_checked : box27686_21_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram382_run box27686_21_gram382_left_eq box27686_21_gram382_right_eq box27686_21_gram383_checked box27686_21_gram384_checked

private def box27686_21_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram381_right.bind (run row27686Orientation.signs 32 0x743143b9b375b793b375b793b792b375b265b573b79292a0b26597a392a390a3b573a9b8b7a89273ba81b78197319140b198b193b3989873a04187a3a973a273527375a1a471a371))).map Grid.toRows)
private def box27686_21_gram385_run0 : Option (Grid 12) := box27686_21_gram385_run0Rows.map Grid.ofRows
private theorem box27686_21_gram385_run0_eq : (box27686_21_gram381_right.bind (run row27686Orientation.signs 32 0x743143b9b375b793b375b793b792b375b265b573b79292a0b26597a392a390a3b573a9b8b7a89273ba81b78197319140b198b193b3989873a04187a3a973a273527375a1a471a371)) = box27686_21_gram385_run0 := by decide +kernel

private def box27686_21_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram385_run0.bind (run row27686Orientation.signs 4 0x743143b9b375b793))).map Grid.toRows)
private def box27686_21_gram385_run32 : Option (Grid 12) := box27686_21_gram385_run32Rows.map Grid.ofRows
private theorem box27686_21_gram385_run32_eq : (box27686_21_gram385_run0.bind (run row27686Orientation.signs 4 0x743143b9b375b793)) = box27686_21_gram385_run32 := by decide +kernel

private theorem box27686_21_gram385_run : box27686_21_gram381_right.bind (run row27686Orientation.signs 36 0x743143b9b375b793b375b793b792b375b265b573b79292a0b26597a392a390a3b573a9b8b7a89273ba81b78197319140b198b193b3989873a04187a3a973a273527375a1a471a371) = box27686_21_gram385_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x743143b9b375b793b375b793b792b375b265b573b79292a0b26597a392a390a3b573a9b8b7a89273ba81b78197319140b198b193b3989873a04187a3a973a273527375a1a471a371 box27686_21_gram385_run0_eq (box27686_21_gram385_run32_eq)

def box27686_21_gram385 : Tree 12 := .close 36 0x743143b9b375b793b375b793b792b375b265b573b79292a0b26597a392a390a3b573a9b8b7a89273ba81b78197319140b198b193b3989873a04187a3a973a273527375a1a471a371
private theorem box27686_21_gram385_checked : box27686_21_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram381_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram385_run (by decide +kernel)

def box27686_21_gram381 : Tree 12 := .split 24 0x8793917332709840974080a384938471a0419831843170314031a94087a3a0739143a471a37153714371974173417031 1 10 (148129876210772) box27686_21_gram382 box27686_21_gram385
private theorem box27686_21_gram381_checked : box27686_21_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram380_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram381_run box27686_21_gram381_left_eq box27686_21_gram381_right_eq box27686_21_gram382_checked box27686_21_gram385_checked

private def box27686_21_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram380_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_21_gram386_run0 : Option (Grid 12) := box27686_21_gram386_run0Rows.map Grid.ofRows
private theorem box27686_21_gram386_run0_eq : (box27686_21_gram380_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_21_gram386_run0 := by decide +kernel

private theorem box27686_21_gram386_run : box27686_21_gram380_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_21_gram386_run0 :=
  box27686_21_gram386_run0_eq

def box27686_21_gram386 : Tree 12 := .close 3 0x317443717341
private theorem box27686_21_gram386_checked : box27686_21_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram380_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram386_run (by decide +kernel)

def box27686_21_gram380 : Tree 12 := .split 2 0x75a1a931 1 7 (-96336781801664) box27686_21_gram381 box27686_21_gram386
private theorem box27686_21_gram380_checked : box27686_21_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram372_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram380_run box27686_21_gram380_left_eq box27686_21_gram380_right_eq box27686_21_gram381_checked box27686_21_gram386_checked

def box27686_21_gram372 : Tree 12 := .split 7 0x914343717341437575a154a1a471 1 10 (137553630858370) box27686_21_gram373 box27686_21_gram380
private theorem box27686_21_gram372_checked : box27686_21_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram371_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram372_run box27686_21_gram372_left_eq box27686_21_gram372_right_eq box27686_21_gram373_checked box27686_21_gram380_checked

private def box27686_21_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram371_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031))).map Grid.toRows)
private def box27686_21_gram387_run0 : Option (Grid 12) := box27686_21_gram387_run0Rows.map Grid.ofRows
private theorem box27686_21_gram387_run0_eq : (box27686_21_gram371_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031)) = box27686_21_gram387_run0 := by decide +kernel

private theorem box27686_21_gram387_run : box27686_21_gram371_right.bind (run row27686Orientation.signs 6 0x213070323270a471a3717031) = box27686_21_gram387_run0 :=
  box27686_21_gram387_run0_eq

private def box27686_21_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram387_run0 0 0 3 7 (-53188228579910) false).map Grid.toRows)
private def box27686_21_gram387_left : Option (Grid 12) := box27686_21_gram387_leftRows.map Grid.ofRows
private theorem box27686_21_gram387_left_eq : splitChild? row27686Orientation.signs box27686_21_gram387_run0 0 0 3 7 (-53188228579910) false = box27686_21_gram387_left := by decide +kernel

private def box27686_21_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram387_run0 0 0 3 7 (-53188228579910) true).map Grid.toRows)
private def box27686_21_gram387_right : Option (Grid 12) := box27686_21_gram387_rightRows.map Grid.ofRows
private theorem box27686_21_gram387_right_eq : splitChild? row27686Orientation.signs box27686_21_gram387_run0 0 0 3 7 (-53188228579910) true = box27686_21_gram387_right := by decide +kernel

private def box27686_21_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram387_left.bind (run row27686Orientation.signs 3 0x734143a771a3))).map Grid.toRows)
private def box27686_21_gram388_run0 : Option (Grid 12) := box27686_21_gram388_run0Rows.map Grid.ofRows
private theorem box27686_21_gram388_run0_eq : (box27686_21_gram387_left.bind (run row27686Orientation.signs 3 0x734143a771a3)) = box27686_21_gram388_run0 := by decide +kernel

private theorem box27686_21_gram388_run : box27686_21_gram387_left.bind (run row27686Orientation.signs 3 0x734143a771a3) = box27686_21_gram388_run0 :=
  box27686_21_gram388_run0_eq

def box27686_21_gram388 : Tree 12 := .close 3 0x734143a771a3
private theorem box27686_21_gram388_checked : box27686_21_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram387_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram388_run (by decide +kernel)

private def box27686_21_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram387_right.bind (run row27686Orientation.signs 32 0x926592a3a97396739573a27392735273974363527632537173416321974096103210a974957475a35273217390436372615260527132a3715371437197417341973191402130321075a352732173914390437132703253717031403173212130321075a32173a37153714371732150212130321075a3527321737132732121303210217373212130321021732130321021732130321043a721733270))).map Grid.toRows)
private def box27686_21_gram389_run0 : Option (Grid 12) := box27686_21_gram389_run0Rows.map Grid.ofRows
private theorem box27686_21_gram389_run0_eq : (box27686_21_gram387_right.bind (run row27686Orientation.signs 32 0x926592a3a97396739573a27392735273974363527632537173416321974096103210a974957475a35273217390436372615260527132a3715371437197417341973191402130321075a352732173914390437132703253717031403173212130321075a32173a37153714371732150212130321075a3527321737132732121303210217373212130321021732130321021732130321043a721733270)) = box27686_21_gram389_run0 := by decide +kernel

private def box27686_21_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram389_run0.bind (run row27686Orientation.signs 32 0x926592a3a97396739573a27392735273974363527632537173416321974096103210a974957475a35273217390436372615260527132a3715371437197417341973191402130321075a3527321739143904371327032537170314031))).map Grid.toRows)
private def box27686_21_gram389_run32 : Option (Grid 12) := box27686_21_gram389_run32Rows.map Grid.ofRows
private theorem box27686_21_gram389_run32_eq : (box27686_21_gram389_run0.bind (run row27686Orientation.signs 32 0x926592a3a97396739573a27392735273974363527632537173416321974096103210a974957475a35273217390436372615260527132a3715371437197417341973191402130321075a3527321739143904371327032537170314031)) = box27686_21_gram389_run32 := by decide +kernel

private def box27686_21_gram389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram389_run32.bind (run row27686Orientation.signs 14 0x926592a3a97396739573a27392735273974363527632537173416321))).map Grid.toRows)
private def box27686_21_gram389_run64 : Option (Grid 12) := box27686_21_gram389_run64Rows.map Grid.ofRows
private theorem box27686_21_gram389_run64_eq : (box27686_21_gram389_run32.bind (run row27686Orientation.signs 14 0x926592a3a97396739573a27392735273974363527632537173416321)) = box27686_21_gram389_run64 := by decide +kernel

private theorem box27686_21_gram389_run : box27686_21_gram387_right.bind (run row27686Orientation.signs 78 0x926592a3a97396739573a27392735273974363527632537173416321974096103210a974957475a35273217390436372615260527132a3715371437197417341973191402130321075a352732173914390437132703253717031403173212130321075a32173a37153714371732150212130321075a3527321737132732121303210217373212130321021732130321021732130321043a721733270) = box27686_21_gram389_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x926592a3a97396739573a27392735273974363527632537173416321974096103210a974957475a35273217390436372615260527132a3715371437197417341973191402130321075a352732173914390437132703253717031403173212130321075a32173a37153714371732150212130321075a3527321737132732121303210217373212130321021732130321021732130321043a721733270 box27686_21_gram389_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x926592a3a97396739573a27392735273974363527632537173416321974096103210a974957475a35273217390436372615260527132a3715371437197417341973191402130321075a3527321739143904371327032537170314031 box27686_21_gram389_run32_eq (box27686_21_gram389_run64_eq))

def box27686_21_gram389 : Tree 12 := .close 78 0x926592a3a97396739573a27392735273974363527632537173416321974096103210a974957475a35273217390436372615260527132a3715371437197417341973191402130321075a352732173914390437132703253717031403173212130321075a32173a37153714371732150212130321075a3527321737132732121303210217373212130321021732130321021732130321043a721733270
private theorem box27686_21_gram389_checked : box27686_21_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram387_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram389_run (by decide +kernel)

def box27686_21_gram387 : Tree 12 := .split 6 0x213070323270a471a3717031 3 7 (-53188228579910) box27686_21_gram388 box27686_21_gram389
private theorem box27686_21_gram387_checked : box27686_21_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram387_run box27686_21_gram387_left_eq box27686_21_gram387_right_eq box27686_21_gram388_checked box27686_21_gram389_checked

def box27686_21_gram371 : Tree 12 := .split 0 0x0 1 7 (-76272423449760) box27686_21_gram372 box27686_21_gram387
private theorem box27686_21_gram371_checked : box27686_21_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram371_run box27686_21_gram371_left_eq box27686_21_gram371_right_eq box27686_21_gram372_checked box27686_21_gram387_checked

private def box27686_21_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram370_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_21_gram390_run0 : Option (Grid 12) := box27686_21_gram390_run0Rows.map Grid.ofRows
private theorem box27686_21_gram390_run0_eq : (box27686_21_gram370_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371)) = box27686_21_gram390_run0 := by decide +kernel

private theorem box27686_21_gram390_run : box27686_21_gram370_right.bind (run row27686Orientation.signs 9 0x714343717341437575a371a354a1a471a371) = box27686_21_gram390_run0 :=
  box27686_21_gram390_run0_eq

def box27686_21_gram390 : Tree 12 := .close 9 0x714343717341437575a371a354a1a471a371
private theorem box27686_21_gram390_checked : box27686_21_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram370_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram390_run (by decide +kernel)

def box27686_21_gram370 : Tree 12 := .split 1 0x75a3 1 10 (158706121563174) box27686_21_gram371 box27686_21_gram390
theorem box27686_21_gram370_checked : box27686_21_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram369_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram370_run box27686_21_gram370_left_eq box27686_21_gram370_right_eq box27686_21_gram371_checked box27686_21_gram390_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
