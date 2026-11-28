module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram370_run : box27686_29_gram369_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram369_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram369_left

private def box27686_29_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram369_left 0 0 3 7 (-2111913671677) false).map Grid.toRows)
private def box27686_29_gram370_left : Option (Grid 12) := box27686_29_gram370_leftRows.map Grid.ofRows
private theorem box27686_29_gram370_left_eq : splitChild? row27686Orientation.signs box27686_29_gram369_left 0 0 3 7 (-2111913671677) false = box27686_29_gram370_left := by decide +kernel

private def box27686_29_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram369_left 0 0 3 7 (-2111913671677) true).map Grid.toRows)
private def box27686_29_gram370_right : Option (Grid 12) := box27686_29_gram370_rightRows.map Grid.ofRows
private theorem box27686_29_gram370_right_eq : splitChild? row27686Orientation.signs box27686_29_gram369_left 0 0 3 7 (-2111913671677) true = box27686_29_gram370_right := by decide +kernel

private theorem box27686_29_gram371_run : box27686_29_gram370_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram370_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram370_left

private def box27686_29_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram370_left 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram371_left : Option (Grid 12) := box27686_29_gram371_leftRows.map Grid.ofRows
private theorem box27686_29_gram371_left_eq : splitChild? row27686Orientation.signs box27686_29_gram370_left 0 0 1 7 (-96827986068340) false = box27686_29_gram371_left := by decide +kernel

private def box27686_29_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram370_left 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram371_right : Option (Grid 12) := box27686_29_gram371_rightRows.map Grid.ofRows
private theorem box27686_29_gram371_right_eq : splitChild? row27686Orientation.signs box27686_29_gram370_left 0 0 1 7 (-96827986068340) true = box27686_29_gram371_right := by decide +kernel

private def box27686_29_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram371_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_29_gram372_run0 : Option (Grid 12) := box27686_29_gram372_run0Rows.map Grid.ofRows
private theorem box27686_29_gram372_run0_eq : (box27686_29_gram371_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_29_gram372_run0 := by decide +kernel

private theorem box27686_29_gram372_run : box27686_29_gram371_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_29_gram372_run0 :=
  box27686_29_gram372_run0_eq

private def box27686_29_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram372_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram372_left : Option (Grid 12) := box27686_29_gram372_leftRows.map Grid.ofRows
private theorem box27686_29_gram372_left_eq : splitChild? row27686Orientation.signs box27686_29_gram372_run0 0 0 1 10 (51827411798673) false = box27686_29_gram372_left := by decide +kernel

private def box27686_29_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram372_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram372_right : Option (Grid 12) := box27686_29_gram372_rightRows.map Grid.ofRows
private theorem box27686_29_gram372_right_eq : splitChild? row27686Orientation.signs box27686_29_gram372_run0 0 0 1 10 (51827411798673) true = box27686_29_gram372_right := by decide +kernel

private def box27686_29_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram372_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_29_gram373_run0 : Option (Grid 12) := box27686_29_gram373_run0Rows.map Grid.ofRows
private theorem box27686_29_gram373_run0_eq : (box27686_29_gram372_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram373_run0 := by decide +kernel

private theorem box27686_29_gram373_run : box27686_29_gram372_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram373_run0 :=
  box27686_29_gram373_run0_eq

private def box27686_29_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram373_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
private def box27686_29_gram373_left : Option (Grid 12) := box27686_29_gram373_leftRows.map Grid.ofRows
private theorem box27686_29_gram373_left_eq : splitChild? row27686Orientation.signs box27686_29_gram373_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram373_left := by decide +kernel

private def box27686_29_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram373_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
private def box27686_29_gram373_right : Option (Grid 12) := box27686_29_gram373_rightRows.map Grid.ofRows
private theorem box27686_29_gram373_right_eq : splitChild? row27686Orientation.signs box27686_29_gram373_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram373_right := by decide +kernel

private def box27686_29_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram373_left.bind (run row27686Orientation.signs 16 0x874184908190981091749783807387a1983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram374_run0 : Option (Grid 12) := box27686_29_gram374_run0Rows.map Grid.ofRows
private theorem box27686_29_gram374_run0_eq : (box27686_29_gram373_left.bind (run row27686Orientation.signs 16 0x874184908190981091749783807387a1983084a78173807387a187a3a3717031)) = box27686_29_gram374_run0 := by decide +kernel

private theorem box27686_29_gram374_run : box27686_29_gram373_left.bind (run row27686Orientation.signs 16 0x874184908190981091749783807387a1983084a78173807387a187a3a3717031) = box27686_29_gram374_run0 :=
  box27686_29_gram374_run0_eq

def box27686_29_gram374 : Tree 12 := .close 16 0x874184908190981091749783807387a1983084a78173807387a187a3a3717031
private theorem box27686_29_gram374_checked : box27686_29_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram373_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram374_run (by decide +kernel)

private def box27686_29_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram373_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_29_gram375_run0 : Option (Grid 12) := box27686_29_gram375_run0Rows.map Grid.ofRows
private theorem box27686_29_gram375_run0_eq : (box27686_29_gram373_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371)) = box27686_29_gram375_run0 := by decide +kernel

private theorem box27686_29_gram375_run : box27686_29_gram373_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371) = box27686_29_gram375_run0 :=
  box27686_29_gram375_run0_eq

def box27686_29_gram375 : Tree 12 := .close 10 0x9174978391809840983084a7807387a187a3a371
private theorem box27686_29_gram375_checked : box27686_29_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram373_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram375_run (by decide +kernel)

def box27686_29_gram373 : Tree 12 := .split 1 0xa471 3 7 (-13858654528021) box27686_29_gram374 box27686_29_gram375
private theorem box27686_29_gram373_checked : box27686_29_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram372_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram373_run box27686_29_gram373_left_eq box27686_29_gram373_right_eq box27686_29_gram374_checked box27686_29_gram375_checked

private def box27686_29_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram372_right.bind (run row27686Orientation.signs 17 0x97319174978387a19741981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram376_run0 : Option (Grid 12) := box27686_29_gram376_run0Rows.map Grid.ofRows
private theorem box27686_29_gram376_run0_eq : (box27686_29_gram372_right.bind (run row27686Orientation.signs 17 0x97319174978387a19741981081738073914387a14371437587a375a154a1a471a371)) = box27686_29_gram376_run0 := by decide +kernel

private theorem box27686_29_gram376_run : box27686_29_gram372_right.bind (run row27686Orientation.signs 17 0x97319174978387a19741981081738073914387a14371437587a375a154a1a471a371) = box27686_29_gram376_run0 :=
  box27686_29_gram376_run0_eq

def box27686_29_gram376 : Tree 12 := .close 17 0x97319174978387a19741981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_29_gram376_checked : box27686_29_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram372_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram376_run (by decide +kernel)

def box27686_29_gram372 : Tree 12 := .split 2 0x84717031 1 10 (51827411798673) box27686_29_gram373 box27686_29_gram376
private theorem box27686_29_gram372_checked : box27686_29_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram371_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram372_run box27686_29_gram372_left_eq box27686_29_gram372_right_eq box27686_29_gram373_checked box27686_29_gram376_checked

private def box27686_29_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram371_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_29_gram377_run0 : Option (Grid 12) := box27686_29_gram377_run0Rows.map Grid.ofRows
private theorem box27686_29_gram377_run0_eq : (box27686_29_gram371_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_29_gram377_run0 := by decide +kernel

private theorem box27686_29_gram377_run : box27686_29_gram371_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_29_gram377_run0 :=
  box27686_29_gram377_run0_eq

private def box27686_29_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram377_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram377_left : Option (Grid 12) := box27686_29_gram377_leftRows.map Grid.ofRows
private theorem box27686_29_gram377_left_eq : splitChild? row27686Orientation.signs box27686_29_gram377_run0 0 0 1 10 (51827411798673) false = box27686_29_gram377_left := by decide +kernel

private def box27686_29_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram377_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram377_right : Option (Grid 12) := box27686_29_gram377_rightRows.map Grid.ofRows
private theorem box27686_29_gram377_right_eq : splitChild? row27686Orientation.signs box27686_29_gram377_run0 0 0 1 10 (51827411798673) true = box27686_29_gram377_right := by decide +kernel

private def box27686_29_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram377_left.bind (run row27686Orientation.signs 21 0x8174849387a143917184917481748493978387a1437198408173807387a14381847184a7817387a1a471))).map Grid.toRows)
private def box27686_29_gram378_run0 : Option (Grid 12) := box27686_29_gram378_run0Rows.map Grid.ofRows
private theorem box27686_29_gram378_run0_eq : (box27686_29_gram377_left.bind (run row27686Orientation.signs 21 0x8174849387a143917184917481748493978387a1437198408173807387a14381847184a7817387a1a471)) = box27686_29_gram378_run0 := by decide +kernel

private theorem box27686_29_gram378_run : box27686_29_gram377_left.bind (run row27686Orientation.signs 21 0x8174849387a143917184917481748493978387a1437198408173807387a14381847184a7817387a1a471) = box27686_29_gram378_run0 :=
  box27686_29_gram378_run0_eq

def box27686_29_gram378 : Tree 12 := .close 21 0x8174849387a143917184917481748493978387a1437198408173807387a14381847184a7817387a1a471
private theorem box27686_29_gram378_checked : box27686_29_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram377_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram378_run (by decide +kernel)

private def box27686_29_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram377_right.bind (run row27686Orientation.signs 32 0xa1877184817487a18471874171848174849387a14391847171849174849397839173817387a143918471874197317184917484939783817387a198408173807387a184714371817387a14381847184a7817387a1a471))).map Grid.toRows)
private def box27686_29_gram379_run0 : Option (Grid 12) := box27686_29_gram379_run0Rows.map Grid.ofRows
private theorem box27686_29_gram379_run0_eq : (box27686_29_gram377_right.bind (run row27686Orientation.signs 32 0xa1877184817487a18471874171848174849387a14391847171849174849397839173817387a143918471874197317184917484939783817387a198408173807387a184714371817387a14381847184a7817387a1a471)) = box27686_29_gram379_run0 := by decide +kernel

private def box27686_29_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram379_run0.bind (run row27686Orientation.signs 11 0xa1877184817487a18471874171848174849387a14391))).map Grid.toRows)
private def box27686_29_gram379_run32 : Option (Grid 12) := box27686_29_gram379_run32Rows.map Grid.ofRows
private theorem box27686_29_gram379_run32_eq : (box27686_29_gram379_run0.bind (run row27686Orientation.signs 11 0xa1877184817487a18471874171848174849387a14391)) = box27686_29_gram379_run32 := by decide +kernel

private theorem box27686_29_gram379_run : box27686_29_gram377_right.bind (run row27686Orientation.signs 43 0xa1877184817487a18471874171848174849387a14391847171849174849397839173817387a143918471874197317184917484939783817387a198408173807387a184714371817387a14381847184a7817387a1a471) = box27686_29_gram379_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa1877184817487a18471874171848174849387a14391847171849174849397839173817387a143918471874197317184917484939783817387a198408173807387a184714371817387a14381847184a7817387a1a471 box27686_29_gram379_run0_eq (box27686_29_gram379_run32_eq)

def box27686_29_gram379 : Tree 12 := .close 43 0xa1877184817487a18471874171848174849387a14391847171849174849397839173817387a143918471874197317184917484939783817387a198408173807387a184714371817387a14381847184a7817387a1a471
private theorem box27686_29_gram379_checked : box27686_29_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram377_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram379_run (by decide +kernel)

def box27686_29_gram377 : Tree 12 := .split 3 0x87a3a3717031 1 10 (51827411798673) box27686_29_gram378 box27686_29_gram379
private theorem box27686_29_gram377_checked : box27686_29_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram377_run box27686_29_gram377_left_eq box27686_29_gram377_right_eq box27686_29_gram378_checked box27686_29_gram379_checked

def box27686_29_gram371 : Tree 12 := .split 0 0x0 1 7 (-96827986068340) box27686_29_gram372 box27686_29_gram377
private theorem box27686_29_gram371_checked : box27686_29_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram371_run box27686_29_gram371_left_eq box27686_29_gram371_right_eq box27686_29_gram372_checked box27686_29_gram377_checked

private theorem box27686_29_gram380_run : box27686_29_gram370_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram370_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram370_right

private def box27686_29_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram370_right 0 0 1 7 (-96827986068340) false).map Grid.toRows)
private def box27686_29_gram380_left : Option (Grid 12) := box27686_29_gram380_leftRows.map Grid.ofRows
private theorem box27686_29_gram380_left_eq : splitChild? row27686Orientation.signs box27686_29_gram370_right 0 0 1 7 (-96827986068340) false = box27686_29_gram380_left := by decide +kernel

private def box27686_29_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram370_right 0 0 1 7 (-96827986068340) true).map Grid.toRows)
private def box27686_29_gram380_right : Option (Grid 12) := box27686_29_gram380_rightRows.map Grid.ofRows
private theorem box27686_29_gram380_right_eq : splitChild? row27686Orientation.signs box27686_29_gram370_right 0 0 1 7 (-96827986068340) true = box27686_29_gram380_right := by decide +kernel

private theorem box27686_29_gram381_run : box27686_29_gram380_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram380_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram380_left

private def box27686_29_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram380_left 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram381_left : Option (Grid 12) := box27686_29_gram381_leftRows.map Grid.ofRows
private theorem box27686_29_gram381_left_eq : splitChild? row27686Orientation.signs box27686_29_gram380_left 0 0 1 10 (51827411798673) false = box27686_29_gram381_left := by decide +kernel

private def box27686_29_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram380_left 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram381_right : Option (Grid 12) := box27686_29_gram381_rightRows.map Grid.ofRows
private theorem box27686_29_gram381_right_eq : splitChild? row27686Orientation.signs box27686_29_gram380_left 0 0 1 10 (51827411798673) true = box27686_29_gram381_right := by decide +kernel

private theorem box27686_29_gram382_run : box27686_29_gram381_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram381_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram381_left

private def box27686_29_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram381_left 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram382_left : Option (Grid 12) := box27686_29_gram382_leftRows.map Grid.ofRows
private theorem box27686_29_gram382_left_eq : splitChild? row27686Orientation.signs box27686_29_gram381_left 0 0 3 7 (9634827184666) false = box27686_29_gram382_left := by decide +kernel

private def box27686_29_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram381_left 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram382_right : Option (Grid 12) := box27686_29_gram382_rightRows.map Grid.ofRows
private theorem box27686_29_gram382_right_eq : splitChild? row27686Orientation.signs box27686_29_gram381_left 0 0 3 7 (9634827184666) true = box27686_29_gram382_right := by decide +kernel

private def box27686_29_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram382_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram383_run0 : Option (Grid 12) := box27686_29_gram383_run0Rows.map Grid.ofRows
private theorem box27686_29_gram383_run0_eq : (box27686_29_gram382_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_29_gram383_run0 := by decide +kernel

private theorem box27686_29_gram383_run : box27686_29_gram382_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_29_gram383_run0 :=
  box27686_29_gram383_run0_eq

def box27686_29_gram383 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_29_gram383_checked : box27686_29_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram382_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram383_run (by decide +kernel)

private def box27686_29_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram382_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram384_run0 : Option (Grid 12) := box27686_29_gram384_run0Rows.map Grid.ofRows
private theorem box27686_29_gram384_run0_eq : (box27686_29_gram382_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_29_gram384_run0 := by decide +kernel

private theorem box27686_29_gram384_run : box27686_29_gram382_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_29_gram384_run0 :=
  box27686_29_gram384_run0_eq

def box27686_29_gram384 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_29_gram384_checked : box27686_29_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram384_run (by decide +kernel)

def box27686_29_gram382 : Tree 12 := .split 0 0x0 3 7 (9634827184666) box27686_29_gram383 box27686_29_gram384
private theorem box27686_29_gram382_checked : box27686_29_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram382_run box27686_29_gram382_left_eq box27686_29_gram382_right_eq box27686_29_gram383_checked box27686_29_gram384_checked

private def box27686_29_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram381_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_29_gram385_run0 : Option (Grid 12) := box27686_29_gram385_run0Rows.map Grid.ofRows
private theorem box27686_29_gram385_run0_eq : (box27686_29_gram381_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_29_gram385_run0 := by decide +kernel

private theorem box27686_29_gram385_run : box27686_29_gram381_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_29_gram385_run0 :=
  box27686_29_gram385_run0_eq

private def box27686_29_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram385_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram385_left : Option (Grid 12) := box27686_29_gram385_leftRows.map Grid.ofRows
private theorem box27686_29_gram385_left_eq : splitChild? row27686Orientation.signs box27686_29_gram385_run0 0 0 3 7 (9634827184666) false = box27686_29_gram385_left := by decide +kernel

private def box27686_29_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram385_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram385_right : Option (Grid 12) := box27686_29_gram385_rightRows.map Grid.ofRows
private theorem box27686_29_gram385_right_eq : splitChild? row27686Orientation.signs box27686_29_gram385_run0 0 0 3 7 (9634827184666) true = box27686_29_gram385_right := by decide +kernel

private def box27686_29_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram385_left.bind (run row27686Orientation.signs 12 0x91749783918098108073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_29_gram386_run0 : Option (Grid 12) := box27686_29_gram386_run0Rows.map Grid.ofRows
private theorem box27686_29_gram386_run0_eq : (box27686_29_gram385_left.bind (run row27686Orientation.signs 12 0x91749783918098108073914387a14371437587a3a3717031)) = box27686_29_gram386_run0 := by decide +kernel

private theorem box27686_29_gram386_run : box27686_29_gram385_left.bind (run row27686Orientation.signs 12 0x91749783918098108073914387a14371437587a3a3717031) = box27686_29_gram386_run0 :=
  box27686_29_gram386_run0_eq

def box27686_29_gram386 : Tree 12 := .close 12 0x91749783918098108073914387a14371437587a3a3717031
private theorem box27686_29_gram386_checked : box27686_29_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram385_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram386_run (by decide +kernel)

private def box27686_29_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram385_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram387_run0 : Option (Grid 12) := box27686_29_gram387_run0Rows.map Grid.ofRows
private theorem box27686_29_gram387_run0_eq : (box27686_29_gram385_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_29_gram387_run0 := by decide +kernel

private theorem box27686_29_gram387_run : box27686_29_gram385_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_29_gram387_run0 :=
  box27686_29_gram387_run0_eq

def box27686_29_gram387 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_29_gram387_checked : box27686_29_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram385_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram387_run (by decide +kernel)

def box27686_29_gram385 : Tree 12 := .split 3 0x75a154a1a471 3 7 (9634827184666) box27686_29_gram386 box27686_29_gram387
private theorem box27686_29_gram385_checked : box27686_29_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram381_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram385_run box27686_29_gram385_left_eq box27686_29_gram385_right_eq box27686_29_gram386_checked box27686_29_gram387_checked

def box27686_29_gram381 : Tree 12 := .split 0 0x0 1 10 (51827411798673) box27686_29_gram382 box27686_29_gram385
private theorem box27686_29_gram381_checked : box27686_29_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram380_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram381_run box27686_29_gram381_left_eq box27686_29_gram381_right_eq box27686_29_gram382_checked box27686_29_gram385_checked

private def box27686_29_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram380_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031))).map Grid.toRows)
private def box27686_29_gram388_run0 : Option (Grid 12) := box27686_29_gram388_run0Rows.map Grid.ofRows
private theorem box27686_29_gram388_run0_eq : (box27686_29_gram380_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031)) = box27686_29_gram388_run0 := by decide +kernel

private theorem box27686_29_gram388_run : box27686_29_gram380_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031) = box27686_29_gram388_run0 :=
  box27686_29_gram388_run0_eq

private def box27686_29_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram388_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram388_left : Option (Grid 12) := box27686_29_gram388_leftRows.map Grid.ofRows
private theorem box27686_29_gram388_left_eq : splitChild? row27686Orientation.signs box27686_29_gram388_run0 0 0 1 10 (51827411798673) false = box27686_29_gram388_left := by decide +kernel

private def box27686_29_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram388_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram388_right : Option (Grid 12) := box27686_29_gram388_rightRows.map Grid.ofRows
private theorem box27686_29_gram388_right_eq : splitChild? row27686Orientation.signs box27686_29_gram388_run0 0 0 1 10 (51827411798673) true = box27686_29_gram388_right := by decide +kernel

private def box27686_29_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram388_left.bind (run row27686Orientation.signs 12 0x97319174978387a197419180984084a78173807387a1a471))).map Grid.toRows)
private def box27686_29_gram389_run0 : Option (Grid 12) := box27686_29_gram389_run0Rows.map Grid.ofRows
private theorem box27686_29_gram389_run0_eq : (box27686_29_gram388_left.bind (run row27686Orientation.signs 12 0x97319174978387a197419180984084a78173807387a1a471)) = box27686_29_gram389_run0 := by decide +kernel

private theorem box27686_29_gram389_run : box27686_29_gram388_left.bind (run row27686Orientation.signs 12 0x97319174978387a197419180984084a78173807387a1a471) = box27686_29_gram389_run0 :=
  box27686_29_gram389_run0_eq

def box27686_29_gram389 : Tree 12 := .close 12 0x97319174978387a197419180984084a78173807387a1a471
private theorem box27686_29_gram389_checked : box27686_29_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram388_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram389_run (by decide +kernel)

private def box27686_29_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram388_right.bind (run row27686Orientation.signs 29 0xa981a97197318190981071949174978390839173807387a1809191809810917497838173807387a19840983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_29_gram390_run0 : Option (Grid 12) := box27686_29_gram390_run0Rows.map Grid.ofRows
private theorem box27686_29_gram390_run0_eq : (box27686_29_gram388_right.bind (run row27686Orientation.signs 29 0xa981a97197318190981071949174978390839173807387a1809191809810917497838173807387a19840983084a78173807387a187a3a471a371)) = box27686_29_gram390_run0 := by decide +kernel

private theorem box27686_29_gram390_run : box27686_29_gram388_right.bind (run row27686Orientation.signs 29 0xa981a97197318190981071949174978390839173807387a1809191809810917497838173807387a19840983084a78173807387a187a3a471a371) = box27686_29_gram390_run0 :=
  box27686_29_gram390_run0_eq

def box27686_29_gram390 : Tree 12 := .close 29 0xa981a97197318190981071949174978390839173807387a1809191809810917497838173807387a19840983084a78173807387a187a3a471a371
private theorem box27686_29_gram390_checked : box27686_29_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram388_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram390_run (by decide +kernel)

def box27686_29_gram388 : Tree 12 := .split 4 0x87a38471a3717031 1 10 (51827411798673) box27686_29_gram389 box27686_29_gram390
private theorem box27686_29_gram388_checked : box27686_29_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram380_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram388_run box27686_29_gram388_left_eq box27686_29_gram388_right_eq box27686_29_gram389_checked box27686_29_gram390_checked

def box27686_29_gram380 : Tree 12 := .split 0 0x0 1 7 (-96827986068340) box27686_29_gram381 box27686_29_gram388
private theorem box27686_29_gram380_checked : box27686_29_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram370_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram380_run box27686_29_gram380_left_eq box27686_29_gram380_right_eq box27686_29_gram381_checked box27686_29_gram388_checked

def box27686_29_gram370 : Tree 12 := .split 0 0x0 3 7 (-2111913671677) box27686_29_gram371 box27686_29_gram380
theorem box27686_29_gram370_checked : box27686_29_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram369_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram370_run box27686_29_gram370_left_eq box27686_29_gram370_right_eq box27686_29_gram371_checked box27686_29_gram380_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
