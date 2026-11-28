module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram366_run : box27686_30_gram365_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram365_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram365_left

private def box27686_30_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram365_left 0 0 3 7 (-1654642292265) false).map Grid.toRows)
private def box27686_30_gram366_left : Option (Grid 12) := box27686_30_gram366_leftRows.map Grid.ofRows
private theorem box27686_30_gram366_left_eq : splitChild? row27686Orientation.signs box27686_30_gram365_left 0 0 3 7 (-1654642292265) false = box27686_30_gram366_left := by decide +kernel

private def box27686_30_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram365_left 0 0 3 7 (-1654642292265) true).map Grid.toRows)
private def box27686_30_gram366_right : Option (Grid 12) := box27686_30_gram366_rightRows.map Grid.ofRows
private theorem box27686_30_gram366_right_eq : splitChild? row27686Orientation.signs box27686_30_gram365_left 0 0 3 7 (-1654642292265) true = box27686_30_gram366_right := by decide +kernel

private theorem box27686_30_gram367_run : box27686_30_gram366_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram366_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram366_left

private def box27686_30_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram366_left 0 0 1 7 (-97240534856991) false).map Grid.toRows)
private def box27686_30_gram367_left : Option (Grid 12) := box27686_30_gram367_leftRows.map Grid.ofRows
private theorem box27686_30_gram367_left_eq : splitChild? row27686Orientation.signs box27686_30_gram366_left 0 0 1 7 (-97240534856991) false = box27686_30_gram367_left := by decide +kernel

private def box27686_30_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram366_left 0 0 1 7 (-97240534856991) true).map Grid.toRows)
private def box27686_30_gram367_right : Option (Grid 12) := box27686_30_gram367_rightRows.map Grid.ofRows
private theorem box27686_30_gram367_right_eq : splitChild? row27686Orientation.signs box27686_30_gram366_left 0 0 1 7 (-97240534856991) true = box27686_30_gram367_right := by decide +kernel

private def box27686_30_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram367_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_30_gram368_run0 : Option (Grid 12) := box27686_30_gram368_run0Rows.map Grid.ofRows
private theorem box27686_30_gram368_run0_eq : (box27686_30_gram367_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_30_gram368_run0 := by decide +kernel

private theorem box27686_30_gram368_run : box27686_30_gram367_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_30_gram368_run0 :=
  box27686_30_gram368_run0_eq

private def box27686_30_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram368_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram368_left : Option (Grid 12) := box27686_30_gram368_leftRows.map Grid.ofRows
private theorem box27686_30_gram368_left_eq : splitChild? row27686Orientation.signs box27686_30_gram368_run0 0 0 1 10 (52331092921398) false = box27686_30_gram368_left := by decide +kernel

private def box27686_30_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram368_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram368_right : Option (Grid 12) := box27686_30_gram368_rightRows.map Grid.ofRows
private theorem box27686_30_gram368_right_eq : splitChild? row27686Orientation.signs box27686_30_gram368_run0 0 0 1 10 (52331092921398) true = box27686_30_gram368_right := by decide +kernel

private def box27686_30_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram368_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_30_gram369_run0 : Option (Grid 12) := box27686_30_gram369_run0Rows.map Grid.ofRows
private theorem box27686_30_gram369_run0_eq : (box27686_30_gram368_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_30_gram369_run0 := by decide +kernel

private theorem box27686_30_gram369_run : box27686_30_gram368_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_30_gram369_run0 :=
  box27686_30_gram369_run0_eq

private def box27686_30_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram369_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram369_left : Option (Grid 12) := box27686_30_gram369_leftRows.map Grid.ofRows
private theorem box27686_30_gram369_left_eq : splitChild? row27686Orientation.signs box27686_30_gram369_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram369_left := by decide +kernel

private def box27686_30_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram369_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram369_right : Option (Grid 12) := box27686_30_gram369_rightRows.map Grid.ofRows
private theorem box27686_30_gram369_right_eq : splitChild? row27686Orientation.signs box27686_30_gram369_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram369_right := by decide +kernel

private def box27686_30_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram369_left.bind (run row27686Orientation.signs 20 0x87418490819098108094917484939783807387a184a14381983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram370_run0 : Option (Grid 12) := box27686_30_gram370_run0Rows.map Grid.ofRows
private theorem box27686_30_gram370_run0_eq : (box27686_30_gram369_left.bind (run row27686Orientation.signs 20 0x87418490819098108094917484939783807387a184a14381983084a78173807387a187a3a3717031)) = box27686_30_gram370_run0 := by decide +kernel

private theorem box27686_30_gram370_run : box27686_30_gram369_left.bind (run row27686Orientation.signs 20 0x87418490819098108094917484939783807387a184a14381983084a78173807387a187a3a3717031) = box27686_30_gram370_run0 :=
  box27686_30_gram370_run0_eq

def box27686_30_gram370 : Tree 12 := .close 20 0x87418490819098108094917484939783807387a184a14381983084a78173807387a187a3a3717031
private theorem box27686_30_gram370_checked : box27686_30_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram370_run (by decide +kernel)

private def box27686_30_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram369_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_30_gram371_run0 : Option (Grid 12) := box27686_30_gram371_run0Rows.map Grid.ofRows
private theorem box27686_30_gram371_run0_eq : (box27686_30_gram369_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371)) = box27686_30_gram371_run0 := by decide +kernel

private theorem box27686_30_gram371_run : box27686_30_gram369_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371) = box27686_30_gram371_run0 :=
  box27686_30_gram371_run0_eq

def box27686_30_gram371 : Tree 12 := .close 10 0x9174978391809840983084a7807387a187a3a371
private theorem box27686_30_gram371_checked : box27686_30_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram369_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram371_run (by decide +kernel)

def box27686_30_gram369 : Tree 12 := .split 1 0xa471 3 7 (-13386241291612) box27686_30_gram370 box27686_30_gram371
private theorem box27686_30_gram369_checked : box27686_30_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram368_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram369_run box27686_30_gram369_left_eq box27686_30_gram369_right_eq box27686_30_gram370_checked box27686_30_gram371_checked

private def box27686_30_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram368_right.bind (run row27686Orientation.signs 21 0x9731718491748493978387a184a1981084a78173807387a187a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram372_run0 : Option (Grid 12) := box27686_30_gram372_run0Rows.map Grid.ofRows
private theorem box27686_30_gram372_run0_eq : (box27686_30_gram368_right.bind (run row27686Orientation.signs 21 0x9731718491748493978387a184a1981084a78173807387a187a39741a34191434371437575a154a1a471)) = box27686_30_gram372_run0 := by decide +kernel

private theorem box27686_30_gram372_run : box27686_30_gram368_right.bind (run row27686Orientation.signs 21 0x9731718491748493978387a184a1981084a78173807387a187a39741a34191434371437575a154a1a471) = box27686_30_gram372_run0 :=
  box27686_30_gram372_run0_eq

def box27686_30_gram372 : Tree 12 := .close 21 0x9731718491748493978387a184a1981084a78173807387a187a39741a34191434371437575a154a1a471
private theorem box27686_30_gram372_checked : box27686_30_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram368_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram372_run (by decide +kernel)

def box27686_30_gram368 : Tree 12 := .split 2 0x84717031 1 10 (52331092921398) box27686_30_gram369 box27686_30_gram372
private theorem box27686_30_gram368_checked : box27686_30_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram367_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram368_run box27686_30_gram368_left_eq box27686_30_gram368_right_eq box27686_30_gram369_checked box27686_30_gram372_checked

private def box27686_30_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram367_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_30_gram373_run0 : Option (Grid 12) := box27686_30_gram373_run0Rows.map Grid.ofRows
private theorem box27686_30_gram373_run0_eq : (box27686_30_gram367_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_30_gram373_run0 := by decide +kernel

private theorem box27686_30_gram373_run : box27686_30_gram367_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_30_gram373_run0 :=
  box27686_30_gram373_run0_eq

private def box27686_30_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram373_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram373_left : Option (Grid 12) := box27686_30_gram373_leftRows.map Grid.ofRows
private theorem box27686_30_gram373_left_eq : splitChild? row27686Orientation.signs box27686_30_gram373_run0 0 0 1 10 (52331092921398) false = box27686_30_gram373_left := by decide +kernel

private def box27686_30_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram373_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram373_right : Option (Grid 12) := box27686_30_gram373_rightRows.map Grid.ofRows
private theorem box27686_30_gram373_right_eq : splitChild? row27686Orientation.signs box27686_30_gram373_run0 0 0 1 10 (52331092921398) true = box27686_30_gram373_right := by decide +kernel

private def box27686_30_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram373_left.bind (run row27686Orientation.signs 25 0x9187719491749873917387a197317184917481748493978387a18471437198408173807387a14381847184a7817387a1a471))).map Grid.toRows)
private def box27686_30_gram374_run0 : Option (Grid 12) := box27686_30_gram374_run0Rows.map Grid.ofRows
private theorem box27686_30_gram374_run0_eq : (box27686_30_gram373_left.bind (run row27686Orientation.signs 25 0x9187719491749873917387a197317184917481748493978387a18471437198408173807387a14381847184a7817387a1a471)) = box27686_30_gram374_run0 := by decide +kernel

private theorem box27686_30_gram374_run : box27686_30_gram373_left.bind (run row27686Orientation.signs 25 0x9187719491749873917387a197317184917481748493978387a18471437198408173807387a14381847184a7817387a1a471) = box27686_30_gram374_run0 :=
  box27686_30_gram374_run0_eq

def box27686_30_gram374 : Tree 12 := .close 25 0x9187719491749873917387a197317184917481748493978387a18471437198408173807387a14381847184a7817387a1a471
private theorem box27686_30_gram374_checked : box27686_30_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram373_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram374_run (by decide +kernel)

private def box27686_30_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram373_right.bind (run row27686Orientation.signs 32 0x71a881a771848174849387a143918471874171849174817484939783917387a14391847171849174817484939783917387a143917194917497839173817387a1973191749783817387a1984084718173807387a184a7817387a1a471))).map Grid.toRows)
private def box27686_30_gram375_run0 : Option (Grid 12) := box27686_30_gram375_run0Rows.map Grid.ofRows
private theorem box27686_30_gram375_run0_eq : (box27686_30_gram373_right.bind (run row27686Orientation.signs 32 0x71a881a771848174849387a143918471874171849174817484939783917387a14391847171849174817484939783917387a143917194917497839173817387a1973191749783817387a1984084718173807387a184a7817387a1a471)) = box27686_30_gram375_run0 := by decide +kernel

private def box27686_30_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram375_run0.bind (run row27686Orientation.signs 14 0x71a881a771848174849387a143918471874171849174817484939783))).map Grid.toRows)
private def box27686_30_gram375_run32 : Option (Grid 12) := box27686_30_gram375_run32Rows.map Grid.ofRows
private theorem box27686_30_gram375_run32_eq : (box27686_30_gram375_run0.bind (run row27686Orientation.signs 14 0x71a881a771848174849387a143918471874171849174817484939783)) = box27686_30_gram375_run32 := by decide +kernel

private theorem box27686_30_gram375_run : box27686_30_gram373_right.bind (run row27686Orientation.signs 46 0x71a881a771848174849387a143918471874171849174817484939783917387a14391847171849174817484939783917387a143917194917497839173817387a1973191749783817387a1984084718173807387a184a7817387a1a471) = box27686_30_gram375_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x71a881a771848174849387a143918471874171849174817484939783917387a14391847171849174817484939783917387a143917194917497839173817387a1973191749783817387a1984084718173807387a184a7817387a1a471 box27686_30_gram375_run0_eq (box27686_30_gram375_run32_eq)

def box27686_30_gram375 : Tree 12 := .close 46 0x71a881a771848174849387a143918471874171849174817484939783917387a14391847171849174817484939783917387a143917194917497839173817387a1973191749783817387a1984084718173807387a184a7817387a1a471
private theorem box27686_30_gram375_checked : box27686_30_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram373_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram375_run (by decide +kernel)

def box27686_30_gram373 : Tree 12 := .split 3 0x87a3a3717031 1 10 (52331092921398) box27686_30_gram374 box27686_30_gram375
private theorem box27686_30_gram373_checked : box27686_30_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram367_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram373_run box27686_30_gram373_left_eq box27686_30_gram373_right_eq box27686_30_gram374_checked box27686_30_gram375_checked

def box27686_30_gram367 : Tree 12 := .split 0 0x0 1 7 (-97240534856991) box27686_30_gram368 box27686_30_gram373
private theorem box27686_30_gram367_checked : box27686_30_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram366_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram367_run box27686_30_gram367_left_eq box27686_30_gram367_right_eq box27686_30_gram368_checked box27686_30_gram373_checked

private theorem box27686_30_gram376_run : box27686_30_gram366_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram366_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram366_right

private def box27686_30_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram366_right 0 0 1 7 (-97240534856991) false).map Grid.toRows)
private def box27686_30_gram376_left : Option (Grid 12) := box27686_30_gram376_leftRows.map Grid.ofRows
private theorem box27686_30_gram376_left_eq : splitChild? row27686Orientation.signs box27686_30_gram366_right 0 0 1 7 (-97240534856991) false = box27686_30_gram376_left := by decide +kernel

private def box27686_30_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram366_right 0 0 1 7 (-97240534856991) true).map Grid.toRows)
private def box27686_30_gram376_right : Option (Grid 12) := box27686_30_gram376_rightRows.map Grid.ofRows
private theorem box27686_30_gram376_right_eq : splitChild? row27686Orientation.signs box27686_30_gram366_right 0 0 1 7 (-97240534856991) true = box27686_30_gram376_right := by decide +kernel

private theorem box27686_30_gram377_run : box27686_30_gram376_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram376_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram376_left

private def box27686_30_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram376_left 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram377_left : Option (Grid 12) := box27686_30_gram377_leftRows.map Grid.ofRows
private theorem box27686_30_gram377_left_eq : splitChild? row27686Orientation.signs box27686_30_gram376_left 0 0 1 10 (52331092921398) false = box27686_30_gram377_left := by decide +kernel

private def box27686_30_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram376_left 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram377_right : Option (Grid 12) := box27686_30_gram377_rightRows.map Grid.ofRows
private theorem box27686_30_gram377_right_eq : splitChild? row27686Orientation.signs box27686_30_gram376_left 0 0 1 10 (52331092921398) true = box27686_30_gram377_right := by decide +kernel

private theorem box27686_30_gram378_run : box27686_30_gram377_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram377_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram377_left

private def box27686_30_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram377_left 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram378_left : Option (Grid 12) := box27686_30_gram378_leftRows.map Grid.ofRows
private theorem box27686_30_gram378_left_eq : splitChild? row27686Orientation.signs box27686_30_gram377_left 0 0 3 7 (10076956707081) false = box27686_30_gram378_left := by decide +kernel

private def box27686_30_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram377_left 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram378_right : Option (Grid 12) := box27686_30_gram378_rightRows.map Grid.ofRows
private theorem box27686_30_gram378_right_eq : splitChild? row27686Orientation.signs box27686_30_gram377_left 0 0 3 7 (10076956707081) true = box27686_30_gram378_right := by decide +kernel

private def box27686_30_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram378_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram379_run0 : Option (Grid 12) := box27686_30_gram379_run0Rows.map Grid.ofRows
private theorem box27686_30_gram379_run0_eq : (box27686_30_gram378_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_30_gram379_run0 := by decide +kernel

private theorem box27686_30_gram379_run : box27686_30_gram378_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_30_gram379_run0 :=
  box27686_30_gram379_run0_eq

def box27686_30_gram379 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_30_gram379_checked : box27686_30_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram379_run (by decide +kernel)

private def box27686_30_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram378_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram380_run0 : Option (Grid 12) := box27686_30_gram380_run0Rows.map Grid.ofRows
private theorem box27686_30_gram380_run0_eq : (box27686_30_gram378_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_30_gram380_run0 := by decide +kernel

private theorem box27686_30_gram380_run : box27686_30_gram378_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_30_gram380_run0 :=
  box27686_30_gram380_run0_eq

def box27686_30_gram380 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_30_gram380_checked : box27686_30_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram378_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram380_run (by decide +kernel)

def box27686_30_gram378 : Tree 12 := .split 0 0x0 3 7 (10076956707081) box27686_30_gram379 box27686_30_gram380
private theorem box27686_30_gram378_checked : box27686_30_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram377_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram378_run box27686_30_gram378_left_eq box27686_30_gram378_right_eq box27686_30_gram379_checked box27686_30_gram380_checked

private def box27686_30_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram377_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_30_gram381_run0 : Option (Grid 12) := box27686_30_gram381_run0Rows.map Grid.ofRows
private theorem box27686_30_gram381_run0_eq : (box27686_30_gram377_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_30_gram381_run0 := by decide +kernel

private theorem box27686_30_gram381_run : box27686_30_gram377_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_30_gram381_run0 :=
  box27686_30_gram381_run0_eq

private def box27686_30_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram381_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram381_left : Option (Grid 12) := box27686_30_gram381_leftRows.map Grid.ofRows
private theorem box27686_30_gram381_left_eq : splitChild? row27686Orientation.signs box27686_30_gram381_run0 0 0 3 7 (10076956707081) false = box27686_30_gram381_left := by decide +kernel

private def box27686_30_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram381_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram381_right : Option (Grid 12) := box27686_30_gram381_rightRows.map Grid.ofRows
private theorem box27686_30_gram381_right_eq : splitChild? row27686Orientation.signs box27686_30_gram381_run0 0 0 3 7 (10076956707081) true = box27686_30_gram381_right := by decide +kernel

private def box27686_30_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram381_left.bind (run row27686Orientation.signs 13 0x917497839871974191808073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_30_gram382_run0 : Option (Grid 12) := box27686_30_gram382_run0Rows.map Grid.ofRows
private theorem box27686_30_gram382_run0_eq : (box27686_30_gram381_left.bind (run row27686Orientation.signs 13 0x917497839871974191808073914387a14371437587a3a3717031)) = box27686_30_gram382_run0 := by decide +kernel

private theorem box27686_30_gram382_run : box27686_30_gram381_left.bind (run row27686Orientation.signs 13 0x917497839871974191808073914387a14371437587a3a3717031) = box27686_30_gram382_run0 :=
  box27686_30_gram382_run0_eq

def box27686_30_gram382 : Tree 12 := .close 13 0x917497839871974191808073914387a14371437587a3a3717031
private theorem box27686_30_gram382_checked : box27686_30_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram381_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram382_run (by decide +kernel)

private def box27686_30_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram381_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram383_run0 : Option (Grid 12) := box27686_30_gram383_run0Rows.map Grid.ofRows
private theorem box27686_30_gram383_run0_eq : (box27686_30_gram381_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_30_gram383_run0 := by decide +kernel

private theorem box27686_30_gram383_run : box27686_30_gram381_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_30_gram383_run0 :=
  box27686_30_gram383_run0_eq

def box27686_30_gram383 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_30_gram383_checked : box27686_30_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram381_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram383_run (by decide +kernel)

def box27686_30_gram381 : Tree 12 := .split 3 0x75a154a1a471 3 7 (10076956707081) box27686_30_gram382 box27686_30_gram383
private theorem box27686_30_gram381_checked : box27686_30_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram377_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram381_run box27686_30_gram381_left_eq box27686_30_gram381_right_eq box27686_30_gram382_checked box27686_30_gram383_checked

def box27686_30_gram377 : Tree 12 := .split 0 0x0 1 10 (52331092921398) box27686_30_gram378 box27686_30_gram381
private theorem box27686_30_gram377_checked : box27686_30_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram376_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram377_run box27686_30_gram377_left_eq box27686_30_gram377_right_eq box27686_30_gram378_checked box27686_30_gram381_checked

private def box27686_30_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram376_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_30_gram384_run0 : Option (Grid 12) := box27686_30_gram384_run0Rows.map Grid.ofRows
private theorem box27686_30_gram384_run0_eq : (box27686_30_gram376_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_30_gram384_run0 := by decide +kernel

private theorem box27686_30_gram384_run : box27686_30_gram376_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_30_gram384_run0 :=
  box27686_30_gram384_run0_eq

private def box27686_30_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram384_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram384_left : Option (Grid 12) := box27686_30_gram384_leftRows.map Grid.ofRows
private theorem box27686_30_gram384_left_eq : splitChild? row27686Orientation.signs box27686_30_gram384_run0 0 0 1 10 (52331092921398) false = box27686_30_gram384_left := by decide +kernel

private def box27686_30_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram384_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram384_right : Option (Grid 12) := box27686_30_gram384_rightRows.map Grid.ofRows
private theorem box27686_30_gram384_right_eq : splitChild? row27686Orientation.signs box27686_30_gram384_run0 0 0 1 10 (52331092921398) true = box27686_30_gram384_right := by decide +kernel

private def box27686_30_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram384_left.bind (run row27686Orientation.signs 14 0x97319174978387a197419180984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_30_gram385_run0 : Option (Grid 12) := box27686_30_gram385_run0Rows.map Grid.ofRows
private theorem box27686_30_gram385_run0_eq : (box27686_30_gram384_left.bind (run row27686Orientation.signs 14 0x97319174978387a197419180984084a78173807387a187a3a471a371)) = box27686_30_gram385_run0 := by decide +kernel

private theorem box27686_30_gram385_run : box27686_30_gram384_left.bind (run row27686Orientation.signs 14 0x97319174978387a197419180984084a78173807387a187a3a471a371) = box27686_30_gram385_run0 :=
  box27686_30_gram385_run0_eq

def box27686_30_gram385 : Tree 12 := .close 14 0x97319174978387a197419180984084a78173807387a187a3a471a371
private theorem box27686_30_gram385_checked : box27686_30_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram384_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram385_run (by decide +kernel)

private def box27686_30_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram384_right.bind (run row27686Orientation.signs 30 0x7193978387a173918190981071949174978390839173807387a1809191809810917497838173807387a19840983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_30_gram386_run0 : Option (Grid 12) := box27686_30_gram386_run0Rows.map Grid.ofRows
private theorem box27686_30_gram386_run0_eq : (box27686_30_gram384_right.bind (run row27686Orientation.signs 30 0x7193978387a173918190981071949174978390839173807387a1809191809810917497838173807387a19840983084a78173807387a187a3a471a371)) = box27686_30_gram386_run0 := by decide +kernel

private theorem box27686_30_gram386_run : box27686_30_gram384_right.bind (run row27686Orientation.signs 30 0x7193978387a173918190981071949174978390839173807387a1809191809810917497838173807387a19840983084a78173807387a187a3a471a371) = box27686_30_gram386_run0 :=
  box27686_30_gram386_run0_eq

def box27686_30_gram386 : Tree 12 := .close 30 0x7193978387a173918190981071949174978390839173807387a1809191809810917497838173807387a19840983084a78173807387a187a3a471a371
private theorem box27686_30_gram386_checked : box27686_30_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram384_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram386_run (by decide +kernel)

def box27686_30_gram384 : Tree 12 := .split 2 0x84717031 1 10 (52331092921398) box27686_30_gram385 box27686_30_gram386
private theorem box27686_30_gram384_checked : box27686_30_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram376_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram384_run box27686_30_gram384_left_eq box27686_30_gram384_right_eq box27686_30_gram385_checked box27686_30_gram386_checked

def box27686_30_gram376 : Tree 12 := .split 0 0x0 1 7 (-97240534856991) box27686_30_gram377 box27686_30_gram384
private theorem box27686_30_gram376_checked : box27686_30_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram366_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram376_run box27686_30_gram376_left_eq box27686_30_gram376_right_eq box27686_30_gram377_checked box27686_30_gram384_checked

def box27686_30_gram366 : Tree 12 := .split 0 0x0 3 7 (-1654642292265) box27686_30_gram367 box27686_30_gram376
theorem box27686_30_gram366_checked : box27686_30_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram365_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram366_run box27686_30_gram366_left_eq box27686_30_gram366_right_eq box27686_30_gram367_checked box27686_30_gram376_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
