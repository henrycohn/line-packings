module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram366_run : box27686_27_gram365_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram365_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram365_left

private def box27686_27_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram365_left 0 0 3 7 (-3022811876381) false).map Grid.toRows)
private def box27686_27_gram366_left : Option (Grid 12) := box27686_27_gram366_leftRows.map Grid.ofRows
private theorem box27686_27_gram366_left_eq : splitChild? row27686Orientation.signs box27686_27_gram365_left 0 0 3 7 (-3022811876381) false = box27686_27_gram366_left := by decide +kernel

private def box27686_27_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram365_left 0 0 3 7 (-3022811876381) true).map Grid.toRows)
private def box27686_27_gram366_right : Option (Grid 12) := box27686_27_gram366_rightRows.map Grid.ofRows
private theorem box27686_27_gram366_right_eq : splitChild? row27686Orientation.signs box27686_27_gram365_left 0 0 3 7 (-3022811876381) true = box27686_27_gram366_right := by decide +kernel

private theorem box27686_27_gram367_run : box27686_27_gram366_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram366_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram366_left

private def box27686_27_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram366_left 0 0 1 7 (-96003797649718) false).map Grid.toRows)
private def box27686_27_gram367_left : Option (Grid 12) := box27686_27_gram367_leftRows.map Grid.ofRows
private theorem box27686_27_gram367_left_eq : splitChild? row27686Orientation.signs box27686_27_gram366_left 0 0 1 7 (-96003797649718) false = box27686_27_gram367_left := by decide +kernel

private def box27686_27_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram366_left 0 0 1 7 (-96003797649718) true).map Grid.toRows)
private def box27686_27_gram367_right : Option (Grid 12) := box27686_27_gram367_rightRows.map Grid.ofRows
private theorem box27686_27_gram367_right_eq : splitChild? row27686Orientation.signs box27686_27_gram366_left 0 0 1 7 (-96003797649718) true = box27686_27_gram367_right := by decide +kernel

private def box27686_27_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram367_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram368_run0 : Option (Grid 12) := box27686_27_gram368_run0Rows.map Grid.ofRows
private theorem box27686_27_gram368_run0_eq : (box27686_27_gram367_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram368_run0 := by decide +kernel

private theorem box27686_27_gram368_run : box27686_27_gram367_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram368_run0 :=
  box27686_27_gram368_run0_eq

private def box27686_27_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram368_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram368_left : Option (Grid 12) := box27686_27_gram368_leftRows.map Grid.ofRows
private theorem box27686_27_gram368_left_eq : splitChild? row27686Orientation.signs box27686_27_gram368_run0 0 0 1 10 (50821322375375) false = box27686_27_gram368_left := by decide +kernel

private def box27686_27_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram368_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram368_right : Option (Grid 12) := box27686_27_gram368_rightRows.map Grid.ofRows
private theorem box27686_27_gram368_right_eq : splitChild? row27686Orientation.signs box27686_27_gram368_run0 0 0 1 10 (50821322375375) true = box27686_27_gram368_right := by decide +kernel

private def box27686_27_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram368_left.bind (run row27686Orientation.signs 16 0x8174849098408493807387a184a14381983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_27_gram369_run0 : Option (Grid 12) := box27686_27_gram369_run0Rows.map Grid.ofRows
private theorem box27686_27_gram369_run0_eq : (box27686_27_gram368_left.bind (run row27686Orientation.signs 16 0x8174849098408493807387a184a14381983084a78173807387a187a3a471a371)) = box27686_27_gram369_run0 := by decide +kernel

private theorem box27686_27_gram369_run : box27686_27_gram368_left.bind (run row27686Orientation.signs 16 0x8174849098408493807387a184a14381983084a78173807387a187a3a471a371) = box27686_27_gram369_run0 :=
  box27686_27_gram369_run0_eq

def box27686_27_gram369 : Tree 12 := .close 16 0x8174849098408493807387a184a14381983084a78173807387a187a3a471a371
private theorem box27686_27_gram369_checked : box27686_27_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram368_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram369_run (by decide +kernel)

private def box27686_27_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram368_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram370_run0 : Option (Grid 12) := box27686_27_gram370_run0Rows.map Grid.ofRows
private theorem box27686_27_gram370_run0_eq : (box27686_27_gram368_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371)) = box27686_27_gram370_run0 := by decide +kernel

private theorem box27686_27_gram370_run : box27686_27_gram368_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371) = box27686_27_gram370_run0 :=
  box27686_27_gram370_run0_eq

def box27686_27_gram370 : Tree 12 := .close 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_27_gram370_checked : box27686_27_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram368_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram370_run (by decide +kernel)

def box27686_27_gram368 : Tree 12 := .split 1 0x7031 1 10 (50821322375375) box27686_27_gram369 box27686_27_gram370
private theorem box27686_27_gram368_checked : box27686_27_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram367_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram368_run box27686_27_gram368_left_eq box27686_27_gram368_right_eq box27686_27_gram369_checked box27686_27_gram370_checked

private def box27686_27_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram367_right.bind (run row27686Orientation.signs 32 0x9174849397839173817387a143918741917484939783817387a14391874191748493817387a1439187419731917484939173978397419840981081738073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_27_gram371_run0 : Option (Grid 12) := box27686_27_gram371_run0Rows.map Grid.ofRows
private theorem box27686_27_gram371_run0_eq : (box27686_27_gram367_right.bind (run row27686Orientation.signs 32 0x9174849397839173817387a143918741917484939783817387a14391874191748493817387a1439187419731917484939173978397419840981081738073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031)) = box27686_27_gram371_run0 := by decide +kernel

private def box27686_27_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram371_run0.bind (run row27686Orientation.signs 15 0x9174849397839173817387a143918741917484939783817387a143918741))).map Grid.toRows)
private def box27686_27_gram371_run32 : Option (Grid 12) := box27686_27_gram371_run32Rows.map Grid.ofRows
private theorem box27686_27_gram371_run32_eq : (box27686_27_gram371_run0.bind (run row27686Orientation.signs 15 0x9174849397839173817387a143918741917484939783817387a143918741)) = box27686_27_gram371_run32 := by decide +kernel

private theorem box27686_27_gram371_run : box27686_27_gram367_right.bind (run row27686Orientation.signs 47 0x9174849397839173817387a143918741917484939783817387a14391874191748493817387a1439187419731917484939173978397419840981081738073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031) = box27686_27_gram371_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x9174849397839173817387a143918741917484939783817387a14391874191748493817387a1439187419731917484939173978397419840981081738073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031 box27686_27_gram371_run0_eq (box27686_27_gram371_run32_eq)

private def box27686_27_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram371_run32 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram371_left : Option (Grid 12) := box27686_27_gram371_leftRows.map Grid.ofRows
private theorem box27686_27_gram371_left_eq : splitChild? row27686Orientation.signs box27686_27_gram371_run32 0 0 1 10 (50821322375375) false = box27686_27_gram371_left := by decide +kernel

private def box27686_27_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram371_run32 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram371_right : Option (Grid 12) := box27686_27_gram371_rightRows.map Grid.ofRows
private theorem box27686_27_gram371_right_eq : splitChild? row27686Orientation.signs box27686_27_gram371_run32 0 0 1 10 (50821322375375) true = box27686_27_gram371_right := by decide +kernel

private def box27686_27_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram371_left.bind (run row27686Orientation.signs 5 0xa1877184817487a18741))).map Grid.toRows)
private def box27686_27_gram372_run0 : Option (Grid 12) := box27686_27_gram372_run0Rows.map Grid.ofRows
private theorem box27686_27_gram372_run0_eq : (box27686_27_gram371_left.bind (run row27686Orientation.signs 5 0xa1877184817487a18741)) = box27686_27_gram372_run0 := by decide +kernel

private theorem box27686_27_gram372_run : box27686_27_gram371_left.bind (run row27686Orientation.signs 5 0xa1877184817487a18741) = box27686_27_gram372_run0 :=
  box27686_27_gram372_run0_eq

def box27686_27_gram372 : Tree 12 := .close 5 0xa1877184817487a18741
private theorem box27686_27_gram372_checked : box27686_27_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram371_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram372_run (by decide +kernel)

private def box27686_27_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram371_right.bind (run row27686Orientation.signs 17 0x71a881a771848174849387a14391847187417184917481748493978387a143918471))).map Grid.toRows)
private def box27686_27_gram373_run0 : Option (Grid 12) := box27686_27_gram373_run0Rows.map Grid.ofRows
private theorem box27686_27_gram373_run0_eq : (box27686_27_gram371_right.bind (run row27686Orientation.signs 17 0x71a881a771848174849387a14391847187417184917481748493978387a143918471)) = box27686_27_gram373_run0 := by decide +kernel

private theorem box27686_27_gram373_run : box27686_27_gram371_right.bind (run row27686Orientation.signs 17 0x71a881a771848174849387a14391847187417184917481748493978387a143918471) = box27686_27_gram373_run0 :=
  box27686_27_gram373_run0_eq

def box27686_27_gram373 : Tree 12 := .close 17 0x71a881a771848174849387a14391847187417184917481748493978387a143918471
private theorem box27686_27_gram373_checked : box27686_27_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram371_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram373_run (by decide +kernel)

def box27686_27_gram371 : Tree 12 := .split 47 0x9174849397839173817387a143918741917484939783817387a14391874191748493817387a1439187419731917484939173978397419840981081738073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031 1 10 (50821322375375) box27686_27_gram372 box27686_27_gram373
private theorem box27686_27_gram371_checked : box27686_27_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram367_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram371_run box27686_27_gram371_left_eq box27686_27_gram371_right_eq box27686_27_gram372_checked box27686_27_gram373_checked

def box27686_27_gram367 : Tree 12 := .split 0 0x0 1 7 (-96003797649718) box27686_27_gram368 box27686_27_gram371
private theorem box27686_27_gram367_checked : box27686_27_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram366_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram367_run box27686_27_gram367_left_eq box27686_27_gram367_right_eq box27686_27_gram368_checked box27686_27_gram371_checked

private theorem box27686_27_gram374_run : box27686_27_gram366_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram366_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram366_right

private def box27686_27_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram366_right 0 0 1 7 (-96003797649718) false).map Grid.toRows)
private def box27686_27_gram374_left : Option (Grid 12) := box27686_27_gram374_leftRows.map Grid.ofRows
private theorem box27686_27_gram374_left_eq : splitChild? row27686Orientation.signs box27686_27_gram366_right 0 0 1 7 (-96003797649718) false = box27686_27_gram374_left := by decide +kernel

private def box27686_27_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram366_right 0 0 1 7 (-96003797649718) true).map Grid.toRows)
private def box27686_27_gram374_right : Option (Grid 12) := box27686_27_gram374_rightRows.map Grid.ofRows
private theorem box27686_27_gram374_right_eq : splitChild? row27686Orientation.signs box27686_27_gram366_right 0 0 1 7 (-96003797649718) true = box27686_27_gram374_right := by decide +kernel

private theorem box27686_27_gram375_run : box27686_27_gram374_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram374_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram374_left

private def box27686_27_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram374_left 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram375_left : Option (Grid 12) := box27686_27_gram375_leftRows.map Grid.ofRows
private theorem box27686_27_gram375_left_eq : splitChild? row27686Orientation.signs box27686_27_gram374_left 0 0 1 10 (50821322375375) false = box27686_27_gram375_left := by decide +kernel

private def box27686_27_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram374_left 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram375_right : Option (Grid 12) := box27686_27_gram375_rightRows.map Grid.ofRows
private theorem box27686_27_gram375_right_eq : splitChild? row27686Orientation.signs box27686_27_gram374_left 0 0 1 10 (50821322375375) true = box27686_27_gram375_right := by decide +kernel

private theorem box27686_27_gram376_run : box27686_27_gram375_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram375_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram375_left

private def box27686_27_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram375_left 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram376_left : Option (Grid 12) := box27686_27_gram376_leftRows.map Grid.ofRows
private theorem box27686_27_gram376_left_eq : splitChild? row27686Orientation.signs box27686_27_gram375_left 0 0 3 7 (8754010218727) false = box27686_27_gram376_left := by decide +kernel

private def box27686_27_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram375_left 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram376_right : Option (Grid 12) := box27686_27_gram376_rightRows.map Grid.ofRows
private theorem box27686_27_gram376_right_eq : splitChild? row27686Orientation.signs box27686_27_gram375_left 0 0 3 7 (8754010218727) true = box27686_27_gram376_right := by decide +kernel

private def box27686_27_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram376_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram377_run0 : Option (Grid 12) := box27686_27_gram377_run0Rows.map Grid.ofRows
private theorem box27686_27_gram377_run0_eq : (box27686_27_gram376_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_27_gram377_run0 := by decide +kernel

private theorem box27686_27_gram377_run : box27686_27_gram376_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_27_gram377_run0 :=
  box27686_27_gram377_run0_eq

def box27686_27_gram377 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_27_gram377_checked : box27686_27_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram376_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram377_run (by decide +kernel)

private def box27686_27_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram376_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram378_run0 : Option (Grid 12) := box27686_27_gram378_run0Rows.map Grid.ofRows
private theorem box27686_27_gram378_run0_eq : (box27686_27_gram376_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_27_gram378_run0 := by decide +kernel

private theorem box27686_27_gram378_run : box27686_27_gram376_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_27_gram378_run0 :=
  box27686_27_gram378_run0_eq

def box27686_27_gram378 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_27_gram378_checked : box27686_27_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram376_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram378_run (by decide +kernel)

def box27686_27_gram376 : Tree 12 := .split 0 0x0 3 7 (8754010218727) box27686_27_gram377 box27686_27_gram378
private theorem box27686_27_gram376_checked : box27686_27_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram375_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram376_run box27686_27_gram376_left_eq box27686_27_gram376_right_eq box27686_27_gram377_checked box27686_27_gram378_checked

private def box27686_27_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram375_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_27_gram379_run0 : Option (Grid 12) := box27686_27_gram379_run0Rows.map Grid.ofRows
private theorem box27686_27_gram379_run0_eq : (box27686_27_gram375_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_27_gram379_run0 := by decide +kernel

private theorem box27686_27_gram379_run : box27686_27_gram375_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_27_gram379_run0 :=
  box27686_27_gram379_run0_eq

private def box27686_27_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram379_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram379_left : Option (Grid 12) := box27686_27_gram379_leftRows.map Grid.ofRows
private theorem box27686_27_gram379_left_eq : splitChild? row27686Orientation.signs box27686_27_gram379_run0 0 0 3 7 (8754010218727) false = box27686_27_gram379_left := by decide +kernel

private def box27686_27_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram379_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram379_right : Option (Grid 12) := box27686_27_gram379_rightRows.map Grid.ofRows
private theorem box27686_27_gram379_right_eq : splitChild? row27686Orientation.signs box27686_27_gram379_run0 0 0 3 7 (8754010218727) true = box27686_27_gram379_right := by decide +kernel

private def box27686_27_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram379_left.bind (run row27686Orientation.signs 12 0x91749783918098108073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_27_gram380_run0 : Option (Grid 12) := box27686_27_gram380_run0Rows.map Grid.ofRows
private theorem box27686_27_gram380_run0_eq : (box27686_27_gram379_left.bind (run row27686Orientation.signs 12 0x91749783918098108073914387a14371437587a3a3717031)) = box27686_27_gram380_run0 := by decide +kernel

private theorem box27686_27_gram380_run : box27686_27_gram379_left.bind (run row27686Orientation.signs 12 0x91749783918098108073914387a14371437587a3a3717031) = box27686_27_gram380_run0 :=
  box27686_27_gram380_run0_eq

def box27686_27_gram380 : Tree 12 := .close 12 0x91749783918098108073914387a14371437587a3a3717031
private theorem box27686_27_gram380_checked : box27686_27_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram379_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram380_run (by decide +kernel)

private def box27686_27_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram379_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram381_run0 : Option (Grid 12) := box27686_27_gram381_run0Rows.map Grid.ofRows
private theorem box27686_27_gram381_run0_eq : (box27686_27_gram379_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_27_gram381_run0 := by decide +kernel

private theorem box27686_27_gram381_run : box27686_27_gram379_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_27_gram381_run0 :=
  box27686_27_gram381_run0_eq

def box27686_27_gram381 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_27_gram381_checked : box27686_27_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram379_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram381_run (by decide +kernel)

def box27686_27_gram379 : Tree 12 := .split 3 0x75a154a1a471 3 7 (8754010218727) box27686_27_gram380 box27686_27_gram381
private theorem box27686_27_gram379_checked : box27686_27_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram375_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram379_run box27686_27_gram379_left_eq box27686_27_gram379_right_eq box27686_27_gram380_checked box27686_27_gram381_checked

def box27686_27_gram375 : Tree 12 := .split 0 0x0 1 10 (50821322375375) box27686_27_gram376 box27686_27_gram379
private theorem box27686_27_gram375_checked : box27686_27_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram374_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram375_run box27686_27_gram375_left_eq box27686_27_gram375_right_eq box27686_27_gram376_checked box27686_27_gram379_checked

private def box27686_27_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram374_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_27_gram382_run0 : Option (Grid 12) := box27686_27_gram382_run0Rows.map Grid.ofRows
private theorem box27686_27_gram382_run0_eq : (box27686_27_gram374_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_27_gram382_run0 := by decide +kernel

private theorem box27686_27_gram382_run : box27686_27_gram374_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_27_gram382_run0 :=
  box27686_27_gram382_run0_eq

private def box27686_27_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram382_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram382_left : Option (Grid 12) := box27686_27_gram382_leftRows.map Grid.ofRows
private theorem box27686_27_gram382_left_eq : splitChild? row27686Orientation.signs box27686_27_gram382_run0 0 0 1 10 (50821322375375) false = box27686_27_gram382_left := by decide +kernel

private def box27686_27_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram382_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram382_right : Option (Grid 12) := box27686_27_gram382_rightRows.map Grid.ofRows
private theorem box27686_27_gram382_right_eq : splitChild? row27686Orientation.signs box27686_27_gram382_run0 0 0 1 10 (50821322375375) true = box27686_27_gram382_right := by decide +kernel

private def box27686_27_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram382_left.bind (run row27686Orientation.signs 16 0x9810809491749783807387a18471974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_27_gram383_run0 : Option (Grid 12) := box27686_27_gram383_run0Rows.map Grid.ofRows
private theorem box27686_27_gram383_run0_eq : (box27686_27_gram382_left.bind (run row27686Orientation.signs 16 0x9810809491749783807387a18471974191809840983084a78173807387a1a471)) = box27686_27_gram383_run0 := by decide +kernel

private theorem box27686_27_gram383_run : box27686_27_gram382_left.bind (run row27686Orientation.signs 16 0x9810809491749783807387a18471974191809840983084a78173807387a1a471) = box27686_27_gram383_run0 :=
  box27686_27_gram383_run0_eq

def box27686_27_gram383 : Tree 12 := .close 16 0x9810809491749783807387a18471974191809840983084a78173807387a1a471
private theorem box27686_27_gram383_checked : box27686_27_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram382_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram383_run (by decide +kernel)

private def box27686_27_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram382_right.bind (run row27686Orientation.signs 24 0x97819871973181907194917497839173807387a1981091749783817387a19840983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_27_gram384_run0 : Option (Grid 12) := box27686_27_gram384_run0Rows.map Grid.ofRows
private theorem box27686_27_gram384_run0_eq : (box27686_27_gram382_right.bind (run row27686Orientation.signs 24 0x97819871973181907194917497839173807387a1981091749783817387a19840983084a78173807387a187a3a471a371)) = box27686_27_gram384_run0 := by decide +kernel

private theorem box27686_27_gram384_run : box27686_27_gram382_right.bind (run row27686Orientation.signs 24 0x97819871973181907194917497839173807387a1981091749783817387a19840983084a78173807387a187a3a471a371) = box27686_27_gram384_run0 :=
  box27686_27_gram384_run0_eq

def box27686_27_gram384 : Tree 12 := .close 24 0x97819871973181907194917497839173807387a1981091749783817387a19840983084a78173807387a187a3a471a371
private theorem box27686_27_gram384_checked : box27686_27_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram384_run (by decide +kernel)

def box27686_27_gram382 : Tree 12 := .split 2 0x84717031 1 10 (50821322375375) box27686_27_gram383 box27686_27_gram384
private theorem box27686_27_gram382_checked : box27686_27_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram382_run box27686_27_gram382_left_eq box27686_27_gram382_right_eq box27686_27_gram383_checked box27686_27_gram384_checked

def box27686_27_gram374 : Tree 12 := .split 0 0x0 1 7 (-96003797649718) box27686_27_gram375 box27686_27_gram382
private theorem box27686_27_gram374_checked : box27686_27_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram366_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram374_run box27686_27_gram374_left_eq box27686_27_gram374_right_eq box27686_27_gram375_checked box27686_27_gram382_checked

def box27686_27_gram366 : Tree 12 := .split 0 0x0 3 7 (-3022811876381) box27686_27_gram367 box27686_27_gram374
theorem box27686_27_gram366_checked : box27686_27_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram365_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram366_run box27686_27_gram366_left_eq box27686_27_gram366_right_eq box27686_27_gram367_checked box27686_27_gram374_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
