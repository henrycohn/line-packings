module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram346_run : box27686_25_gram345_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram345_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram345_left

private def box27686_25_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram345_left 0 0 3 7 (-3928857833464) false).map Grid.toRows)
private def box27686_25_gram346_left : Option (Grid 12) := box27686_25_gram346_leftRows.map Grid.ofRows
private theorem box27686_25_gram346_left_eq : splitChild? row27686Orientation.signs box27686_25_gram345_left 0 0 3 7 (-3928857833464) false = box27686_25_gram346_left := by decide +kernel

private def box27686_25_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram345_left 0 0 3 7 (-3928857833464) true).map Grid.toRows)
private def box27686_25_gram346_right : Option (Grid 12) := box27686_25_gram346_rightRows.map Grid.ofRows
private theorem box27686_25_gram346_right_eq : splitChild? row27686Orientation.signs box27686_25_gram345_left 0 0 3 7 (-3928857833464) true = box27686_25_gram346_right := by decide +kernel

private theorem box27686_25_gram347_run : box27686_25_gram346_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram346_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram346_left

private def box27686_25_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram346_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram347_left : Option (Grid 12) := box27686_25_gram347_leftRows.map Grid.ofRows
private theorem box27686_25_gram347_left_eq : splitChild? row27686Orientation.signs box27686_25_gram346_left 0 0 1 7 (-95180821442664) false = box27686_25_gram347_left := by decide +kernel

private def box27686_25_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram346_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram347_right : Option (Grid 12) := box27686_25_gram347_rightRows.map Grid.ofRows
private theorem box27686_25_gram347_right_eq : splitChild? row27686Orientation.signs box27686_25_gram346_left 0 0 1 7 (-95180821442664) true = box27686_25_gram347_right := by decide +kernel

private def box27686_25_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram347_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_25_gram348_run0 : Option (Grid 12) := box27686_25_gram348_run0Rows.map Grid.ofRows
private theorem box27686_25_gram348_run0_eq : (box27686_25_gram347_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_25_gram348_run0 := by decide +kernel

private theorem box27686_25_gram348_run : box27686_25_gram347_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_25_gram348_run0 :=
  box27686_25_gram348_run0_eq

private def box27686_25_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram348_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram348_left : Option (Grid 12) := box27686_25_gram348_leftRows.map Grid.ofRows
private theorem box27686_25_gram348_left_eq : splitChild? row27686Orientation.signs box27686_25_gram348_run0 0 0 1 10 (49816930048273) false = box27686_25_gram348_left := by decide +kernel

private def box27686_25_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram348_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram348_right : Option (Grid 12) := box27686_25_gram348_rightRows.map Grid.ofRows
private theorem box27686_25_gram348_right_eq : splitChild? row27686Orientation.signs box27686_25_gram348_run0 0 0 1 10 (49816930048273) true = box27686_25_gram348_right := by decide +kernel

private def box27686_25_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram348_left.bind (run row27686Orientation.signs 15 0x817484909840849387a184a14381983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_25_gram349_run0 : Option (Grid 12) := box27686_25_gram349_run0Rows.map Grid.ofRows
private theorem box27686_25_gram349_run0_eq : (box27686_25_gram348_left.bind (run row27686Orientation.signs 15 0x817484909840849387a184a14381983084a78173807387a187a3a471a371)) = box27686_25_gram349_run0 := by decide +kernel

private theorem box27686_25_gram349_run : box27686_25_gram348_left.bind (run row27686Orientation.signs 15 0x817484909840849387a184a14381983084a78173807387a187a3a471a371) = box27686_25_gram349_run0 :=
  box27686_25_gram349_run0_eq

def box27686_25_gram349 : Tree 12 := .close 15 0x817484909840849387a184a14381983084a78173807387a187a3a471a371
private theorem box27686_25_gram349_checked : box27686_25_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram348_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram349_run (by decide +kernel)

private def box27686_25_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram348_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram350_run0 : Option (Grid 12) := box27686_25_gram350_run0Rows.map Grid.ofRows
private theorem box27686_25_gram350_run0_eq : (box27686_25_gram348_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371)) = box27686_25_gram350_run0 := by decide +kernel

private theorem box27686_25_gram350_run : box27686_25_gram348_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371) = box27686_25_gram350_run0 :=
  box27686_25_gram350_run0_eq

def box27686_25_gram350 : Tree 12 := .close 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_25_gram350_checked : box27686_25_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram348_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram350_run (by decide +kernel)

def box27686_25_gram348 : Tree 12 := .split 1 0x7031 1 10 (49816930048273) box27686_25_gram349 box27686_25_gram350
private theorem box27686_25_gram348_checked : box27686_25_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram347_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram348_run box27686_25_gram348_left_eq box27686_25_gram348_right_eq box27686_25_gram349_checked box27686_25_gram350_checked

private def box27686_25_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram347_right.bind (run row27686Orientation.signs 32 0x873171a881a7a1877184817487a184718741a18771848493817387a14391874171849174849397839173817387a14391847187419731917484939783817387a197419840981081738073914387a143714381847184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_25_gram351_run0 : Option (Grid 12) := box27686_25_gram351_run0Rows.map Grid.ofRows
private theorem box27686_25_gram351_run0_eq : (box27686_25_gram347_right.bind (run row27686Orientation.signs 32 0x873171a881a7a1877184817487a184718741a18771848493817387a14391874171849174849397839173817387a14391847187419731917484939783817387a197419840981081738073914387a143714381847184a7817387a187a3a471a3717031)) = box27686_25_gram351_run0 := by decide +kernel

private def box27686_25_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram351_run0.bind (run row27686Orientation.signs 17 0x873171a881a7a1877184817487a184718741a18771848493817387a1439187417184))).map Grid.toRows)
private def box27686_25_gram351_run32 : Option (Grid 12) := box27686_25_gram351_run32Rows.map Grid.ofRows
private theorem box27686_25_gram351_run32_eq : (box27686_25_gram351_run0.bind (run row27686Orientation.signs 17 0x873171a881a7a1877184817487a184718741a18771848493817387a1439187417184)) = box27686_25_gram351_run32 := by decide +kernel

private theorem box27686_25_gram351_run : box27686_25_gram347_right.bind (run row27686Orientation.signs 49 0x873171a881a7a1877184817487a184718741a18771848493817387a14391874171849174849397839173817387a14391847187419731917484939783817387a197419840981081738073914387a143714381847184a7817387a187a3a471a3717031) = box27686_25_gram351_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x873171a881a7a1877184817487a184718741a18771848493817387a14391874171849174849397839173817387a14391847187419731917484939783817387a197419840981081738073914387a143714381847184a7817387a187a3a471a3717031 box27686_25_gram351_run0_eq (box27686_25_gram351_run32_eq)

def box27686_25_gram351 : Tree 12 := .close 49 0x873171a881a7a1877184817487a184718741a18771848493817387a14391874171849174849397839173817387a14391847187419731917484939783817387a197419840981081738073914387a143714381847184a7817387a187a3a471a3717031
private theorem box27686_25_gram351_checked : box27686_25_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram347_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram351_run (by decide +kernel)

def box27686_25_gram347 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram348 box27686_25_gram351
private theorem box27686_25_gram347_checked : box27686_25_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram346_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram347_run box27686_25_gram347_left_eq box27686_25_gram347_right_eq box27686_25_gram348_checked box27686_25_gram351_checked

private theorem box27686_25_gram352_run : box27686_25_gram346_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram346_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram346_right

private def box27686_25_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram346_right 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram352_left : Option (Grid 12) := box27686_25_gram352_leftRows.map Grid.ofRows
private theorem box27686_25_gram352_left_eq : splitChild? row27686Orientation.signs box27686_25_gram346_right 0 0 1 7 (-95180821442664) false = box27686_25_gram352_left := by decide +kernel

private def box27686_25_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram346_right 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram352_right : Option (Grid 12) := box27686_25_gram352_rightRows.map Grid.ofRows
private theorem box27686_25_gram352_right_eq : splitChild? row27686Orientation.signs box27686_25_gram346_right 0 0 1 7 (-95180821442664) true = box27686_25_gram352_right := by decide +kernel

private def box27686_25_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram352_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_25_gram353_run0 : Option (Grid 12) := box27686_25_gram353_run0Rows.map Grid.ofRows
private theorem box27686_25_gram353_run0_eq : (box27686_25_gram352_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_25_gram353_run0 := by decide +kernel

private theorem box27686_25_gram353_run : box27686_25_gram352_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_25_gram353_run0 :=
  box27686_25_gram353_run0_eq

private def box27686_25_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram353_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram353_left : Option (Grid 12) := box27686_25_gram353_leftRows.map Grid.ofRows
private theorem box27686_25_gram353_left_eq : splitChild? row27686Orientation.signs box27686_25_gram353_run0 0 0 1 10 (49816930048273) false = box27686_25_gram353_left := by decide +kernel

private def box27686_25_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram353_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram353_right : Option (Grid 12) := box27686_25_gram353_rightRows.map Grid.ofRows
private theorem box27686_25_gram353_right_eq : splitChild? row27686Orientation.signs box27686_25_gram353_run0 0 0 1 10 (49816930048273) true = box27686_25_gram353_right := by decide +kernel

private def box27686_25_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram353_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_25_gram354_run0 : Option (Grid 12) := box27686_25_gram354_run0Rows.map Grid.ofRows
private theorem box27686_25_gram354_run0_eq : (box27686_25_gram353_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram354_run0 := by decide +kernel

private theorem box27686_25_gram354_run : box27686_25_gram353_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram354_run0 :=
  box27686_25_gram354_run0_eq

private def box27686_25_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram354_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram354_left : Option (Grid 12) := box27686_25_gram354_leftRows.map Grid.ofRows
private theorem box27686_25_gram354_left_eq : splitChild? row27686Orientation.signs box27686_25_gram354_run0 0 0 3 7 (7877775931097) false = box27686_25_gram354_left := by decide +kernel

private def box27686_25_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram354_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram354_right : Option (Grid 12) := box27686_25_gram354_rightRows.map Grid.ofRows
private theorem box27686_25_gram354_right_eq : splitChild? row27686Orientation.signs box27686_25_gram354_run0 0 0 3 7 (7877775931097) true = box27686_25_gram354_right := by decide +kernel

private def box27686_25_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram354_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_25_gram355_run0 : Option (Grid 12) := box27686_25_gram355_run0Rows.map Grid.ofRows
private theorem box27686_25_gram355_run0_eq : (box27686_25_gram354_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_25_gram355_run0 := by decide +kernel

private theorem box27686_25_gram355_run : box27686_25_gram354_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_25_gram355_run0 :=
  box27686_25_gram355_run0_eq

def box27686_25_gram355 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_25_gram355_checked : box27686_25_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram354_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram355_run (by decide +kernel)

private def box27686_25_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram354_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_25_gram356_run0 : Option (Grid 12) := box27686_25_gram356_run0Rows.map Grid.ofRows
private theorem box27686_25_gram356_run0_eq : (box27686_25_gram354_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_25_gram356_run0 := by decide +kernel

private theorem box27686_25_gram356_run : box27686_25_gram354_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_25_gram356_run0 :=
  box27686_25_gram356_run0_eq

def box27686_25_gram356 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_25_gram356_checked : box27686_25_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram354_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram356_run (by decide +kernel)

def box27686_25_gram354 : Tree 12 := .split 1 0xa471 3 7 (7877775931097) box27686_25_gram355 box27686_25_gram356
private theorem box27686_25_gram354_checked : box27686_25_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram353_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram354_run box27686_25_gram354_left_eq box27686_25_gram354_right_eq box27686_25_gram355_checked box27686_25_gram356_checked

private def box27686_25_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram353_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram357_run0 : Option (Grid 12) := box27686_25_gram357_run0Rows.map Grid.ofRows
private theorem box27686_25_gram357_run0_eq : (box27686_25_gram353_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_25_gram357_run0 := by decide +kernel

private theorem box27686_25_gram357_run : box27686_25_gram353_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_25_gram357_run0 :=
  box27686_25_gram357_run0_eq

private def box27686_25_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram357_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram357_left : Option (Grid 12) := box27686_25_gram357_leftRows.map Grid.ofRows
private theorem box27686_25_gram357_left_eq : splitChild? row27686Orientation.signs box27686_25_gram357_run0 0 0 3 7 (7877775931097) false = box27686_25_gram357_left := by decide +kernel

private def box27686_25_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram357_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram357_right : Option (Grid 12) := box27686_25_gram357_rightRows.map Grid.ofRows
private theorem box27686_25_gram357_right_eq : splitChild? row27686Orientation.signs box27686_25_gram357_run0 0 0 3 7 (7877775931097) true = box27686_25_gram357_right := by decide +kernel

private def box27686_25_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram357_left.bind (run row27686Orientation.signs 13 0x81748490981084a784938073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_25_gram358_run0 : Option (Grid 12) := box27686_25_gram358_run0Rows.map Grid.ofRows
private theorem box27686_25_gram358_run0_eq : (box27686_25_gram357_left.bind (run row27686Orientation.signs 13 0x81748490981084a784938073914387a14371437587a3a3717031)) = box27686_25_gram358_run0 := by decide +kernel

private theorem box27686_25_gram358_run : box27686_25_gram357_left.bind (run row27686Orientation.signs 13 0x81748490981084a784938073914387a14371437587a3a3717031) = box27686_25_gram358_run0 :=
  box27686_25_gram358_run0_eq

def box27686_25_gram358 : Tree 12 := .close 13 0x81748490981084a784938073914387a14371437587a3a3717031
private theorem box27686_25_gram358_checked : box27686_25_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram357_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram358_run (by decide +kernel)

private def box27686_25_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram357_right.bind (run row27686Orientation.signs 14 0x87a187418490984084a78173807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_25_gram359_run0 : Option (Grid 12) := box27686_25_gram359_run0Rows.map Grid.ofRows
private theorem box27686_25_gram359_run0_eq : (box27686_25_gram357_right.bind (run row27686Orientation.signs 14 0x87a187418490984084a78173807387a1403187a38493a37143717031)) = box27686_25_gram359_run0 := by decide +kernel

private theorem box27686_25_gram359_run : box27686_25_gram357_right.bind (run row27686Orientation.signs 14 0x87a187418490984084a78173807387a1403187a38493a37143717031) = box27686_25_gram359_run0 :=
  box27686_25_gram359_run0_eq

def box27686_25_gram359 : Tree 12 := .close 14 0x87a187418490984084a78173807387a1403187a38493a37143717031
private theorem box27686_25_gram359_checked : box27686_25_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram357_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram359_run (by decide +kernel)

def box27686_25_gram357 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (7877775931097) box27686_25_gram358 box27686_25_gram359
private theorem box27686_25_gram357_checked : box27686_25_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram353_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram357_run box27686_25_gram357_left_eq box27686_25_gram357_right_eq box27686_25_gram358_checked box27686_25_gram359_checked

def box27686_25_gram353 : Tree 12 := .split 1 0x8471 1 10 (49816930048273) box27686_25_gram354 box27686_25_gram357
private theorem box27686_25_gram353_checked : box27686_25_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram352_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram353_run box27686_25_gram353_left_eq box27686_25_gram353_right_eq box27686_25_gram354_checked box27686_25_gram357_checked

private def box27686_25_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram352_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_25_gram360_run0 : Option (Grid 12) := box27686_25_gram360_run0Rows.map Grid.ofRows
private theorem box27686_25_gram360_run0_eq : (box27686_25_gram352_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_25_gram360_run0 := by decide +kernel

private theorem box27686_25_gram360_run : box27686_25_gram352_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_25_gram360_run0 :=
  box27686_25_gram360_run0_eq

private def box27686_25_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram360_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram360_left : Option (Grid 12) := box27686_25_gram360_leftRows.map Grid.ofRows
private theorem box27686_25_gram360_left_eq : splitChild? row27686Orientation.signs box27686_25_gram360_run0 0 0 1 10 (49816930048273) false = box27686_25_gram360_left := by decide +kernel

private def box27686_25_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram360_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram360_right : Option (Grid 12) := box27686_25_gram360_rightRows.map Grid.ofRows
private theorem box27686_25_gram360_right_eq : splitChild? row27686Orientation.signs box27686_25_gram360_run0 0 0 1 10 (49816930048273) true = box27686_25_gram360_right := by decide +kernel

private def box27686_25_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram360_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_25_gram361_run0 : Option (Grid 12) := box27686_25_gram361_run0Rows.map Grid.ofRows
private theorem box27686_25_gram361_run0_eq : (box27686_25_gram360_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471)) = box27686_25_gram361_run0 := by decide +kernel

private theorem box27686_25_gram361_run : box27686_25_gram360_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471) = box27686_25_gram361_run0 :=
  box27686_25_gram361_run0_eq

def box27686_25_gram361 : Tree 12 := .close 14 0x981091749783807387a1974191809840983084a78173807387a1a471
private theorem box27686_25_gram361_checked : box27686_25_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram360_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram361_run (by decide +kernel)

private def box27686_25_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram360_right.bind (run row27686Orientation.signs 26 0x9187719491749783917387a18791973181909180981091749783807387a1974191809840983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_25_gram362_run0 : Option (Grid 12) := box27686_25_gram362_run0Rows.map Grid.ofRows
private theorem box27686_25_gram362_run0_eq : (box27686_25_gram360_right.bind (run row27686Orientation.signs 26 0x9187719491749783917387a18791973181909180981091749783807387a1974191809840983084a78173807387a187a3a471a371)) = box27686_25_gram362_run0 := by decide +kernel

private theorem box27686_25_gram362_run : box27686_25_gram360_right.bind (run row27686Orientation.signs 26 0x9187719491749783917387a18791973181909180981091749783807387a1974191809840983084a78173807387a187a3a471a371) = box27686_25_gram362_run0 :=
  box27686_25_gram362_run0_eq

def box27686_25_gram362 : Tree 12 := .close 26 0x9187719491749783917387a18791973181909180981091749783807387a1974191809840983084a78173807387a187a3a471a371
private theorem box27686_25_gram362_checked : box27686_25_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram360_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram362_run (by decide +kernel)

def box27686_25_gram360 : Tree 12 := .split 2 0x84717031 1 10 (49816930048273) box27686_25_gram361 box27686_25_gram362
private theorem box27686_25_gram360_checked : box27686_25_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram360_run box27686_25_gram360_left_eq box27686_25_gram360_right_eq box27686_25_gram361_checked box27686_25_gram362_checked

def box27686_25_gram352 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram353 box27686_25_gram360
private theorem box27686_25_gram352_checked : box27686_25_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram346_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram352_run box27686_25_gram352_left_eq box27686_25_gram352_right_eq box27686_25_gram353_checked box27686_25_gram360_checked

def box27686_25_gram346 : Tree 12 := .split 0 0x0 3 7 (-3928857833464) box27686_25_gram347 box27686_25_gram352
theorem box27686_25_gram346_checked : box27686_25_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram345_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram346_run box27686_25_gram346_left_eq box27686_25_gram346_right_eq box27686_25_gram347_checked box27686_25_gram352_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
