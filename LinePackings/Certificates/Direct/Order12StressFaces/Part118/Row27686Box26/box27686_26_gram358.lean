module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram358_run : box27686_26_gram357_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram357_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram357_left

private def box27686_26_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram357_left 0 0 3 7 (-3476440849032) false).map Grid.toRows)
private def box27686_26_gram358_left : Option (Grid 12) := box27686_26_gram358_leftRows.map Grid.ofRows
private theorem box27686_26_gram358_left_eq : splitChild? row27686Orientation.signs box27686_26_gram357_left 0 0 3 7 (-3476440849032) false = box27686_26_gram358_left := by decide +kernel

private def box27686_26_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram357_left 0 0 3 7 (-3476440849032) true).map Grid.toRows)
private def box27686_26_gram358_right : Option (Grid 12) := box27686_26_gram358_rightRows.map Grid.ofRows
private theorem box27686_26_gram358_right_eq : splitChild? row27686Orientation.signs box27686_26_gram357_left 0 0 3 7 (-3476440849032) true = box27686_26_gram358_right := by decide +kernel

private theorem box27686_26_gram359_run : box27686_26_gram358_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram358_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram358_left

private def box27686_26_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram358_left 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram359_left : Option (Grid 12) := box27686_26_gram359_leftRows.map Grid.ofRows
private theorem box27686_26_gram359_left_eq : splitChild? row27686Orientation.signs box27686_26_gram358_left 0 0 1 7 (-95592158019745) false = box27686_26_gram359_left := by decide +kernel

private def box27686_26_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram358_left 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram359_right : Option (Grid 12) := box27686_26_gram359_rightRows.map Grid.ofRows
private theorem box27686_26_gram359_right_eq : splitChild? row27686Orientation.signs box27686_26_gram358_left 0 0 1 7 (-95592158019745) true = box27686_26_gram359_right := by decide +kernel

private def box27686_26_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram359_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_26_gram360_run0 : Option (Grid 12) := box27686_26_gram360_run0Rows.map Grid.ofRows
private theorem box27686_26_gram360_run0_eq : (box27686_26_gram359_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_26_gram360_run0 := by decide +kernel

private theorem box27686_26_gram360_run : box27686_26_gram359_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_26_gram360_run0 :=
  box27686_26_gram360_run0_eq

private def box27686_26_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram360_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram360_left : Option (Grid 12) := box27686_26_gram360_leftRows.map Grid.ofRows
private theorem box27686_26_gram360_left_eq : splitChild? row27686Orientation.signs box27686_26_gram360_run0 0 0 1 10 (50318914074800) false = box27686_26_gram360_left := by decide +kernel

private def box27686_26_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram360_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram360_right : Option (Grid 12) := box27686_26_gram360_rightRows.map Grid.ofRows
private theorem box27686_26_gram360_right_eq : splitChild? row27686Orientation.signs box27686_26_gram360_run0 0 0 1 10 (50318914074800) true = box27686_26_gram360_right := by decide +kernel

private def box27686_26_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram360_left.bind (run row27686Orientation.signs 15 0x8174849098408493807387a14381983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_26_gram361_run0 : Option (Grid 12) := box27686_26_gram361_run0Rows.map Grid.ofRows
private theorem box27686_26_gram361_run0_eq : (box27686_26_gram360_left.bind (run row27686Orientation.signs 15 0x8174849098408493807387a14381983084a78173807387a187a3a471a371)) = box27686_26_gram361_run0 := by decide +kernel

private theorem box27686_26_gram361_run : box27686_26_gram360_left.bind (run row27686Orientation.signs 15 0x8174849098408493807387a14381983084a78173807387a187a3a471a371) = box27686_26_gram361_run0 :=
  box27686_26_gram361_run0_eq

def box27686_26_gram361 : Tree 12 := .close 15 0x8174849098408493807387a14381983084a78173807387a187a3a471a371
private theorem box27686_26_gram361_checked : box27686_26_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram360_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram361_run (by decide +kernel)

private def box27686_26_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram360_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram362_run0 : Option (Grid 12) := box27686_26_gram362_run0Rows.map Grid.ofRows
private theorem box27686_26_gram362_run0_eq : (box27686_26_gram360_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371)) = box27686_26_gram362_run0 := by decide +kernel

private theorem box27686_26_gram362_run : box27686_26_gram360_right.bind (run row27686Orientation.signs 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371) = box27686_26_gram362_run0 :=
  box27686_26_gram362_run0_eq

def box27686_26_gram362 : Tree 12 := .close 15 0x8174849387a1981081738073914387a14371437587a375a154a1a471a371
private theorem box27686_26_gram362_checked : box27686_26_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram360_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram362_run (by decide +kernel)

def box27686_26_gram360 : Tree 12 := .split 1 0x7031 1 10 (50318914074800) box27686_26_gram361 box27686_26_gram362
private theorem box27686_26_gram360_checked : box27686_26_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram359_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram360_run box27686_26_gram360_left_eq box27686_26_gram360_right_eq box27686_26_gram361_checked box27686_26_gram362_checked

private def box27686_26_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram359_right.bind (run row27686Orientation.signs 32 0x873171a881a7a18771848174849387a1439184718741a1877184917484939783817387a143918741a18771849174849397839173817387a14391847187417184917484939783817387a143918471874191749173817387419731917484939783984098108073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_26_gram363_run0 : Option (Grid 12) := box27686_26_gram363_run0Rows.map Grid.ofRows
private theorem box27686_26_gram363_run0_eq : (box27686_26_gram359_right.bind (run row27686Orientation.signs 32 0x873171a881a7a18771848174849387a1439184718741a1877184917484939783817387a143918741a18771849174849397839173817387a14391847187417184917484939783817387a143918471874191749173817387419731917484939783984098108073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031)) = box27686_26_gram363_run0 := by decide +kernel

private def box27686_26_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram363_run0.bind (run row27686Orientation.signs 32 0x873171a881a7a18771848174849387a1439184718741a1877184917484939783817387a143918741a18771849174849397839173817387a14391847187417184917484939783))).map Grid.toRows)
private def box27686_26_gram363_run32 : Option (Grid 12) := box27686_26_gram363_run32Rows.map Grid.ofRows
private theorem box27686_26_gram363_run32_eq : (box27686_26_gram363_run0.bind (run row27686Orientation.signs 32 0x873171a881a7a18771848174849387a1439184718741a1877184917484939783817387a143918741a18771849174849397839173817387a14391847187417184917484939783)) = box27686_26_gram363_run32 := by decide +kernel

private def box27686_26_gram363_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram363_run32.bind (run row27686Orientation.signs 3 0x873171a881a7))).map Grid.toRows)
private def box27686_26_gram363_run64 : Option (Grid 12) := box27686_26_gram363_run64Rows.map Grid.ofRows
private theorem box27686_26_gram363_run64_eq : (box27686_26_gram363_run32.bind (run row27686Orientation.signs 3 0x873171a881a7)) = box27686_26_gram363_run64 := by decide +kernel

private theorem box27686_26_gram363_run : box27686_26_gram359_right.bind (run row27686Orientation.signs 67 0x873171a881a7a18771848174849387a1439184718741a1877184917484939783817387a143918741a18771849174849397839173817387a14391847187417184917484939783817387a143918471874191749173817387419731917484939783984098108073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031) = box27686_26_gram363_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x873171a881a7a18771848174849387a1439184718741a1877184917484939783817387a143918741a18771849174849397839173817387a14391847187417184917484939783817387a143918471874191749173817387419731917484939783984098108073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031 box27686_26_gram363_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x873171a881a7a18771848174849387a1439184718741a1877184917484939783817387a143918741a18771849174849397839173817387a14391847187417184917484939783 box27686_26_gram363_run32_eq (box27686_26_gram363_run64_eq))

def box27686_26_gram363 : Tree 12 := .close 67 0x873171a881a7a18771848174849387a1439184718741a1877184917484939783817387a143918741a18771849174849397839173817387a14391847187417184917484939783817387a143918471874191749173817387419731917484939783984098108073914387a14371817387a143818471817387a184a7817387a187a3a471a3717031
private theorem box27686_26_gram363_checked : box27686_26_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram359_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram363_run (by decide +kernel)

def box27686_26_gram359 : Tree 12 := .split 0 0x0 1 7 (-95592158019745) box27686_26_gram360 box27686_26_gram363
private theorem box27686_26_gram359_checked : box27686_26_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram358_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram359_run box27686_26_gram359_left_eq box27686_26_gram359_right_eq box27686_26_gram360_checked box27686_26_gram363_checked

private theorem box27686_26_gram364_run : box27686_26_gram358_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram358_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram358_right

private def box27686_26_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram358_right 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram364_left : Option (Grid 12) := box27686_26_gram364_leftRows.map Grid.ofRows
private theorem box27686_26_gram364_left_eq : splitChild? row27686Orientation.signs box27686_26_gram358_right 0 0 1 7 (-95592158019745) false = box27686_26_gram364_left := by decide +kernel

private def box27686_26_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram358_right 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram364_right : Option (Grid 12) := box27686_26_gram364_rightRows.map Grid.ofRows
private theorem box27686_26_gram364_right_eq : splitChild? row27686Orientation.signs box27686_26_gram358_right 0 0 1 7 (-95592158019745) true = box27686_26_gram364_right := by decide +kernel

private def box27686_26_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram364_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_26_gram365_run0 : Option (Grid 12) := box27686_26_gram365_run0Rows.map Grid.ofRows
private theorem box27686_26_gram365_run0_eq : (box27686_26_gram364_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_26_gram365_run0 := by decide +kernel

private theorem box27686_26_gram365_run : box27686_26_gram364_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_26_gram365_run0 :=
  box27686_26_gram365_run0_eq

private def box27686_26_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram365_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram365_left : Option (Grid 12) := box27686_26_gram365_leftRows.map Grid.ofRows
private theorem box27686_26_gram365_left_eq : splitChild? row27686Orientation.signs box27686_26_gram365_run0 0 0 1 10 (50318914074800) false = box27686_26_gram365_left := by decide +kernel

private def box27686_26_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram365_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram365_right : Option (Grid 12) := box27686_26_gram365_rightRows.map Grid.ofRows
private theorem box27686_26_gram365_right_eq : splitChild? row27686Orientation.signs box27686_26_gram365_run0 0 0 1 10 (50318914074800) true = box27686_26_gram365_right := by decide +kernel

private def box27686_26_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram365_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_26_gram366_run0 : Option (Grid 12) := box27686_26_gram366_run0Rows.map Grid.ofRows
private theorem box27686_26_gram366_run0_eq : (box27686_26_gram365_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_26_gram366_run0 := by decide +kernel

private theorem box27686_26_gram366_run : box27686_26_gram365_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_26_gram366_run0 :=
  box27686_26_gram366_run0_eq

private def box27686_26_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram366_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram366_left : Option (Grid 12) := box27686_26_gram366_leftRows.map Grid.ofRows
private theorem box27686_26_gram366_left_eq : splitChild? row27686Orientation.signs box27686_26_gram366_run0 0 0 3 7 (8315320747142) false = box27686_26_gram366_left := by decide +kernel

private def box27686_26_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram366_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram366_right : Option (Grid 12) := box27686_26_gram366_rightRows.map Grid.ofRows
private theorem box27686_26_gram366_right_eq : splitChild? row27686Orientation.signs box27686_26_gram366_run0 0 0 3 7 (8315320747142) true = box27686_26_gram366_right := by decide +kernel

private def box27686_26_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram366_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram367_run0 : Option (Grid 12) := box27686_26_gram367_run0Rows.map Grid.ofRows
private theorem box27686_26_gram367_run0_eq : (box27686_26_gram366_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_26_gram367_run0 := by decide +kernel

private theorem box27686_26_gram367_run : box27686_26_gram366_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_26_gram367_run0 :=
  box27686_26_gram367_run0_eq

def box27686_26_gram367 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_26_gram367_checked : box27686_26_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram366_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram367_run (by decide +kernel)

private def box27686_26_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram366_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram368_run0 : Option (Grid 12) := box27686_26_gram368_run0Rows.map Grid.ofRows
private theorem box27686_26_gram368_run0_eq : (box27686_26_gram366_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_26_gram368_run0 := by decide +kernel

private theorem box27686_26_gram368_run : box27686_26_gram366_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_26_gram368_run0 :=
  box27686_26_gram368_run0_eq

def box27686_26_gram368 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_26_gram368_checked : box27686_26_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram366_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram368_run (by decide +kernel)

def box27686_26_gram366 : Tree 12 := .split 1 0xa471 3 7 (8315320747142) box27686_26_gram367 box27686_26_gram368
private theorem box27686_26_gram366_checked : box27686_26_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram365_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram366_run box27686_26_gram366_left_eq box27686_26_gram366_right_eq box27686_26_gram367_checked box27686_26_gram368_checked

private def box27686_26_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram365_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_26_gram369_run0 : Option (Grid 12) := box27686_26_gram369_run0Rows.map Grid.ofRows
private theorem box27686_26_gram369_run0_eq : (box27686_26_gram365_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_26_gram369_run0 := by decide +kernel

private theorem box27686_26_gram369_run : box27686_26_gram365_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_26_gram369_run0 :=
  box27686_26_gram369_run0_eq

private def box27686_26_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram369_run0 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram369_left : Option (Grid 12) := box27686_26_gram369_leftRows.map Grid.ofRows
private theorem box27686_26_gram369_left_eq : splitChild? row27686Orientation.signs box27686_26_gram369_run0 0 0 3 7 (8315320747142) false = box27686_26_gram369_left := by decide +kernel

private def box27686_26_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram369_run0 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram369_right : Option (Grid 12) := box27686_26_gram369_rightRows.map Grid.ofRows
private theorem box27686_26_gram369_right_eq : splitChild? row27686Orientation.signs box27686_26_gram369_run0 0 0 3 7 (8315320747142) true = box27686_26_gram369_right := by decide +kernel

private def box27686_26_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram369_left.bind (run row27686Orientation.signs 13 0x81748490981084a784938073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_26_gram370_run0 : Option (Grid 12) := box27686_26_gram370_run0Rows.map Grid.ofRows
private theorem box27686_26_gram370_run0_eq : (box27686_26_gram369_left.bind (run row27686Orientation.signs 13 0x81748490981084a784938073914387a14371437587a3a3717031)) = box27686_26_gram370_run0 := by decide +kernel

private theorem box27686_26_gram370_run : box27686_26_gram369_left.bind (run row27686Orientation.signs 13 0x81748490981084a784938073914387a14371437587a3a3717031) = box27686_26_gram370_run0 :=
  box27686_26_gram370_run0_eq

def box27686_26_gram370 : Tree 12 := .close 13 0x81748490981084a784938073914387a14371437587a3a3717031
private theorem box27686_26_gram370_checked : box27686_26_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram370_run (by decide +kernel)

private def box27686_26_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram369_right.bind (run row27686Orientation.signs 16 0x907497834081974184909180984084a78173807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_26_gram371_run0 : Option (Grid 12) := box27686_26_gram371_run0Rows.map Grid.ofRows
private theorem box27686_26_gram371_run0_eq : (box27686_26_gram369_right.bind (run row27686Orientation.signs 16 0x907497834081974184909180984084a78173807387a187a38493a37143717031)) = box27686_26_gram371_run0 := by decide +kernel

private theorem box27686_26_gram371_run : box27686_26_gram369_right.bind (run row27686Orientation.signs 16 0x907497834081974184909180984084a78173807387a187a38493a37143717031) = box27686_26_gram371_run0 :=
  box27686_26_gram371_run0_eq

def box27686_26_gram371 : Tree 12 := .close 16 0x907497834081974184909180984084a78173807387a187a38493a37143717031
private theorem box27686_26_gram371_checked : box27686_26_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram369_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram371_run (by decide +kernel)

def box27686_26_gram369 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (8315320747142) box27686_26_gram370 box27686_26_gram371
private theorem box27686_26_gram369_checked : box27686_26_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram365_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram369_run box27686_26_gram369_left_eq box27686_26_gram369_right_eq box27686_26_gram370_checked box27686_26_gram371_checked

def box27686_26_gram365 : Tree 12 := .split 1 0x8471 1 10 (50318914074800) box27686_26_gram366 box27686_26_gram369
private theorem box27686_26_gram365_checked : box27686_26_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram364_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram365_run box27686_26_gram365_left_eq box27686_26_gram365_right_eq box27686_26_gram366_checked box27686_26_gram369_checked

private def box27686_26_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram364_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_26_gram372_run0 : Option (Grid 12) := box27686_26_gram372_run0Rows.map Grid.ofRows
private theorem box27686_26_gram372_run0_eq : (box27686_26_gram364_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_26_gram372_run0 := by decide +kernel

private theorem box27686_26_gram372_run : box27686_26_gram364_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_26_gram372_run0 :=
  box27686_26_gram372_run0_eq

private def box27686_26_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram372_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram372_left : Option (Grid 12) := box27686_26_gram372_leftRows.map Grid.ofRows
private theorem box27686_26_gram372_left_eq : splitChild? row27686Orientation.signs box27686_26_gram372_run0 0 0 1 10 (50318914074800) false = box27686_26_gram372_left := by decide +kernel

private def box27686_26_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram372_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram372_right : Option (Grid 12) := box27686_26_gram372_rightRows.map Grid.ofRows
private theorem box27686_26_gram372_right_eq : splitChild? row27686Orientation.signs box27686_26_gram372_run0 0 0 1 10 (50318914074800) true = box27686_26_gram372_right := by decide +kernel

private def box27686_26_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram372_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_26_gram373_run0 : Option (Grid 12) := box27686_26_gram373_run0Rows.map Grid.ofRows
private theorem box27686_26_gram373_run0_eq : (box27686_26_gram372_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471)) = box27686_26_gram373_run0 := by decide +kernel

private theorem box27686_26_gram373_run : box27686_26_gram372_left.bind (run row27686Orientation.signs 14 0x981091749783807387a1974191809840983084a78173807387a1a471) = box27686_26_gram373_run0 :=
  box27686_26_gram373_run0_eq

def box27686_26_gram373 : Tree 12 := .close 14 0x981091749783807387a1974191809840983084a78173807387a1a471
private theorem box27686_26_gram373_checked : box27686_26_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram372_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram373_run (by decide +kernel)

private def box27686_26_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram372_right.bind (run row27686Orientation.signs 29 0x9731719491749783917397a187a1a981a971819091809810809491749783807387a184a1974191809840983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_26_gram374_run0 : Option (Grid 12) := box27686_26_gram374_run0Rows.map Grid.ofRows
private theorem box27686_26_gram374_run0_eq : (box27686_26_gram372_right.bind (run row27686Orientation.signs 29 0x9731719491749783917397a187a1a981a971819091809810809491749783807387a184a1974191809840983084a78173807387a187a3a471a371)) = box27686_26_gram374_run0 := by decide +kernel

private theorem box27686_26_gram374_run : box27686_26_gram372_right.bind (run row27686Orientation.signs 29 0x9731719491749783917397a187a1a981a971819091809810809491749783807387a184a1974191809840983084a78173807387a187a3a471a371) = box27686_26_gram374_run0 :=
  box27686_26_gram374_run0_eq

def box27686_26_gram374 : Tree 12 := .close 29 0x9731719491749783917397a187a1a981a971819091809810809491749783807387a184a1974191809840983084a78173807387a187a3a471a371
private theorem box27686_26_gram374_checked : box27686_26_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram372_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram374_run (by decide +kernel)

def box27686_26_gram372 : Tree 12 := .split 2 0x84717031 1 10 (50318914074800) box27686_26_gram373 box27686_26_gram374
private theorem box27686_26_gram372_checked : box27686_26_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram364_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram372_run box27686_26_gram372_left_eq box27686_26_gram372_right_eq box27686_26_gram373_checked box27686_26_gram374_checked

def box27686_26_gram364 : Tree 12 := .split 0 0x0 1 7 (-95592158019745) box27686_26_gram365 box27686_26_gram372
private theorem box27686_26_gram364_checked : box27686_26_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram358_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram364_run box27686_26_gram364_left_eq box27686_26_gram364_right_eq box27686_26_gram365_checked box27686_26_gram372_checked

def box27686_26_gram358 : Tree 12 := .split 0 0x0 3 7 (-3476440849032) box27686_26_gram359 box27686_26_gram364
theorem box27686_26_gram358_checked : box27686_26_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram357_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram358_run box27686_26_gram358_left_eq box27686_26_gram358_right_eq box27686_26_gram359_checked box27686_26_gram364_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
