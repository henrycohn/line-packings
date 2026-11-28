module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram359_run : box27686_23_gram333_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram333_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram333_right

private def box27686_23_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram333_right 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram359_left : Option (Grid 12) := box27686_23_gram359_leftRows.map Grid.ofRows
private theorem box27686_23_gram359_left_eq : splitChild? row27686Orientation.signs box27686_23_gram333_right 0 0 1 7 (-94359057447180) false = box27686_23_gram359_left := by decide +kernel

private def box27686_23_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram333_right 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram359_right : Option (Grid 12) := box27686_23_gram359_rightRows.map Grid.ofRows
private theorem box27686_23_gram359_right_eq : splitChild? row27686Orientation.signs box27686_23_gram333_right 0 0 1 7 (-94359057447180) true = box27686_23_gram359_right := by decide +kernel

private def box27686_23_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram359_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram360_run0 : Option (Grid 12) := box27686_23_gram360_run0Rows.map Grid.ofRows
private theorem box27686_23_gram360_run0_eq : (box27686_23_gram359_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram360_run0 := by decide +kernel

private theorem box27686_23_gram360_run : box27686_23_gram359_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram360_run0 :=
  box27686_23_gram360_run0_eq

private def box27686_23_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram360_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram360_left : Option (Grid 12) := box27686_23_gram360_leftRows.map Grid.ofRows
private theorem box27686_23_gram360_left_eq : splitChild? row27686Orientation.signs box27686_23_gram360_run0 0 0 1 10 (94359057447178) false = box27686_23_gram360_left := by decide +kernel

private def box27686_23_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram360_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram360_right : Option (Grid 12) := box27686_23_gram360_rightRows.map Grid.ofRows
private theorem box27686_23_gram360_right_eq : splitChild? row27686Orientation.signs box27686_23_gram360_run0 0 0 1 10 (94359057447178) true = box27686_23_gram360_right := by decide +kernel

private def box27686_23_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram360_left.bind (run row27686Orientation.signs 26 0xa981a971a94197318190918098109174978387a19840981084a78173807387a187a3a3414031849391434371437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram361_run0 : Option (Grid 12) := box27686_23_gram361_run0Rows.map Grid.ofRows
private theorem box27686_23_gram361_run0_eq : (box27686_23_gram360_left.bind (run row27686Orientation.signs 26 0xa981a971a94197318190918098109174978387a19840981084a78173807387a187a3a3414031849391434371437575a154a1a471)) = box27686_23_gram361_run0 := by decide +kernel

private theorem box27686_23_gram361_run : box27686_23_gram360_left.bind (run row27686Orientation.signs 26 0xa981a971a94197318190918098109174978387a19840981084a78173807387a187a3a3414031849391434371437575a154a1a471) = box27686_23_gram361_run0 :=
  box27686_23_gram361_run0_eq

def box27686_23_gram361 : Tree 12 := .close 26 0xa981a971a94197318190918098109174978387a19840981084a78173807387a187a3a3414031849391434371437575a154a1a471
private theorem box27686_23_gram361_checked : box27686_23_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram360_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram361_run (by decide +kernel)

private def box27686_23_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram360_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram362_run0 : Option (Grid 12) := box27686_23_gram362_run0Rows.map Grid.ofRows
private theorem box27686_23_gram362_run0_eq : (box27686_23_gram360_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_23_gram362_run0 := by decide +kernel

private theorem box27686_23_gram362_run : box27686_23_gram360_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_23_gram362_run0 :=
  box27686_23_gram362_run0_eq

private def box27686_23_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram362_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram362_left : Option (Grid 12) := box27686_23_gram362_leftRows.map Grid.ofRows
private theorem box27686_23_gram362_left_eq : splitChild? row27686Orientation.signs box27686_23_gram362_run0 0 0 3 7 (7006116209494) false = box27686_23_gram362_left := by decide +kernel

private def box27686_23_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram362_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram362_right : Option (Grid 12) := box27686_23_gram362_rightRows.map Grid.ofRows
private theorem box27686_23_gram362_right_eq : splitChild? row27686Orientation.signs box27686_23_gram362_run0 0 0 3 7 (7006116209494) true = box27686_23_gram362_right := by decide +kernel

private def box27686_23_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram362_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031))).map Grid.toRows)
private def box27686_23_gram363_run0 : Option (Grid 12) := box27686_23_gram363_run0Rows.map Grid.ofRows
private theorem box27686_23_gram363_run0_eq : (box27686_23_gram362_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031)) = box27686_23_gram363_run0 := by decide +kernel

private theorem box27686_23_gram363_run : box27686_23_gram362_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031) = box27686_23_gram363_run0 :=
  box27686_23_gram363_run0_eq

private def box27686_23_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram363_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram363_left : Option (Grid 12) := box27686_23_gram363_leftRows.map Grid.ofRows
private theorem box27686_23_gram363_left_eq : splitChild? row27686Orientation.signs box27686_23_gram363_run0 0 0 1 10 (105745263104631) false = box27686_23_gram363_left := by decide +kernel

private def box27686_23_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram363_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram363_right : Option (Grid 12) := box27686_23_gram363_rightRows.map Grid.ofRows
private theorem box27686_23_gram363_right_eq : splitChild? row27686Orientation.signs box27686_23_gram363_run0 0 0 1 10 (105745263104631) true = box27686_23_gram363_right := by decide +kernel

private def box27686_23_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram363_left.bind (run row27686Orientation.signs 16 0x98108094917484939783807387a184a1847197419180981084738173807387a1))).map Grid.toRows)
private def box27686_23_gram364_run0 : Option (Grid 12) := box27686_23_gram364_run0Rows.map Grid.ofRows
private theorem box27686_23_gram364_run0_eq : (box27686_23_gram363_left.bind (run row27686Orientation.signs 16 0x98108094917484939783807387a184a1847197419180981084738173807387a1)) = box27686_23_gram364_run0 := by decide +kernel

private theorem box27686_23_gram364_run : box27686_23_gram363_left.bind (run row27686Orientation.signs 16 0x98108094917484939783807387a184a1847197419180981084738173807387a1) = box27686_23_gram364_run0 :=
  box27686_23_gram364_run0_eq

def box27686_23_gram364 : Tree 12 := .close 16 0x98108094917484939783807387a184a1847197419180981084738173807387a1
private theorem box27686_23_gram364_checked : box27686_23_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram363_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram364_run (by decide +kernel)

private def box27686_23_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram363_right.bind (run row27686Orientation.signs 24 0x71a881a7879381939873917397319174978387a18193987391739731917497839810917497839810807387a187a3a341))).map Grid.toRows)
private def box27686_23_gram365_run0 : Option (Grid 12) := box27686_23_gram365_run0Rows.map Grid.ofRows
private theorem box27686_23_gram365_run0_eq : (box27686_23_gram363_right.bind (run row27686Orientation.signs 24 0x71a881a7879381939873917397319174978387a18193987391739731917497839810917497839810807387a187a3a341)) = box27686_23_gram365_run0 := by decide +kernel

private theorem box27686_23_gram365_run : box27686_23_gram363_right.bind (run row27686Orientation.signs 24 0x71a881a7879381939873917397319174978387a18193987391739731917497839810917497839810807387a187a3a341) = box27686_23_gram365_run0 :=
  box27686_23_gram365_run0_eq

def box27686_23_gram365 : Tree 12 := .close 24 0x71a881a7879381939873917397319174978387a18193987391739731917497839810917497839810807387a187a3a341
private theorem box27686_23_gram365_checked : box27686_23_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram363_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram365_run (by decide +kernel)

def box27686_23_gram363 : Tree 12 := .split 5 0x87a39143a37143717031 1 10 (105745263104631) box27686_23_gram364 box27686_23_gram365
private theorem box27686_23_gram363_checked : box27686_23_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram362_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram363_run box27686_23_gram363_left_eq box27686_23_gram363_right_eq box27686_23_gram364_checked box27686_23_gram365_checked

private def box27686_23_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram362_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031))).map Grid.toRows)
private def box27686_23_gram366_run0 : Option (Grid 12) := box27686_23_gram366_run0Rows.map Grid.ofRows
private theorem box27686_23_gram366_run0_eq : (box27686_23_gram362_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031)) = box27686_23_gram366_run0 := by decide +kernel

private theorem box27686_23_gram366_run : box27686_23_gram362_right.bind (run row27686Orientation.signs 8 0x87a3a341403184939143a37143717031) = box27686_23_gram366_run0 :=
  box27686_23_gram366_run0_eq

private def box27686_23_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram366_run0 0 0 1 10 (105745263104631) false).map Grid.toRows)
private def box27686_23_gram366_left : Option (Grid 12) := box27686_23_gram366_leftRows.map Grid.ofRows
private theorem box27686_23_gram366_left_eq : splitChild? row27686Orientation.signs box27686_23_gram366_run0 0 0 1 10 (105745263104631) false = box27686_23_gram366_left := by decide +kernel

private def box27686_23_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram366_run0 0 0 1 10 (105745263104631) true).map Grid.toRows)
private def box27686_23_gram366_right : Option (Grid 12) := box27686_23_gram366_rightRows.map Grid.ofRows
private theorem box27686_23_gram366_right_eq : splitChild? row27686Orientation.signs box27686_23_gram366_run0 0 0 1 10 (105745263104631) true = box27686_23_gram366_right := by decide +kernel

private def box27686_23_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram366_left.bind (run row27686Orientation.signs 11 0x981091749783987387a19741918098108173807387a1))).map Grid.toRows)
private def box27686_23_gram367_run0 : Option (Grid 12) := box27686_23_gram367_run0Rows.map Grid.ofRows
private theorem box27686_23_gram367_run0_eq : (box27686_23_gram366_left.bind (run row27686Orientation.signs 11 0x981091749783987387a19741918098108173807387a1)) = box27686_23_gram367_run0 := by decide +kernel

private theorem box27686_23_gram367_run : box27686_23_gram366_left.bind (run row27686Orientation.signs 11 0x981091749783987387a19741918098108173807387a1) = box27686_23_gram367_run0 :=
  box27686_23_gram367_run0_eq

def box27686_23_gram367 : Tree 12 := .close 11 0x981091749783987387a19741918098108173807387a1
private theorem box27686_23_gram367_checked : box27686_23_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram366_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram367_run (by decide +kernel)

private def box27686_23_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram366_right.bind (run row27686Orientation.signs 31 0x807387a18091703171a891748793819397839873917387a19731819098109174978380919810917497839840981084a58573807387a185a175a154a1a471))).map Grid.toRows)
private def box27686_23_gram368_run0 : Option (Grid 12) := box27686_23_gram368_run0Rows.map Grid.ofRows
private theorem box27686_23_gram368_run0_eq : (box27686_23_gram366_right.bind (run row27686Orientation.signs 31 0x807387a18091703171a891748793819397839873917387a19731819098109174978380919810917497839840981084a58573807387a185a175a154a1a471)) = box27686_23_gram368_run0 := by decide +kernel

private theorem box27686_23_gram368_run : box27686_23_gram366_right.bind (run row27686Orientation.signs 31 0x807387a18091703171a891748793819397839873917387a19731819098109174978380919810917497839840981084a58573807387a185a175a154a1a471) = box27686_23_gram368_run0 :=
  box27686_23_gram368_run0_eq

def box27686_23_gram368 : Tree 12 := .close 31 0x807387a18091703171a891748793819397839873917387a19731819098109174978380919810917497839840981084a58573807387a185a175a154a1a471
private theorem box27686_23_gram368_checked : box27686_23_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram366_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram368_run (by decide +kernel)

def box27686_23_gram366 : Tree 12 := .split 8 0x87a3a341403184939143a37143717031 1 10 (105745263104631) box27686_23_gram367 box27686_23_gram368
private theorem box27686_23_gram366_checked : box27686_23_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram366_run box27686_23_gram366_left_eq box27686_23_gram366_right_eq box27686_23_gram367_checked box27686_23_gram368_checked

def box27686_23_gram362 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (7006116209494) box27686_23_gram363 box27686_23_gram366
private theorem box27686_23_gram362_checked : box27686_23_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram360_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram362_run box27686_23_gram362_left_eq box27686_23_gram362_right_eq box27686_23_gram363_checked box27686_23_gram366_checked

def box27686_23_gram360 : Tree 12 := .split 1 0x7031 1 10 (94359057447178) box27686_23_gram361 box27686_23_gram362
private theorem box27686_23_gram360_checked : box27686_23_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram359_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram360_run box27686_23_gram360_left_eq box27686_23_gram360_right_eq box27686_23_gram361_checked box27686_23_gram362_checked

private def box27686_23_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram359_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram369_run0 : Option (Grid 12) := box27686_23_gram369_run0Rows.map Grid.ofRows
private theorem box27686_23_gram369_run0_eq : (box27686_23_gram359_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram369_run0 := by decide +kernel

private theorem box27686_23_gram369_run : box27686_23_gram359_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram369_run0 :=
  box27686_23_gram369_run0_eq

private def box27686_23_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram369_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram369_left : Option (Grid 12) := box27686_23_gram369_leftRows.map Grid.ofRows
private theorem box27686_23_gram369_left_eq : splitChild? row27686Orientation.signs box27686_23_gram369_run0 0 0 1 10 (94359057447178) false = box27686_23_gram369_left := by decide +kernel

private def box27686_23_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram369_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram369_right : Option (Grid 12) := box27686_23_gram369_rightRows.map Grid.ofRows
private theorem box27686_23_gram369_right_eq : splitChild? row27686Orientation.signs box27686_23_gram369_run0 0 0 1 10 (94359057447178) true = box27686_23_gram369_right := by decide +kernel

private def box27686_23_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram369_left.bind (run row27686Orientation.signs 32 0x7193978387a173919781987181307194917497839173807387a180919731703181307194917497839173807387a18091813098107194917497839173807387a1809191749783817387a1984091408173807387a184719731403184a78173914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram370_run0 : Option (Grid 12) := box27686_23_gram370_run0Rows.map Grid.ofRows
private theorem box27686_23_gram370_run0_eq : (box27686_23_gram369_left.bind (run row27686Orientation.signs 32 0x7193978387a173919781987181307194917497839173807387a180919731703181307194917497839173807387a18091813098107194917497839173807387a1809191749783817387a1984091408173807387a184719731403184a78173914387a14371437587a375a154a1a471a371)) = box27686_23_gram370_run0 := by decide +kernel

private def box27686_23_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram370_run0.bind (run row27686Orientation.signs 24 0x7193978387a173919781987181307194917497839173807387a180919731703181307194917497839173807387a18091))).map Grid.toRows)
private def box27686_23_gram370_run32 : Option (Grid 12) := box27686_23_gram370_run32Rows.map Grid.ofRows
private theorem box27686_23_gram370_run32_eq : (box27686_23_gram370_run0.bind (run row27686Orientation.signs 24 0x7193978387a173919781987181307194917497839173807387a180919731703181307194917497839173807387a18091)) = box27686_23_gram370_run32 := by decide +kernel

private theorem box27686_23_gram370_run : box27686_23_gram369_left.bind (run row27686Orientation.signs 56 0x7193978387a173919781987181307194917497839173807387a180919731703181307194917497839173807387a18091813098107194917497839173807387a1809191749783817387a1984091408173807387a184719731403184a78173914387a14371437587a375a154a1a471a371) = box27686_23_gram370_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7193978387a173919781987181307194917497839173807387a180919731703181307194917497839173807387a18091813098107194917497839173807387a1809191749783817387a1984091408173807387a184719731403184a78173914387a14371437587a375a154a1a471a371 box27686_23_gram370_run0_eq (box27686_23_gram370_run32_eq)

def box27686_23_gram370 : Tree 12 := .close 56 0x7193978387a173919781987181307194917497839173807387a180919731703181307194917497839173807387a18091813098107194917497839173807387a1809191749783817387a1984091408173807387a184719731403184a78173914387a14371437587a375a154a1a471a371
private theorem box27686_23_gram370_checked : box27686_23_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram370_run (by decide +kernel)

private def box27686_23_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram369_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_23_gram371_run0 : Option (Grid 12) := box27686_23_gram371_run0Rows.map Grid.ofRows
private theorem box27686_23_gram371_run0_eq : (box27686_23_gram369_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_23_gram371_run0 := by decide +kernel

private theorem box27686_23_gram371_run : box27686_23_gram369_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_23_gram371_run0 :=
  box27686_23_gram371_run0_eq

private def box27686_23_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram371_run0 0 0 3 7 (7006116209494) false).map Grid.toRows)
private def box27686_23_gram371_left : Option (Grid 12) := box27686_23_gram371_leftRows.map Grid.ofRows
private theorem box27686_23_gram371_left_eq : splitChild? row27686Orientation.signs box27686_23_gram371_run0 0 0 3 7 (7006116209494) false = box27686_23_gram371_left := by decide +kernel

private def box27686_23_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram371_run0 0 0 3 7 (7006116209494) true).map Grid.toRows)
private def box27686_23_gram371_right : Option (Grid 12) := box27686_23_gram371_rightRows.map Grid.ofRows
private theorem box27686_23_gram371_right_eq : splitChild? row27686Orientation.signs box27686_23_gram371_run0 0 0 3 7 (7006116209494) true = box27686_23_gram371_right := by decide +kernel

private def box27686_23_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram371_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_23_gram372_run0 : Option (Grid 12) := box27686_23_gram372_run0Rows.map Grid.ofRows
private theorem box27686_23_gram372_run0_eq : (box27686_23_gram371_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_23_gram372_run0 := by decide +kernel

private theorem box27686_23_gram372_run : box27686_23_gram371_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_23_gram372_run0 :=
  box27686_23_gram372_run0_eq

private def box27686_23_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram372_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram372_left : Option (Grid 12) := box27686_23_gram372_leftRows.map Grid.ofRows
private theorem box27686_23_gram372_left_eq : splitChild? row27686Orientation.signs box27686_23_gram372_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram372_left := by decide +kernel

private def box27686_23_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram372_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram372_right : Option (Grid 12) := box27686_23_gram372_rightRows.map Grid.ofRows
private theorem box27686_23_gram372_right_eq : splitChild? row27686Orientation.signs box27686_23_gram372_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram372_right := by decide +kernel

private def box27686_23_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram372_left.bind (run row27686Orientation.signs 32 0x987387a1973181909810719491749783908398739173807387a1809191749783817387a187418493817387a18471874197319840849381738471981087a384738073914387a1a37143717031))).map Grid.toRows)
private def box27686_23_gram373_run0 : Option (Grid 12) := box27686_23_gram373_run0Rows.map Grid.ofRows
private theorem box27686_23_gram373_run0_eq : (box27686_23_gram372_left.bind (run row27686Orientation.signs 32 0x987387a1973181909810719491749783908398739173807387a1809191749783817387a187418493817387a18471874197319840849381738471981087a384738073914387a1a37143717031)) = box27686_23_gram373_run0 := by decide +kernel

private def box27686_23_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram373_run0.bind (run row27686Orientation.signs 6 0x987387a19731819098107194))).map Grid.toRows)
private def box27686_23_gram373_run32 : Option (Grid 12) := box27686_23_gram373_run32Rows.map Grid.ofRows
private theorem box27686_23_gram373_run32_eq : (box27686_23_gram373_run0.bind (run row27686Orientation.signs 6 0x987387a19731819098107194)) = box27686_23_gram373_run32 := by decide +kernel

private theorem box27686_23_gram373_run : box27686_23_gram372_left.bind (run row27686Orientation.signs 38 0x987387a1973181909810719491749783908398739173807387a1809191749783817387a187418493817387a18471874197319840849381738471981087a384738073914387a1a37143717031) = box27686_23_gram373_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x987387a1973181909810719491749783908398739173807387a1809191749783817387a187418493817387a18471874197319840849381738471981087a384738073914387a1a37143717031 box27686_23_gram373_run0_eq (box27686_23_gram373_run32_eq)

def box27686_23_gram373 : Tree 12 := .close 38 0x987387a1973181909810719491749783908398739173807387a1809191749783817387a187418493817387a18471874197319840849381738471981087a384738073914387a1a37143717031
private theorem box27686_23_gram373_checked : box27686_23_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram372_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram373_run (by decide +kernel)

private def box27686_23_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram372_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b79497839873b573917387a197319174b193b7839783817387a18741b3989174817387a18471874198408173807387a184718741817387a18471874184939783817387a1984081738073847153714031327087a3847387a175a1a37143717031))).map Grid.toRows)
private def box27686_23_gram374_run0 : Option (Grid 12) := box27686_23_gram374_run0Rows.map Grid.ofRows
private theorem box27686_23_gram374_run0_eq : (box27686_23_gram372_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781b398b198b79497839873b573917387a197319174b193b7839783817387a18741b3989174817387a18471874198408173807387a184718741817387a18471874184939783817387a1984081738073847153714031327087a3847387a175a1a37143717031)) = box27686_23_gram374_run0 := by decide +kernel

private def box27686_23_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram374_run0.bind (run row27686Orientation.signs 24 0x52b6b573b2735273b753b781b398b198b79497839873b573917387a197319174b193b7839783817387a18741b3989174))).map Grid.toRows)
private def box27686_23_gram374_run32 : Option (Grid 12) := box27686_23_gram374_run32Rows.map Grid.ofRows
private theorem box27686_23_gram374_run32_eq : (box27686_23_gram374_run0.bind (run row27686Orientation.signs 24 0x52b6b573b2735273b753b781b398b198b79497839873b573917387a197319174b193b7839783817387a18741b3989174)) = box27686_23_gram374_run32 := by decide +kernel

private theorem box27686_23_gram374_run : box27686_23_gram372_right.bind (run row27686Orientation.signs 56 0x52b6b573b2735273b753b781b398b198b79497839873b573917387a197319174b193b7839783817387a18741b3989174817387a18471874198408173807387a184718741817387a18471874184939783817387a1984081738073847153714031327087a3847387a175a1a37143717031) = box27686_23_gram374_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b573b2735273b753b781b398b198b79497839873b573917387a197319174b193b7839783817387a18741b3989174817387a18471874198408173807387a184718741817387a18471874184939783817387a1984081738073847153714031327087a3847387a175a1a37143717031 box27686_23_gram374_run0_eq (box27686_23_gram374_run32_eq)

def box27686_23_gram374 : Tree 12 := .close 56 0x52b6b573b2735273b753b781b398b198b79497839873b573917387a197319174b193b7839783817387a18741b3989174817387a18471874198408173807387a184718741817387a18471874184939783817387a1984081738073847153714031327087a3847387a175a1a37143717031
private theorem box27686_23_gram374_checked : box27686_23_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram372_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram374_run (by decide +kernel)

def box27686_23_gram372 : Tree 12 := .split 2 0x87a3a371 1 7 (-82972851789727) box27686_23_gram373 box27686_23_gram374
private theorem box27686_23_gram372_checked : box27686_23_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram371_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram372_run box27686_23_gram372_left_eq box27686_23_gram372_right_eq box27686_23_gram373_checked box27686_23_gram374_checked

private def box27686_23_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram371_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_23_gram375_run0 : Option (Grid 12) := box27686_23_gram375_run0Rows.map Grid.ofRows
private theorem box27686_23_gram375_run0_eq : (box27686_23_gram371_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_23_gram375_run0 := by decide +kernel

private theorem box27686_23_gram375_run : box27686_23_gram371_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_23_gram375_run0 :=
  box27686_23_gram375_run0_eq

private def box27686_23_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram375_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram375_left : Option (Grid 12) := box27686_23_gram375_leftRows.map Grid.ofRows
private theorem box27686_23_gram375_left_eq : splitChild? row27686Orientation.signs box27686_23_gram375_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram375_left := by decide +kernel

private def box27686_23_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram375_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram375_right : Option (Grid 12) := box27686_23_gram375_rightRows.map Grid.ofRows
private theorem box27686_23_gram375_right_eq : splitChild? row27686Orientation.signs box27686_23_gram375_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram375_right := by decide +kernel

private def box27686_23_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram375_left.bind (run row27686Orientation.signs 32 0x987387a19731819098109174978390839873807387a180919740917491738173874187a38493978381738471a34197314031981087a384738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_23_gram376_run0 : Option (Grid 12) := box27686_23_gram376_run0Rows.map Grid.ofRows
private theorem box27686_23_gram376_run0_eq : (box27686_23_gram375_left.bind (run row27686Orientation.signs 32 0x987387a19731819098109174978390839873807387a180919740917491738173874187a38493978381738471a34197314031981087a384738073914387a1a471a37143717031)) = box27686_23_gram376_run0 := by decide +kernel

private def box27686_23_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram376_run0.bind (run row27686Orientation.signs 3 0x987387a19731))).map Grid.toRows)
private def box27686_23_gram376_run32 : Option (Grid 12) := box27686_23_gram376_run32Rows.map Grid.ofRows
private theorem box27686_23_gram376_run32_eq : (box27686_23_gram376_run0.bind (run row27686Orientation.signs 3 0x987387a19731)) = box27686_23_gram376_run32 := by decide +kernel

private theorem box27686_23_gram376_run : box27686_23_gram375_left.bind (run row27686Orientation.signs 35 0x987387a19731819098109174978390839873807387a180919740917491738173874187a38493978381738471a34197314031981087a384738073914387a1a471a37143717031) = box27686_23_gram376_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x987387a19731819098109174978390839873807387a180919740917491738173874187a38493978381738471a34197314031981087a384738073914387a1a471a37143717031 box27686_23_gram376_run0_eq (box27686_23_gram376_run32_eq)

def box27686_23_gram376 : Tree 12 := .close 35 0x987387a19731819098109174978390839873807387a180919740917491738173874187a38493978381738471a34197314031981087a384738073914387a1a471a37143717031
private theorem box27686_23_gram376_checked : box27686_23_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram376_run (by decide +kernel)

private def box27686_23_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram375_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b7949174b193987387a19731b398917497839873817387a19731817387a18741917484939783817387a187419840849352738173847153713270981087a384738073914387a175a1a37143717031))).map Grid.toRows)
private def box27686_23_gram377_run0 : Option (Grid 12) := box27686_23_gram377_run0Rows.map Grid.ofRows
private theorem box27686_23_gram377_run0_eq : (box27686_23_gram375_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b7949174b193987387a19731b398917497839873817387a19731817387a18741917484939783817387a187419840849352738173847153713270981087a384738073914387a175a1a37143717031)) = box27686_23_gram377_run0 := by decide +kernel

private def box27686_23_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram377_run0.bind (run row27686Orientation.signs 14 0x52b6b573b273b753b781b398b198b7949174b193987387a19731b398))).map Grid.toRows)
private def box27686_23_gram377_run32 : Option (Grid 12) := box27686_23_gram377_run32Rows.map Grid.ofRows
private theorem box27686_23_gram377_run32_eq : (box27686_23_gram377_run0.bind (run row27686Orientation.signs 14 0x52b6b573b273b753b781b398b198b7949174b193987387a19731b398)) = box27686_23_gram377_run32 := by decide +kernel

private theorem box27686_23_gram377_run : box27686_23_gram375_right.bind (run row27686Orientation.signs 46 0x52b6b573b273b753b781b398b198b7949174b193987387a19731b398917497839873817387a19731817387a18741917484939783817387a187419840849352738173847153713270981087a384738073914387a175a1a37143717031) = box27686_23_gram377_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b573b273b753b781b398b198b7949174b193987387a19731b398917497839873817387a19731817387a18741917484939783817387a187419840849352738173847153713270981087a384738073914387a175a1a37143717031 box27686_23_gram377_run0_eq (box27686_23_gram377_run32_eq)

def box27686_23_gram377 : Tree 12 := .close 46 0x52b6b573b273b753b781b398b198b7949174b193987387a19731b398917497839873817387a19731817387a18741917484939783817387a187419840849352738173847153713270981087a384738073914387a175a1a37143717031
private theorem box27686_23_gram377_checked : box27686_23_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram375_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram377_run (by decide +kernel)

def box27686_23_gram375 : Tree 12 := .split 2 0x87a3a371 1 7 (-82972851789727) box27686_23_gram376 box27686_23_gram377
private theorem box27686_23_gram375_checked : box27686_23_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram375_run box27686_23_gram375_left_eq box27686_23_gram375_right_eq box27686_23_gram376_checked box27686_23_gram377_checked

def box27686_23_gram371 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (7006116209494) box27686_23_gram372 box27686_23_gram375
private theorem box27686_23_gram371_checked : box27686_23_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram369_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram371_run box27686_23_gram371_left_eq box27686_23_gram371_right_eq box27686_23_gram372_checked box27686_23_gram375_checked

def box27686_23_gram369 : Tree 12 := .split 1 0x7031 1 10 (94359057447178) box27686_23_gram370 box27686_23_gram371
private theorem box27686_23_gram369_checked : box27686_23_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram359_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram369_run box27686_23_gram369_left_eq box27686_23_gram369_right_eq box27686_23_gram370_checked box27686_23_gram371_checked

def box27686_23_gram359 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram360 box27686_23_gram369
theorem box27686_23_gram359_checked : box27686_23_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram333_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram359_run box27686_23_gram359_left_eq box27686_23_gram359_right_eq box27686_23_gram360_checked box27686_23_gram369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
