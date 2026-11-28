module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram349_run : box27686_7_gram348_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram348_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram348_left

private def box27686_7_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram348_left 0 0 3 7 (60510983868484) false).map Grid.toRows)
private def box27686_7_gram349_left : Option (Grid 12) := box27686_7_gram349_leftRows.map Grid.ofRows
private theorem box27686_7_gram349_left_eq : splitChild? row27686Orientation.signs box27686_7_gram348_left 0 0 3 7 (60510983868484) false = box27686_7_gram349_left := by decide +kernel

private def box27686_7_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram348_left 0 0 3 7 (60510983868484) true).map Grid.toRows)
private def box27686_7_gram349_right : Option (Grid 12) := box27686_7_gram349_rightRows.map Grid.ofRows
private theorem box27686_7_gram349_right_eq : splitChild? row27686Orientation.signs box27686_7_gram348_left 0 0 3 7 (60510983868484) true = box27686_7_gram349_right := by decide +kernel

private def box27686_7_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram349_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_7_gram350_run0 : Option (Grid 12) := box27686_7_gram350_run0Rows.map Grid.ofRows
private theorem box27686_7_gram350_run0_eq : (box27686_7_gram349_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_7_gram350_run0 := by decide +kernel

private theorem box27686_7_gram350_run : box27686_7_gram349_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_7_gram350_run0 :=
  box27686_7_gram350_run0_eq

private def box27686_7_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram350_run0 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram350_left : Option (Grid 12) := box27686_7_gram350_leftRows.map Grid.ofRows
private theorem box27686_7_gram350_left_eq : splitChild? row27686Orientation.signs box27686_7_gram350_run0 0 0 1 10 (64341176766531) false = box27686_7_gram350_left := by decide +kernel

private def box27686_7_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram350_run0 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram350_right : Option (Grid 12) := box27686_7_gram350_rightRows.map Grid.ofRows
private theorem box27686_7_gram350_right_eq : splitChild? row27686Orientation.signs box27686_7_gram350_run0 0 0 1 10 (64341176766531) true = box27686_7_gram350_right := by decide +kernel

private theorem box27686_7_gram351_run : box27686_7_gram350_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram350_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram350_left

private def box27686_7_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram350_left 0 0 1 7 (-156457392069958) false).map Grid.toRows)
private def box27686_7_gram351_left : Option (Grid 12) := box27686_7_gram351_leftRows.map Grid.ofRows
private theorem box27686_7_gram351_left_eq : splitChild? row27686Orientation.signs box27686_7_gram350_left 0 0 1 7 (-156457392069958) false = box27686_7_gram351_left := by decide +kernel

private def box27686_7_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram350_left 0 0 1 7 (-156457392069958) true).map Grid.toRows)
private def box27686_7_gram351_right : Option (Grid 12) := box27686_7_gram351_rightRows.map Grid.ofRows
private theorem box27686_7_gram351_right_eq : splitChild? row27686Orientation.signs box27686_7_gram350_left 0 0 1 7 (-156457392069958) true = box27686_7_gram351_right := by decide +kernel

private def box27686_7_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram351_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_7_gram352_run0 : Option (Grid 12) := box27686_7_gram352_run0Rows.map Grid.ofRows
private theorem box27686_7_gram352_run0_eq : (box27686_7_gram351_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_7_gram352_run0 := by decide +kernel

private theorem box27686_7_gram352_run : box27686_7_gram351_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_7_gram352_run0 :=
  box27686_7_gram352_run0_eq

def box27686_7_gram352 : Tree 12 := .close 2 0x31203271
private theorem box27686_7_gram352_checked : box27686_7_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram352_run (by decide +kernel)

private def box27686_7_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram351_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_7_gram353_run0 : Option (Grid 12) := box27686_7_gram353_run0Rows.map Grid.ofRows
private theorem box27686_7_gram353_run0_eq : (box27686_7_gram351_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_7_gram353_run0 := by decide +kernel

private theorem box27686_7_gram353_run : box27686_7_gram351_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_7_gram353_run0 :=
  box27686_7_gram353_run0_eq

private def box27686_7_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram353_run0 0 0 3 7 (36385210052191) false).map Grid.toRows)
private def box27686_7_gram353_left : Option (Grid 12) := box27686_7_gram353_leftRows.map Grid.ofRows
private theorem box27686_7_gram353_left_eq : splitChild? row27686Orientation.signs box27686_7_gram353_run0 0 0 3 7 (36385210052191) false = box27686_7_gram353_left := by decide +kernel

private def box27686_7_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram353_run0 0 0 3 7 (36385210052191) true).map Grid.toRows)
private def box27686_7_gram353_right : Option (Grid 12) := box27686_7_gram353_rightRows.map Grid.ofRows
private theorem box27686_7_gram353_right_eq : splitChild? row27686Orientation.signs box27686_7_gram353_run0 0 0 3 7 (36385210052191) true = box27686_7_gram353_right := by decide +kernel

private theorem box27686_7_gram354_run : box27686_7_gram353_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram353_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram353_left

private def box27686_7_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram353_left 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram354_left : Option (Grid 12) := box27686_7_gram354_leftRows.map Grid.ofRows
private theorem box27686_7_gram354_left_eq : splitChild? row27686Orientation.signs box27686_7_gram353_left 0 0 1 10 (40853768433245) false = box27686_7_gram354_left := by decide +kernel

private def box27686_7_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram353_left 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram354_right : Option (Grid 12) := box27686_7_gram354_rightRows.map Grid.ofRows
private theorem box27686_7_gram354_right_eq : splitChild? row27686Orientation.signs box27686_7_gram353_left 0 0 1 10 (40853768433245) true = box27686_7_gram354_right := by decide +kernel

private def box27686_7_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram354_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471))).map Grid.toRows)
private def box27686_7_gram355_run0 : Option (Grid 12) := box27686_7_gram355_run0Rows.map Grid.ofRows
private theorem box27686_7_gram355_run0_eq : (box27686_7_gram354_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471)) = box27686_7_gram355_run0 := by decide +kernel

private theorem box27686_7_gram355_run : box27686_7_gram354_left.bind (run row27686Orientation.signs 4 0xa34185a154a1a471) = box27686_7_gram355_run0 :=
  box27686_7_gram355_run0_eq

private def box27686_7_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram355_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram355_left : Option (Grid 12) := box27686_7_gram355_leftRows.map Grid.ofRows
private theorem box27686_7_gram355_left_eq : splitChild? row27686Orientation.signs box27686_7_gram355_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram355_left := by decide +kernel

private def box27686_7_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram355_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram355_right : Option (Grid 12) := box27686_7_gram355_rightRows.map Grid.ofRows
private theorem box27686_7_gram355_right_eq : splitChild? row27686Orientation.signs box27686_7_gram355_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram355_right := by decide +kernel

private def box27686_7_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram355_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031))).map Grid.toRows)
private def box27686_7_gram356_run0 : Option (Grid 12) := box27686_7_gram356_run0Rows.map Grid.ofRows
private theorem box27686_7_gram356_run0_eq : (box27686_7_gram355_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031)) = box27686_7_gram356_run0 := by decide +kernel

private theorem box27686_7_gram356_run : box27686_7_gram355_left.bind (run row27686Orientation.signs 11 0x987387a198718741974084a184a59174a47154717031) = box27686_7_gram356_run0 :=
  box27686_7_gram356_run0_eq

def box27686_7_gram356 : Tree 12 := .close 11 0x987387a198718741974084a184a59174a47154717031
private theorem box27686_7_gram356_checked : box27686_7_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram355_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram356_run (by decide +kernel)

private theorem box27686_7_gram357_run : box27686_7_gram355_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram355_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram355_right

private def box27686_7_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram355_right 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram357_left : Option (Grid 12) := box27686_7_gram357_leftRows.map Grid.ofRows
private theorem box27686_7_gram357_left_eq : splitChild? row27686Orientation.signs box27686_7_gram355_right 0 0 3 7 (24322323144044) false = box27686_7_gram357_left := by decide +kernel

private def box27686_7_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram355_right 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram357_right : Option (Grid 12) := box27686_7_gram357_rightRows.map Grid.ofRows
private theorem box27686_7_gram357_right_eq : splitChild? row27686Orientation.signs box27686_7_gram355_right 0 0 3 7 (24322323144044) true = box27686_7_gram357_right := by decide +kernel

private def box27686_7_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram357_left.bind (run row27686Orientation.signs 10 0x987387a1987187a3a341974043714370a3717031))).map Grid.toRows)
private def box27686_7_gram358_run0 : Option (Grid 12) := box27686_7_gram358_run0Rows.map Grid.ofRows
private theorem box27686_7_gram358_run0_eq : (box27686_7_gram357_left.bind (run row27686Orientation.signs 10 0x987387a1987187a3a341974043714370a3717031)) = box27686_7_gram358_run0 := by decide +kernel

private theorem box27686_7_gram358_run : box27686_7_gram357_left.bind (run row27686Orientation.signs 10 0x987387a1987187a3a341974043714370a3717031) = box27686_7_gram358_run0 :=
  box27686_7_gram358_run0_eq

def box27686_7_gram358 : Tree 12 := .close 10 0x987387a1987187a3a341974043714370a3717031
private theorem box27686_7_gram358_checked : box27686_7_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram357_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram358_run (by decide +kernel)

private def box27686_7_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram357_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_7_gram359_run0 : Option (Grid 12) := box27686_7_gram359_run0Rows.map Grid.ofRows
private theorem box27686_7_gram359_run0_eq : (box27686_7_gram357_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_7_gram359_run0 := by decide +kernel

private theorem box27686_7_gram359_run : box27686_7_gram357_right.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_7_gram359_run0 :=
  box27686_7_gram359_run0_eq

def box27686_7_gram359 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_7_gram359_checked : box27686_7_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram357_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram359_run (by decide +kernel)

def box27686_7_gram357 : Tree 12 := .split 0 0x0 3 7 (24322323144044) box27686_7_gram358 box27686_7_gram359
private theorem box27686_7_gram357_checked : box27686_7_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram355_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram357_run box27686_7_gram357_left_eq box27686_7_gram357_right_eq box27686_7_gram358_checked box27686_7_gram359_checked

def box27686_7_gram355 : Tree 12 := .split 4 0xa34185a154a1a471 1 7 (-133886692751531) box27686_7_gram356 box27686_7_gram357
private theorem box27686_7_gram355_checked : box27686_7_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram354_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram355_run box27686_7_gram355_left_eq box27686_7_gram355_right_eq box27686_7_gram356_checked box27686_7_gram357_checked

private def box27686_7_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram354_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_7_gram360_run0 : Option (Grid 12) := box27686_7_gram360_run0Rows.map Grid.ofRows
private theorem box27686_7_gram360_run0_eq : (box27686_7_gram354_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_7_gram360_run0 := by decide +kernel

private theorem box27686_7_gram360_run : box27686_7_gram354_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_7_gram360_run0 :=
  box27686_7_gram360_run0_eq

private def box27686_7_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram360_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram360_left : Option (Grid 12) := box27686_7_gram360_leftRows.map Grid.ofRows
private theorem box27686_7_gram360_left_eq : splitChild? row27686Orientation.signs box27686_7_gram360_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram360_left := by decide +kernel

private def box27686_7_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram360_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram360_right : Option (Grid 12) := box27686_7_gram360_rightRows.map Grid.ofRows
private theorem box27686_7_gram360_right_eq : splitChild? row27686Orientation.signs box27686_7_gram360_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram360_right := by decide +kernel

private def box27686_7_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram360_left.bind (run row27686Orientation.signs 13 0x987387a19871974087a39073a3414370974091749173a4717031))).map Grid.toRows)
private def box27686_7_gram361_run0 : Option (Grid 12) := box27686_7_gram361_run0Rows.map Grid.ofRows
private theorem box27686_7_gram361_run0_eq : (box27686_7_gram360_left.bind (run row27686Orientation.signs 13 0x987387a19871974087a39073a3414370974091749173a4717031)) = box27686_7_gram361_run0 := by decide +kernel

private theorem box27686_7_gram361_run : box27686_7_gram360_left.bind (run row27686Orientation.signs 13 0x987387a19871974087a39073a3414370974091749173a4717031) = box27686_7_gram361_run0 :=
  box27686_7_gram361_run0_eq

def box27686_7_gram361 : Tree 12 := .close 13 0x987387a19871974087a39073a3414370974091749173a4717031
private theorem box27686_7_gram361_checked : box27686_7_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram360_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram361_run (by decide +kernel)

private def box27686_7_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram360_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a4717031))).map Grid.toRows)
private def box27686_7_gram362_run0 : Option (Grid 12) := box27686_7_gram362_run0Rows.map Grid.ofRows
private theorem box27686_7_gram362_run0_eq : (box27686_7_gram360_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a4717031)) = box27686_7_gram362_run0 := by decide +kernel

private theorem box27686_7_gram362_run : box27686_7_gram360_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a4717031) = box27686_7_gram362_run0 :=
  box27686_7_gram362_run0_eq

def box27686_7_gram362 : Tree 12 := .close 10 0x987387a19871974087a3a34143714370a4717031
private theorem box27686_7_gram362_checked : box27686_7_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram360_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram362_run (by decide +kernel)

def box27686_7_gram360 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133886692751531) box27686_7_gram361 box27686_7_gram362
private theorem box27686_7_gram360_checked : box27686_7_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram354_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram360_run box27686_7_gram360_left_eq box27686_7_gram360_right_eq box27686_7_gram361_checked box27686_7_gram362_checked

def box27686_7_gram354 : Tree 12 := .split 0 0x0 1 10 (40853768433245) box27686_7_gram355 box27686_7_gram360
private theorem box27686_7_gram354_checked : box27686_7_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram353_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram354_run box27686_7_gram354_left_eq box27686_7_gram354_right_eq box27686_7_gram355_checked box27686_7_gram360_checked

private def box27686_7_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram353_right.bind (run row27686Orientation.signs 6 0x321021303210923021303271))).map Grid.toRows)
private def box27686_7_gram363_run0 : Option (Grid 12) := box27686_7_gram363_run0Rows.map Grid.ofRows
private theorem box27686_7_gram363_run0_eq : (box27686_7_gram353_right.bind (run row27686Orientation.signs 6 0x321021303210923021303271)) = box27686_7_gram363_run0 := by decide +kernel

private theorem box27686_7_gram363_run : box27686_7_gram353_right.bind (run row27686Orientation.signs 6 0x321021303210923021303271) = box27686_7_gram363_run0 :=
  box27686_7_gram363_run0_eq

private def box27686_7_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram363_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram363_left : Option (Grid 12) := box27686_7_gram363_leftRows.map Grid.ofRows
private theorem box27686_7_gram363_left_eq : splitChild? row27686Orientation.signs box27686_7_gram363_run0 0 0 1 10 (40853768433245) false = box27686_7_gram363_left := by decide +kernel

private def box27686_7_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram363_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram363_right : Option (Grid 12) := box27686_7_gram363_rightRows.map Grid.ofRows
private theorem box27686_7_gram363_right_eq : splitChild? row27686Orientation.signs box27686_7_gram363_run0 0 0 1 10 (40853768433245) true = box27686_7_gram363_right := by decide +kernel

private def box27686_7_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram363_left.bind (run row27686Orientation.signs 2 0x85a154a1))).map Grid.toRows)
private def box27686_7_gram364_run0 : Option (Grid 12) := box27686_7_gram364_run0Rows.map Grid.ofRows
private theorem box27686_7_gram364_run0_eq : (box27686_7_gram363_left.bind (run row27686Orientation.signs 2 0x85a154a1)) = box27686_7_gram364_run0 := by decide +kernel

private theorem box27686_7_gram364_run : box27686_7_gram363_left.bind (run row27686Orientation.signs 2 0x85a154a1) = box27686_7_gram364_run0 :=
  box27686_7_gram364_run0_eq

private def box27686_7_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram364_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram364_left : Option (Grid 12) := box27686_7_gram364_leftRows.map Grid.ofRows
private theorem box27686_7_gram364_left_eq : splitChild? row27686Orientation.signs box27686_7_gram364_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram364_left := by decide +kernel

private def box27686_7_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram364_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram364_right : Option (Grid 12) := box27686_7_gram364_rightRows.map Grid.ofRows
private theorem box27686_7_gram364_right_eq : splitChild? row27686Orientation.signs box27686_7_gram364_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram364_right := by decide +kernel

private def box27686_7_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram364_left.bind (run row27686Orientation.signs 7 0x82a1a25182a782732173a2718731))).map Grid.toRows)
private def box27686_7_gram365_run0 : Option (Grid 12) := box27686_7_gram365_run0Rows.map Grid.ofRows
private theorem box27686_7_gram365_run0_eq : (box27686_7_gram364_left.bind (run row27686Orientation.signs 7 0x82a1a25182a782732173a2718731)) = box27686_7_gram365_run0 := by decide +kernel

private theorem box27686_7_gram365_run : box27686_7_gram364_left.bind (run row27686Orientation.signs 7 0x82a1a25182a782732173a2718731) = box27686_7_gram365_run0 :=
  box27686_7_gram365_run0_eq

def box27686_7_gram365 : Tree 12 := .close 7 0x82a1a25182a782732173a2718731
private theorem box27686_7_gram365_checked : box27686_7_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram365_run (by decide +kernel)

private def box27686_7_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram364_right.bind (run row27686Orientation.signs 6 0x75a1a47154714371a271a071))).map Grid.toRows)
private def box27686_7_gram366_run0 : Option (Grid 12) := box27686_7_gram366_run0Rows.map Grid.ofRows
private theorem box27686_7_gram366_run0_eq : (box27686_7_gram364_right.bind (run row27686Orientation.signs 6 0x75a1a47154714371a271a071)) = box27686_7_gram366_run0 := by decide +kernel

private theorem box27686_7_gram366_run : box27686_7_gram364_right.bind (run row27686Orientation.signs 6 0x75a1a47154714371a271a071) = box27686_7_gram366_run0 :=
  box27686_7_gram366_run0_eq

private def box27686_7_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram366_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram366_left : Option (Grid 12) := box27686_7_gram366_leftRows.map Grid.ofRows
private theorem box27686_7_gram366_left_eq : splitChild? row27686Orientation.signs box27686_7_gram366_run0 0 0 3 7 (48448096960337) false = box27686_7_gram366_left := by decide +kernel

private def box27686_7_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram366_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram366_right : Option (Grid 12) := box27686_7_gram366_rightRows.map Grid.ofRows
private theorem box27686_7_gram366_right_eq : splitChild? row27686Orientation.signs box27686_7_gram366_run0 0 0 3 7 (48448096960337) true = box27686_7_gram366_right := by decide +kernel

private def box27686_7_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram366_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031))).map Grid.toRows)
private def box27686_7_gram367_run0 : Option (Grid 12) := box27686_7_gram367_run0Rows.map Grid.ofRows
private theorem box27686_7_gram367_run0_eq : (box27686_7_gram366_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031)) = box27686_7_gram367_run0 := by decide +kernel

private theorem box27686_7_gram367_run : box27686_7_gram366_left.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3417031) = box27686_7_gram367_run0 :=
  box27686_7_gram367_run0_eq

def box27686_7_gram367 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3417031
private theorem box27686_7_gram367_checked : box27686_7_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram366_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram367_run (by decide +kernel)

private def box27686_7_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram366_right.bind (run row27686Orientation.signs 26 0xa84184a08490984084a58493a073807398529832873282a1a251954192318521213082a795738273527391734371327187317031))).map Grid.toRows)
private def box27686_7_gram368_run0 : Option (Grid 12) := box27686_7_gram368_run0Rows.map Grid.ofRows
private theorem box27686_7_gram368_run0_eq : (box27686_7_gram366_right.bind (run row27686Orientation.signs 26 0xa84184a08490984084a58493a073807398529832873282a1a251954192318521213082a795738273527391734371327187317031)) = box27686_7_gram368_run0 := by decide +kernel

private theorem box27686_7_gram368_run : box27686_7_gram366_right.bind (run row27686Orientation.signs 26 0xa84184a08490984084a58493a073807398529832873282a1a251954192318521213082a795738273527391734371327187317031) = box27686_7_gram368_run0 :=
  box27686_7_gram368_run0_eq

def box27686_7_gram368 : Tree 12 := .close 26 0xa84184a08490984084a58493a073807398529832873282a1a251954192318521213082a795738273527391734371327187317031
private theorem box27686_7_gram368_checked : box27686_7_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram366_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram368_run (by decide +kernel)

def box27686_7_gram366 : Tree 12 := .split 6 0x75a1a47154714371a271a071 3 7 (48448096960337) box27686_7_gram367 box27686_7_gram368
private theorem box27686_7_gram366_checked : box27686_7_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram364_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram366_run box27686_7_gram366_left_eq box27686_7_gram366_right_eq box27686_7_gram367_checked box27686_7_gram368_checked

def box27686_7_gram364 : Tree 12 := .split 2 0x85a154a1 1 7 (-133886692751531) box27686_7_gram365 box27686_7_gram366
private theorem box27686_7_gram364_checked : box27686_7_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram363_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram364_run box27686_7_gram364_left_eq box27686_7_gram364_right_eq box27686_7_gram365_checked box27686_7_gram366_checked

private theorem box27686_7_gram369_run : box27686_7_gram363_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram363_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram363_right

private def box27686_7_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram363_right 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram369_left : Option (Grid 12) := box27686_7_gram369_leftRows.map Grid.ofRows
private theorem box27686_7_gram369_left_eq : splitChild? row27686Orientation.signs box27686_7_gram363_right 0 0 1 7 (-133886692751531) false = box27686_7_gram369_left := by decide +kernel

private def box27686_7_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram363_right 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram369_right : Option (Grid 12) := box27686_7_gram369_rightRows.map Grid.ofRows
private theorem box27686_7_gram369_right_eq : splitChild? row27686Orientation.signs box27686_7_gram363_right 0 0 1 7 (-133886692751531) true = box27686_7_gram369_right := by decide +kernel

private def box27686_7_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram369_left.bind (run row27686Orientation.signs 21 0xa094a983a073a372a281a941a3419870437097402130321082a7827321738073a471a271327187317031))).map Grid.toRows)
private def box27686_7_gram370_run0 : Option (Grid 12) := box27686_7_gram370_run0Rows.map Grid.ofRows
private theorem box27686_7_gram370_run0_eq : (box27686_7_gram369_left.bind (run row27686Orientation.signs 21 0xa094a983a073a372a281a941a3419870437097402130321082a7827321738073a471a271327187317031)) = box27686_7_gram370_run0 := by decide +kernel

private theorem box27686_7_gram370_run : box27686_7_gram369_left.bind (run row27686Orientation.signs 21 0xa094a983a073a372a281a941a3419870437097402130321082a7827321738073a471a271327187317031) = box27686_7_gram370_run0 :=
  box27686_7_gram370_run0_eq

def box27686_7_gram370 : Tree 12 := .close 21 0xa094a983a073a372a281a941a3419870437097402130321082a7827321738073a471a271327187317031
private theorem box27686_7_gram370_checked : box27686_7_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram369_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram370_run (by decide +kernel)

private def box27686_7_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram369_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471))).map Grid.toRows)
private def box27686_7_gram371_run0 : Option (Grid 12) := box27686_7_gram371_run0Rows.map Grid.ofRows
private theorem box27686_7_gram371_run0_eq : (box27686_7_gram369_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471)) = box27686_7_gram371_run0 := by decide +kernel

private theorem box27686_7_gram371_run : box27686_7_gram369_right.bind (run row27686Orientation.signs 5 0xa341435175a154a1a471) = box27686_7_gram371_run0 :=
  box27686_7_gram371_run0_eq

private def box27686_7_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram371_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram371_left : Option (Grid 12) := box27686_7_gram371_leftRows.map Grid.ofRows
private theorem box27686_7_gram371_left_eq : splitChild? row27686Orientation.signs box27686_7_gram371_run0 0 0 3 7 (48448096960337) false = box27686_7_gram371_left := by decide +kernel

private def box27686_7_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram371_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram371_right : Option (Grid 12) := box27686_7_gram371_rightRows.map Grid.ofRows
private theorem box27686_7_gram371_right_eq : splitChild? row27686Orientation.signs box27686_7_gram371_run0 0 0 3 7 (48448096960337) true = box27686_7_gram371_right := by decide +kernel

private def box27686_7_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram371_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031))).map Grid.toRows)
private def box27686_7_gram372_run0 : Option (Grid 12) := box27686_7_gram372_run0Rows.map Grid.ofRows
private theorem box27686_7_gram372_run0_eq : (box27686_7_gram371_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031)) = box27686_7_gram372_run0 := by decide +kernel

private theorem box27686_7_gram372_run : box27686_7_gram371_left.bind (run row27686Orientation.signs 8 0x90839873807387a1974087a3a3717031) = box27686_7_gram372_run0 :=
  box27686_7_gram372_run0_eq

def box27686_7_gram372 : Tree 12 := .close 8 0x90839873807387a1974087a3a3717031
private theorem box27686_7_gram372_checked : box27686_7_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram371_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram372_run (by decide +kernel)

private def box27686_7_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram371_right.bind (run row27686Orientation.signs 30 0xa84184a08490987084a5849385738073873282a1a271879098702130321082738073974082302130321087a3a083a2732173a073a371437132717031))).map Grid.toRows)
private def box27686_7_gram373_run0 : Option (Grid 12) := box27686_7_gram373_run0Rows.map Grid.ofRows
private theorem box27686_7_gram373_run0_eq : (box27686_7_gram371_right.bind (run row27686Orientation.signs 30 0xa84184a08490987084a5849385738073873282a1a271879098702130321082738073974082302130321087a3a083a2732173a073a371437132717031)) = box27686_7_gram373_run0 := by decide +kernel

private theorem box27686_7_gram373_run : box27686_7_gram371_right.bind (run row27686Orientation.signs 30 0xa84184a08490987084a5849385738073873282a1a271879098702130321082738073974082302130321087a3a083a2732173a073a371437132717031) = box27686_7_gram373_run0 :=
  box27686_7_gram373_run0_eq

def box27686_7_gram373 : Tree 12 := .close 30 0xa84184a08490987084a5849385738073873282a1a271879098702130321082738073974082302130321087a3a083a2732173a073a371437132717031
private theorem box27686_7_gram373_checked : box27686_7_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram371_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram373_run (by decide +kernel)

def box27686_7_gram371 : Tree 12 := .split 5 0xa341435175a154a1a471 3 7 (48448096960337) box27686_7_gram372 box27686_7_gram373
private theorem box27686_7_gram371_checked : box27686_7_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram369_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram371_run box27686_7_gram371_left_eq box27686_7_gram371_right_eq box27686_7_gram372_checked box27686_7_gram373_checked

def box27686_7_gram369 : Tree 12 := .split 0 0x0 1 7 (-133886692751531) box27686_7_gram370 box27686_7_gram371
private theorem box27686_7_gram369_checked : box27686_7_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram363_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram369_run box27686_7_gram369_left_eq box27686_7_gram369_right_eq box27686_7_gram370_checked box27686_7_gram371_checked

def box27686_7_gram363 : Tree 12 := .split 6 0x321021303210923021303271 1 10 (40853768433245) box27686_7_gram364 box27686_7_gram369
private theorem box27686_7_gram363_checked : box27686_7_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram353_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram363_run box27686_7_gram363_left_eq box27686_7_gram363_right_eq box27686_7_gram364_checked box27686_7_gram369_checked

def box27686_7_gram353 : Tree 12 := .split 1 0x9741 3 7 (36385210052191) box27686_7_gram354 box27686_7_gram363
private theorem box27686_7_gram353_checked : box27686_7_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram351_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram353_run box27686_7_gram353_left_eq box27686_7_gram353_right_eq box27686_7_gram354_checked box27686_7_gram363_checked

def box27686_7_gram351 : Tree 12 := .split 0 0x0 1 7 (-156457392069958) box27686_7_gram352 box27686_7_gram353
private theorem box27686_7_gram351_checked : box27686_7_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram350_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram351_run box27686_7_gram351_left_eq box27686_7_gram351_right_eq box27686_7_gram352_checked box27686_7_gram353_checked

private theorem box27686_7_gram374_run : box27686_7_gram350_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram350_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram350_right

private def box27686_7_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram350_right 0 0 1 7 (-156457392069958) false).map Grid.toRows)
private def box27686_7_gram374_left : Option (Grid 12) := box27686_7_gram374_leftRows.map Grid.ofRows
private theorem box27686_7_gram374_left_eq : splitChild? row27686Orientation.signs box27686_7_gram350_right 0 0 1 7 (-156457392069958) false = box27686_7_gram374_left := by decide +kernel

private def box27686_7_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram350_right 0 0 1 7 (-156457392069958) true).map Grid.toRows)
private def box27686_7_gram374_right : Option (Grid 12) := box27686_7_gram374_rightRows.map Grid.ofRows
private theorem box27686_7_gram374_right_eq : splitChild? row27686Orientation.signs box27686_7_gram350_right 0 0 1 7 (-156457392069958) true = box27686_7_gram374_right := by decide +kernel

private def box27686_7_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram374_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_7_gram375_run0 : Option (Grid 12) := box27686_7_gram375_run0Rows.map Grid.ofRows
private theorem box27686_7_gram375_run0_eq : (box27686_7_gram374_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_7_gram375_run0 := by decide +kernel

private theorem box27686_7_gram375_run : box27686_7_gram374_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_7_gram375_run0 :=
  box27686_7_gram375_run0_eq

def box27686_7_gram375 : Tree 12 := .close 2 0x31203271
private theorem box27686_7_gram375_checked : box27686_7_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram374_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram375_run (by decide +kernel)

private def box27686_7_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram374_right.bind (run row27686Orientation.signs 2 0xa4719741))).map Grid.toRows)
private def box27686_7_gram376_run0 : Option (Grid 12) := box27686_7_gram376_run0Rows.map Grid.ofRows
private theorem box27686_7_gram376_run0_eq : (box27686_7_gram374_right.bind (run row27686Orientation.signs 2 0xa4719741)) = box27686_7_gram376_run0 := by decide +kernel

private theorem box27686_7_gram376_run : box27686_7_gram374_right.bind (run row27686Orientation.signs 2 0xa4719741) = box27686_7_gram376_run0 :=
  box27686_7_gram376_run0_eq

private def box27686_7_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram376_run0 0 0 3 7 (36385210052191) false).map Grid.toRows)
private def box27686_7_gram376_left : Option (Grid 12) := box27686_7_gram376_leftRows.map Grid.ofRows
private theorem box27686_7_gram376_left_eq : splitChild? row27686Orientation.signs box27686_7_gram376_run0 0 0 3 7 (36385210052191) false = box27686_7_gram376_left := by decide +kernel

private def box27686_7_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram376_run0 0 0 3 7 (36385210052191) true).map Grid.toRows)
private def box27686_7_gram376_right : Option (Grid 12) := box27686_7_gram376_rightRows.map Grid.ofRows
private theorem box27686_7_gram376_right_eq : splitChild? row27686Orientation.signs box27686_7_gram376_run0 0 0 3 7 (36385210052191) true = box27686_7_gram376_right := by decide +kernel

private theorem box27686_7_gram377_run : box27686_7_gram376_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram376_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram376_left

private def box27686_7_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram376_left 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram377_left : Option (Grid 12) := box27686_7_gram377_leftRows.map Grid.ofRows
private theorem box27686_7_gram377_left_eq : splitChild? row27686Orientation.signs box27686_7_gram376_left 0 0 1 10 (87828585099816) false = box27686_7_gram377_left := by decide +kernel

private def box27686_7_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram376_left 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram377_right : Option (Grid 12) := box27686_7_gram377_rightRows.map Grid.ofRows
private theorem box27686_7_gram377_right_eq : splitChild? row27686Orientation.signs box27686_7_gram376_left 0 0 1 10 (87828585099816) true = box27686_7_gram377_right := by decide +kernel

private def box27686_7_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram377_left.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_7_gram378_run0 : Option (Grid 12) := box27686_7_gram378_run0Rows.map Grid.ofRows
private theorem box27686_7_gram378_run0_eq : (box27686_7_gram377_left.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_7_gram378_run0 := by decide +kernel

private theorem box27686_7_gram378_run : box27686_7_gram377_left.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_7_gram378_run0 :=
  box27686_7_gram378_run0_eq

private def box27686_7_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram378_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram378_left : Option (Grid 12) := box27686_7_gram378_leftRows.map Grid.ofRows
private theorem box27686_7_gram378_left_eq : splitChild? row27686Orientation.signs box27686_7_gram378_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram378_left := by decide +kernel

private def box27686_7_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram378_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram378_right : Option (Grid 12) := box27686_7_gram378_rightRows.map Grid.ofRows
private theorem box27686_7_gram378_right_eq : splitChild? row27686Orientation.signs box27686_7_gram378_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram378_right := by decide +kernel

private def box27686_7_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram378_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_7_gram379_run0 : Option (Grid 12) := box27686_7_gram379_run0Rows.map Grid.ofRows
private theorem box27686_7_gram379_run0_eq : (box27686_7_gram378_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a3414371435154a1a4717031)) = box27686_7_gram379_run0 := by decide +kernel

private theorem box27686_7_gram379_run : box27686_7_gram378_left.bind (run row27686Orientation.signs 11 0x987387a19870974087a3a3414371435154a1a4717031) = box27686_7_gram379_run0 :=
  box27686_7_gram379_run0_eq

def box27686_7_gram379 : Tree 12 := .close 11 0x987387a19870974087a3a3414371435154a1a4717031
private theorem box27686_7_gram379_checked : box27686_7_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram378_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram379_run (by decide +kernel)

private def box27686_7_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram378_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_7_gram380_run0 : Option (Grid 12) := box27686_7_gram380_run0Rows.map Grid.ofRows
private theorem box27686_7_gram380_run0_eq : (box27686_7_gram378_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031)) = box27686_7_gram380_run0 := by decide +kernel

private theorem box27686_7_gram380_run : box27686_7_gram378_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a3414031a47143717031) = box27686_7_gram380_run0 :=
  box27686_7_gram380_run0_eq

def box27686_7_gram380 : Tree 12 := .close 10 0x987387a19871974087a3a3414031a47143717031
private theorem box27686_7_gram380_checked : box27686_7_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram378_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram380_run (by decide +kernel)

def box27686_7_gram378 : Tree 12 := .split 2 0x435154a1 1 7 (-133886692751531) box27686_7_gram379 box27686_7_gram380
private theorem box27686_7_gram378_checked : box27686_7_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram377_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram378_run box27686_7_gram378_left_eq box27686_7_gram378_right_eq box27686_7_gram379_checked box27686_7_gram380_checked

private def box27686_7_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram377_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_7_gram381_run0 : Option (Grid 12) := box27686_7_gram381_run0Rows.map Grid.ofRows
private theorem box27686_7_gram381_run0_eq : (box27686_7_gram377_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_7_gram381_run0 := by decide +kernel

private theorem box27686_7_gram381_run : box27686_7_gram377_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_7_gram381_run0 :=
  box27686_7_gram381_run0_eq

private def box27686_7_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram381_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram381_left : Option (Grid 12) := box27686_7_gram381_leftRows.map Grid.ofRows
private theorem box27686_7_gram381_left_eq : splitChild? row27686Orientation.signs box27686_7_gram381_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram381_left := by decide +kernel

private def box27686_7_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram381_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram381_right : Option (Grid 12) := box27686_7_gram381_rightRows.map Grid.ofRows
private theorem box27686_7_gram381_right_eq : splitChild? row27686Orientation.signs box27686_7_gram381_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram381_right := by decide +kernel

private def box27686_7_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram381_left.bind (run row27686Orientation.signs 21 0xa094a983a341a49098708793a98398709740a07390738073974087a3a051a34140315073a47143717031))).map Grid.toRows)
private def box27686_7_gram382_run0 : Option (Grid 12) := box27686_7_gram382_run0Rows.map Grid.ofRows
private theorem box27686_7_gram382_run0_eq : (box27686_7_gram381_left.bind (run row27686Orientation.signs 21 0xa094a983a341a49098708793a98398709740a07390738073974087a3a051a34140315073a47143717031)) = box27686_7_gram382_run0 := by decide +kernel

private theorem box27686_7_gram382_run : box27686_7_gram381_left.bind (run row27686Orientation.signs 21 0xa094a983a341a49098708793a98398709740a07390738073974087a3a051a34140315073a47143717031) = box27686_7_gram382_run0 :=
  box27686_7_gram382_run0_eq

def box27686_7_gram382 : Tree 12 := .close 21 0xa094a983a341a49098708793a98398709740a07390738073974087a3a051a34140315073a47143717031
private theorem box27686_7_gram382_checked : box27686_7_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram381_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram382_run (by decide +kernel)

private def box27686_7_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram381_right.bind (run row27686Orientation.signs 19 0x80a7a0948793a983807387a19871974087a39173a051a34140319740507375a1a47143717031))).map Grid.toRows)
private def box27686_7_gram383_run0 : Option (Grid 12) := box27686_7_gram383_run0Rows.map Grid.ofRows
private theorem box27686_7_gram383_run0_eq : (box27686_7_gram381_right.bind (run row27686Orientation.signs 19 0x80a7a0948793a983807387a19871974087a39173a051a34140319740507375a1a47143717031)) = box27686_7_gram383_run0 := by decide +kernel

private theorem box27686_7_gram383_run : box27686_7_gram381_right.bind (run row27686Orientation.signs 19 0x80a7a0948793a983807387a19871974087a39173a051a34140319740507375a1a47143717031) = box27686_7_gram383_run0 :=
  box27686_7_gram383_run0_eq

def box27686_7_gram383 : Tree 12 := .close 19 0x80a7a0948793a983807387a19871974087a39173a051a34140319740507375a1a47143717031
private theorem box27686_7_gram383_checked : box27686_7_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram381_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram383_run (by decide +kernel)

def box27686_7_gram381 : Tree 12 := .split 3 0x435154a1a941 1 7 (-133886692751531) box27686_7_gram382 box27686_7_gram383
private theorem box27686_7_gram381_checked : box27686_7_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram377_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram381_run box27686_7_gram381_left_eq box27686_7_gram381_right_eq box27686_7_gram382_checked box27686_7_gram383_checked

def box27686_7_gram377 : Tree 12 := .split 0 0x0 1 10 (87828585099816) box27686_7_gram378 box27686_7_gram381
private theorem box27686_7_gram377_checked : box27686_7_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram376_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram377_run box27686_7_gram377_left_eq box27686_7_gram377_right_eq box27686_7_gram378_checked box27686_7_gram381_checked

private def box27686_7_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram376_right.bind (run row27686Orientation.signs 3 0x321021737031))).map Grid.toRows)
private def box27686_7_gram384_run0 : Option (Grid 12) := box27686_7_gram384_run0Rows.map Grid.ofRows
private theorem box27686_7_gram384_run0_eq : (box27686_7_gram376_right.bind (run row27686Orientation.signs 3 0x321021737031)) = box27686_7_gram384_run0 := by decide +kernel

private theorem box27686_7_gram384_run : box27686_7_gram376_right.bind (run row27686Orientation.signs 3 0x321021737031) = box27686_7_gram384_run0 :=
  box27686_7_gram384_run0_eq

private def box27686_7_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram384_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram384_left : Option (Grid 12) := box27686_7_gram384_leftRows.map Grid.ofRows
private theorem box27686_7_gram384_left_eq : splitChild? row27686Orientation.signs box27686_7_gram384_run0 0 0 1 10 (87828585099816) false = box27686_7_gram384_left := by decide +kernel

private def box27686_7_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram384_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram384_right : Option (Grid 12) := box27686_7_gram384_rightRows.map Grid.ofRows
private theorem box27686_7_gram384_right_eq : splitChild? row27686Orientation.signs box27686_7_gram384_run0 0 0 1 10 (87828585099816) true = box27686_7_gram384_right := by decide +kernel

private def box27686_7_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram384_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_7_gram385_run0 : Option (Grid 12) := box27686_7_gram385_run0Rows.map Grid.ofRows
private theorem box27686_7_gram385_run0_eq : (box27686_7_gram384_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_7_gram385_run0 := by decide +kernel

private theorem box27686_7_gram385_run : box27686_7_gram384_left.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_7_gram385_run0 :=
  box27686_7_gram385_run0_eq

private def box27686_7_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram385_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram385_left : Option (Grid 12) := box27686_7_gram385_leftRows.map Grid.ofRows
private theorem box27686_7_gram385_left_eq : splitChild? row27686Orientation.signs box27686_7_gram385_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram385_left := by decide +kernel

private def box27686_7_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram385_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram385_right : Option (Grid 12) := box27686_7_gram385_rightRows.map Grid.ofRows
private theorem box27686_7_gram385_right_eq : splitChild? row27686Orientation.signs box27686_7_gram385_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram385_right := by decide +kernel

private def box27686_7_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram385_left.bind (run row27686Orientation.signs 23 0xa094a983a0739073a051a941a3414031a3219870974021303210a27321738073507375a1a4714371a27132717031))).map Grid.toRows)
private def box27686_7_gram386_run0 : Option (Grid 12) := box27686_7_gram386_run0Rows.map Grid.ofRows
private theorem box27686_7_gram386_run0_eq : (box27686_7_gram385_left.bind (run row27686Orientation.signs 23 0xa094a983a0739073a051a941a3414031a3219870974021303210a27321738073507375a1a4714371a27132717031)) = box27686_7_gram386_run0 := by decide +kernel

private theorem box27686_7_gram386_run : box27686_7_gram385_left.bind (run row27686Orientation.signs 23 0xa094a983a0739073a051a941a3414031a3219870974021303210a27321738073507375a1a4714371a27132717031) = box27686_7_gram386_run0 :=
  box27686_7_gram386_run0_eq

def box27686_7_gram386 : Tree 12 := .close 23 0xa094a983a0739073a051a941a3414031a3219870974021303210a27321738073507375a1a4714371a27132717031
private theorem box27686_7_gram386_checked : box27686_7_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram385_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram386_run (by decide +kernel)

private def box27686_7_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram385_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_7_gram387_run0 : Option (Grid 12) := box27686_7_gram387_run0Rows.map Grid.ofRows
private theorem box27686_7_gram387_run0_eq : (box27686_7_gram385_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371)) = box27686_7_gram387_run0 := by decide +kernel

private theorem box27686_7_gram387_run : box27686_7_gram385_right.bind (run row27686Orientation.signs 10 0x90839873807387a1974087a3a3414031a4714371) = box27686_7_gram387_run0 :=
  box27686_7_gram387_run0_eq

def box27686_7_gram387 : Tree 12 := .close 10 0x90839873807387a1974087a3a3414031a4714371
private theorem box27686_7_gram387_checked : box27686_7_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram385_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram387_run (by decide +kernel)

def box27686_7_gram385 : Tree 12 := .split 4 0xa341435154a1a471 1 7 (-133886692751531) box27686_7_gram386 box27686_7_gram387
private theorem box27686_7_gram385_checked : box27686_7_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram384_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram385_run box27686_7_gram385_left_eq box27686_7_gram385_right_eq box27686_7_gram386_checked box27686_7_gram387_checked

private def box27686_7_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram384_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941))).map Grid.toRows)
private def box27686_7_gram388_run0 : Option (Grid 12) := box27686_7_gram388_run0Rows.map Grid.ofRows
private theorem box27686_7_gram388_run0_eq : (box27686_7_gram384_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941)) = box27686_7_gram388_run0 := by decide +kernel

private theorem box27686_7_gram388_run : box27686_7_gram384_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a941) = box27686_7_gram388_run0 :=
  box27686_7_gram388_run0_eq

private def box27686_7_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram388_run0 0 0 1 7 (-133886692751531) false).map Grid.toRows)
private def box27686_7_gram388_left : Option (Grid 12) := box27686_7_gram388_leftRows.map Grid.ofRows
private theorem box27686_7_gram388_left_eq : splitChild? row27686Orientation.signs box27686_7_gram388_run0 0 0 1 7 (-133886692751531) false = box27686_7_gram388_left := by decide +kernel

private def box27686_7_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram388_run0 0 0 1 7 (-133886692751531) true).map Grid.toRows)
private def box27686_7_gram388_right : Option (Grid 12) := box27686_7_gram388_rightRows.map Grid.ofRows
private theorem box27686_7_gram388_right_eq : splitChild? row27686Orientation.signs box27686_7_gram388_run0 0 0 1 7 (-133886692751531) true = box27686_7_gram388_right := by decide +kernel

private def box27686_7_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram388_left.bind (run row27686Orientation.signs 15 0xa9839871a34187a09870a370a94097409173a0738073a471437187317031))).map Grid.toRows)
private def box27686_7_gram389_run0 : Option (Grid 12) := box27686_7_gram389_run0Rows.map Grid.ofRows
private theorem box27686_7_gram389_run0_eq : (box27686_7_gram388_left.bind (run row27686Orientation.signs 15 0xa9839871a34187a09870a370a94097409173a0738073a471437187317031)) = box27686_7_gram389_run0 := by decide +kernel

private theorem box27686_7_gram389_run : box27686_7_gram388_left.bind (run row27686Orientation.signs 15 0xa9839871a34187a09870a370a94097409173a0738073a471437187317031) = box27686_7_gram389_run0 :=
  box27686_7_gram389_run0_eq

def box27686_7_gram389 : Tree 12 := .close 15 0xa9839871a34187a09870a370a94097409173a0738073a471437187317031
private theorem box27686_7_gram389_checked : box27686_7_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram388_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram389_run (by decide +kernel)

private def box27686_7_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram388_right.bind (run row27686Orientation.signs 6 0x87a3a341435154a1a4714371))).map Grid.toRows)
private def box27686_7_gram390_run0 : Option (Grid 12) := box27686_7_gram390_run0Rows.map Grid.ofRows
private theorem box27686_7_gram390_run0_eq : (box27686_7_gram388_right.bind (run row27686Orientation.signs 6 0x87a3a341435154a1a4714371)) = box27686_7_gram390_run0 := by decide +kernel

private theorem box27686_7_gram390_run : box27686_7_gram388_right.bind (run row27686Orientation.signs 6 0x87a3a341435154a1a4714371) = box27686_7_gram390_run0 :=
  box27686_7_gram390_run0_eq

private def box27686_7_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram390_run0 0 0 3 7 (48448096960337) false).map Grid.toRows)
private def box27686_7_gram390_left : Option (Grid 12) := box27686_7_gram390_leftRows.map Grid.ofRows
private theorem box27686_7_gram390_left_eq : splitChild? row27686Orientation.signs box27686_7_gram390_run0 0 0 3 7 (48448096960337) false = box27686_7_gram390_left := by decide +kernel

private def box27686_7_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram390_run0 0 0 3 7 (48448096960337) true).map Grid.toRows)
private def box27686_7_gram390_right : Option (Grid 12) := box27686_7_gram390_rightRows.map Grid.ofRows
private theorem box27686_7_gram390_right_eq : splitChild? row27686Orientation.signs box27686_7_gram390_run0 0 0 3 7 (48448096960337) true = box27686_7_gram390_right := by decide +kernel

private def box27686_7_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram390_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031))).map Grid.toRows)
private def box27686_7_gram391_run0 : Option (Grid 12) := box27686_7_gram391_run0Rows.map Grid.ofRows
private theorem box27686_7_gram391_run0_eq : (box27686_7_gram390_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031)) = box27686_7_gram391_run0 := by decide +kernel

private theorem box27686_7_gram391_run : box27686_7_gram390_left.bind (run row27686Orientation.signs 9 0x987387a19870974087a380a3a073a3717031) = box27686_7_gram391_run0 :=
  box27686_7_gram391_run0_eq

def box27686_7_gram391 : Tree 12 := .close 9 0x987387a19870974087a380a3a073a3717031
private theorem box27686_7_gram391_checked : box27686_7_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram390_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram391_run (by decide +kernel)

private def box27686_7_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram390_right.bind (run row27686Orientation.signs 10 0x987387a1987187a0879097409173a07380737031))).map Grid.toRows)
private def box27686_7_gram392_run0 : Option (Grid 12) := box27686_7_gram392_run0Rows.map Grid.ofRows
private theorem box27686_7_gram392_run0_eq : (box27686_7_gram390_right.bind (run row27686Orientation.signs 10 0x987387a1987187a0879097409173a07380737031)) = box27686_7_gram392_run0 := by decide +kernel

private theorem box27686_7_gram392_run : box27686_7_gram390_right.bind (run row27686Orientation.signs 10 0x987387a1987187a0879097409173a07380737031) = box27686_7_gram392_run0 :=
  box27686_7_gram392_run0_eq

def box27686_7_gram392 : Tree 12 := .close 10 0x987387a1987187a0879097409173a07380737031
private theorem box27686_7_gram392_checked : box27686_7_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram390_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram392_run (by decide +kernel)

def box27686_7_gram390 : Tree 12 := .split 6 0x87a3a341435154a1a4714371 3 7 (48448096960337) box27686_7_gram391 box27686_7_gram392
private theorem box27686_7_gram390_checked : box27686_7_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram388_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram390_run box27686_7_gram390_left_eq box27686_7_gram390_right_eq box27686_7_gram391_checked box27686_7_gram392_checked

def box27686_7_gram388 : Tree 12 := .split 5 0xa051a341507375a1a941 1 7 (-133886692751531) box27686_7_gram389 box27686_7_gram390
private theorem box27686_7_gram388_checked : box27686_7_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram384_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram388_run box27686_7_gram388_left_eq box27686_7_gram388_right_eq box27686_7_gram389_checked box27686_7_gram390_checked

def box27686_7_gram384 : Tree 12 := .split 3 0x321021737031 1 10 (87828585099816) box27686_7_gram385 box27686_7_gram388
private theorem box27686_7_gram384_checked : box27686_7_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram376_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram384_run box27686_7_gram384_left_eq box27686_7_gram384_right_eq box27686_7_gram385_checked box27686_7_gram388_checked

def box27686_7_gram376 : Tree 12 := .split 2 0xa4719741 3 7 (36385210052191) box27686_7_gram377 box27686_7_gram384
private theorem box27686_7_gram376_checked : box27686_7_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram376_run box27686_7_gram376_left_eq box27686_7_gram376_right_eq box27686_7_gram377_checked box27686_7_gram384_checked

def box27686_7_gram374 : Tree 12 := .split 0 0x0 1 7 (-156457392069958) box27686_7_gram375 box27686_7_gram376
private theorem box27686_7_gram374_checked : box27686_7_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram350_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram374_run box27686_7_gram374_left_eq box27686_7_gram374_right_eq box27686_7_gram375_checked box27686_7_gram376_checked

def box27686_7_gram350 : Tree 12 := .split 1 0x9173 1 10 (64341176766531) box27686_7_gram351 box27686_7_gram374
private theorem box27686_7_gram350_checked : box27686_7_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram349_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram350_run box27686_7_gram350_left_eq box27686_7_gram350_right_eq box27686_7_gram351_checked box27686_7_gram374_checked

private def box27686_7_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram349_right.bind (run row27686Orientation.signs 26 0x3210807371327032a4719231703173215021213032107132213032108273917321303210a2732130321087319230823021303271))).map Grid.toRows)
private def box27686_7_gram393_run0 : Option (Grid 12) := box27686_7_gram393_run0Rows.map Grid.ofRows
private theorem box27686_7_gram393_run0_eq : (box27686_7_gram349_right.bind (run row27686Orientation.signs 26 0x3210807371327032a4719231703173215021213032107132213032108273917321303210a2732130321087319230823021303271)) = box27686_7_gram393_run0 := by decide +kernel

private theorem box27686_7_gram393_run : box27686_7_gram349_right.bind (run row27686Orientation.signs 26 0x3210807371327032a4719231703173215021213032107132213032108273917321303210a2732130321087319230823021303271) = box27686_7_gram393_run0 :=
  box27686_7_gram393_run0_eq

private def box27686_7_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram393_run0 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram393_left : Option (Grid 12) := box27686_7_gram393_leftRows.map Grid.ofRows
private theorem box27686_7_gram393_left_eq : splitChild? row27686Orientation.signs box27686_7_gram393_run0 0 0 1 10 (64341176766531) false = box27686_7_gram393_left := by decide +kernel

private def box27686_7_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram393_run0 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram393_right : Option (Grid 12) := box27686_7_gram393_rightRows.map Grid.ofRows
private theorem box27686_7_gram393_right_eq : splitChild? row27686Orientation.signs box27686_7_gram393_run0 0 0 1 10 (64341176766531) true = box27686_7_gram393_right := by decide +kernel

private def box27686_7_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram393_left.bind (run row27686Orientation.signs 13 0x80a7a094a983a083a0738073a3729832873282a1a281a471a271))).map Grid.toRows)
private def box27686_7_gram394_run0 : Option (Grid 12) := box27686_7_gram394_run0Rows.map Grid.ofRows
private theorem box27686_7_gram394_run0_eq : (box27686_7_gram393_left.bind (run row27686Orientation.signs 13 0x80a7a094a983a083a0738073a3729832873282a1a281a471a271)) = box27686_7_gram394_run0 := by decide +kernel

private theorem box27686_7_gram394_run : box27686_7_gram393_left.bind (run row27686Orientation.signs 13 0x80a7a094a983a083a0738073a3729832873282a1a281a471a271) = box27686_7_gram394_run0 :=
  box27686_7_gram394_run0_eq

def box27686_7_gram394 : Tree 12 := .close 13 0x80a7a094a983a083a0738073a3729832873282a1a281a471a271
private theorem box27686_7_gram394_checked : box27686_7_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram393_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram394_run (by decide +kernel)

private def box27686_7_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram393_right.bind (run row27686Orientation.signs 32 0x87a1874187a084a0a4908490a098a0978193a9839873807398a087a087909870a94097408493a9838073403187a098708073435187a0a0735471a32175a1a4714371a271a051a9419741))).map Grid.toRows)
private def box27686_7_gram395_run0 : Option (Grid 12) := box27686_7_gram395_run0Rows.map Grid.ofRows
private theorem box27686_7_gram395_run0_eq : (box27686_7_gram393_right.bind (run row27686Orientation.signs 32 0x87a1874187a084a0a4908490a098a0978193a9839873807398a087a087909870a94097408493a9838073403187a098708073435187a0a0735471a32175a1a4714371a271a051a9419741)) = box27686_7_gram395_run0 := by decide +kernel

private def box27686_7_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram395_run0.bind (run row27686Orientation.signs 5 0x87a1874187a084a0a490))).map Grid.toRows)
private def box27686_7_gram395_run32 : Option (Grid 12) := box27686_7_gram395_run32Rows.map Grid.ofRows
private theorem box27686_7_gram395_run32_eq : (box27686_7_gram395_run0.bind (run row27686Orientation.signs 5 0x87a1874187a084a0a490)) = box27686_7_gram395_run32 := by decide +kernel

private theorem box27686_7_gram395_run : box27686_7_gram393_right.bind (run row27686Orientation.signs 37 0x87a1874187a084a0a4908490a098a0978193a9839873807398a087a087909870a94097408493a9838073403187a098708073435187a0a0735471a32175a1a4714371a271a051a9419741) = box27686_7_gram395_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x87a1874187a084a0a4908490a098a0978193a9839873807398a087a087909870a94097408493a9838073403187a098708073435187a0a0735471a32175a1a4714371a271a051a9419741 box27686_7_gram395_run0_eq (box27686_7_gram395_run32_eq)

def box27686_7_gram395 : Tree 12 := .close 37 0x87a1874187a084a0a4908490a098a0978193a9839873807398a087a087909870a94097408493a9838073403187a098708073435187a0a0735471a32175a1a4714371a271a051a9419741
private theorem box27686_7_gram395_checked : box27686_7_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram393_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram395_run (by decide +kernel)

def box27686_7_gram393 : Tree 12 := .split 26 0x3210807371327032a4719231703173215021213032107132213032108273917321303210a2732130321087319230823021303271 1 10 (64341176766531) box27686_7_gram394 box27686_7_gram395
private theorem box27686_7_gram393_checked : box27686_7_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram393_run box27686_7_gram393_left_eq box27686_7_gram393_right_eq box27686_7_gram394_checked box27686_7_gram395_checked

def box27686_7_gram349 : Tree 12 := .split 0 0x0 3 7 (60510983868484) box27686_7_gram350 box27686_7_gram393
theorem box27686_7_gram349_checked : box27686_7_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram348_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram349_run box27686_7_gram349_left_eq box27686_7_gram349_right_eq box27686_7_gram350_checked box27686_7_gram393_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
