module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_9_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram362_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_9_gram363_run0 : Option (Grid 12) := box27034_9_gram363_run0Rows.map Grid.ofRows
private theorem box27034_9_gram363_run0_eq : (box27034_9_gram362_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_9_gram363_run0 := by decide +kernel

private theorem box27034_9_gram363_run : box27034_9_gram362_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_9_gram363_run0 :=
  box27034_9_gram363_run0_eq

private def box27034_9_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram363_run0 0 0 4 6 (-115399824534878) false).map Grid.toRows)
private def box27034_9_gram363_left : Option (Grid 12) := box27034_9_gram363_leftRows.map Grid.ofRows
private theorem box27034_9_gram363_left_eq : splitChild? row27034Orientation.signs box27034_9_gram363_run0 0 0 4 6 (-115399824534878) false = box27034_9_gram363_left := by decide +kernel

private def box27034_9_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram363_run0 0 0 4 6 (-115399824534878) true).map Grid.toRows)
private def box27034_9_gram363_right : Option (Grid 12) := box27034_9_gram363_rightRows.map Grid.ofRows
private theorem box27034_9_gram363_right_eq : splitChild? row27034Orientation.signs box27034_9_gram363_run0 0 0 4 6 (-115399824534878) true = box27034_9_gram363_right := by decide +kernel

private def box27034_9_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram363_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_9_gram364_run0 : Option (Grid 12) := box27034_9_gram364_run0Rows.map Grid.ofRows
private theorem box27034_9_gram364_run0_eq : (box27034_9_gram363_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_9_gram364_run0 := by decide +kernel

private theorem box27034_9_gram364_run : box27034_9_gram363_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_9_gram364_run0 :=
  box27034_9_gram364_run0_eq

private def box27034_9_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram364_run0 0 0 0 11 (160487578222319) false).map Grid.toRows)
private def box27034_9_gram364_left : Option (Grid 12) := box27034_9_gram364_leftRows.map Grid.ofRows
private theorem box27034_9_gram364_left_eq : splitChild? row27034Orientation.signs box27034_9_gram364_run0 0 0 0 11 (160487578222319) false = box27034_9_gram364_left := by decide +kernel

private def box27034_9_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram364_run0 0 0 0 11 (160487578222319) true).map Grid.toRows)
private def box27034_9_gram364_right : Option (Grid 12) := box27034_9_gram364_rightRows.map Grid.ofRows
private theorem box27034_9_gram364_right_eq : splitChild? row27034Orientation.signs box27034_9_gram364_run0 0 0 0 11 (160487578222319) true = box27034_9_gram364_right := by decide +kernel

private theorem box27034_9_gram365_run : box27034_9_gram364_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram364_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram364_left

private def box27034_9_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram364_left 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram365_left : Option (Grid 12) := box27034_9_gram365_leftRows.map Grid.ofRows
private theorem box27034_9_gram365_left_eq : splitChild? row27034Orientation.signs box27034_9_gram364_left 0 0 0 6 (69358615698395) false = box27034_9_gram365_left := by decide +kernel

private def box27034_9_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram364_left 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram365_right : Option (Grid 12) := box27034_9_gram365_rightRows.map Grid.ofRows
private theorem box27034_9_gram365_right_eq : splitChild? row27034Orientation.signs box27034_9_gram364_left 0 0 0 6 (69358615698395) true = box27034_9_gram365_right := by decide +kernel

private theorem box27034_9_gram366_run : box27034_9_gram365_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram365_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram365_left

private def box27034_9_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram365_left 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram366_left : Option (Grid 12) := box27034_9_gram366_leftRows.map Grid.ofRows
private theorem box27034_9_gram366_left_eq : splitChild? row27034Orientation.signs box27034_9_gram365_left 0 0 4 6 (-161441033371360) false = box27034_9_gram366_left := by decide +kernel

private def box27034_9_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram365_left 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram366_right : Option (Grid 12) := box27034_9_gram366_rightRows.map Grid.ofRows
private theorem box27034_9_gram366_right_eq : splitChild? row27034Orientation.signs box27034_9_gram365_left 0 0 4 6 (-161441033371360) true = box27034_9_gram366_right := by decide +kernel

private def box27034_9_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram366_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_9_gram367_run0 : Option (Grid 12) := box27034_9_gram367_run0Rows.map Grid.ofRows
private theorem box27034_9_gram367_run0_eq : (box27034_9_gram366_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_9_gram367_run0 := by decide +kernel

private theorem box27034_9_gram367_run : box27034_9_gram366_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_9_gram367_run0 :=
  box27034_9_gram367_run0_eq

private def box27034_9_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram367_run0 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram367_left : Option (Grid 12) := box27034_9_gram367_leftRows.map Grid.ofRows
private theorem box27034_9_gram367_left_eq : splitChild? row27034Orientation.signs box27034_9_gram367_run0 0 0 0 11 (136990246229558) false = box27034_9_gram367_left := by decide +kernel

private def box27034_9_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram367_run0 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram367_right : Option (Grid 12) := box27034_9_gram367_rightRows.map Grid.ofRows
private theorem box27034_9_gram367_right_eq : splitChild? row27034Orientation.signs box27034_9_gram367_run0 0 0 0 11 (136990246229558) true = box27034_9_gram367_right := by decide +kernel

private def box27034_9_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram367_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_9_gram368_run0 : Option (Grid 12) := box27034_9_gram368_run0Rows.map Grid.ofRows
private theorem box27034_9_gram368_run0_eq : (box27034_9_gram367_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_9_gram368_run0 := by decide +kernel

private theorem box27034_9_gram368_run : box27034_9_gram367_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_9_gram368_run0 :=
  box27034_9_gram368_run0_eq

private def box27034_9_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram368_run0 0 0 0 6 (46338011280154) false).map Grid.toRows)
private def box27034_9_gram368_left : Option (Grid 12) := box27034_9_gram368_leftRows.map Grid.ofRows
private theorem box27034_9_gram368_left_eq : splitChild? row27034Orientation.signs box27034_9_gram368_run0 0 0 0 6 (46338011280154) false = box27034_9_gram368_left := by decide +kernel

private def box27034_9_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram368_run0 0 0 0 6 (46338011280154) true).map Grid.toRows)
private def box27034_9_gram368_right : Option (Grid 12) := box27034_9_gram368_rightRows.map Grid.ofRows
private theorem box27034_9_gram368_right_eq : splitChild? row27034Orientation.signs box27034_9_gram368_run0 0 0 0 6 (46338011280154) true = box27034_9_gram368_right := by decide +kernel

private def box27034_9_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram368_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_9_gram369_run0 : Option (Grid 12) := box27034_9_gram369_run0Rows.map Grid.ofRows
private theorem box27034_9_gram369_run0_eq : (box27034_9_gram368_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_9_gram369_run0 := by decide +kernel

private theorem box27034_9_gram369_run : box27034_9_gram368_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_9_gram369_run0 :=
  box27034_9_gram369_run0_eq

private def box27034_9_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram369_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram369_left : Option (Grid 12) := box27034_9_gram369_leftRows.map Grid.ofRows
private theorem box27034_9_gram369_left_eq : splitChild? row27034Orientation.signs box27034_9_gram369_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram369_left := by decide +kernel

private def box27034_9_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram369_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram369_right : Option (Grid 12) := box27034_9_gram369_rightRows.map Grid.ofRows
private theorem box27034_9_gram369_right_eq : splitChild? row27034Orientation.signs box27034_9_gram369_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram369_right := by decide +kernel

private def box27034_9_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram369_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_9_gram370_run0 : Option (Grid 12) := box27034_9_gram370_run0Rows.map Grid.ofRows
private theorem box27034_9_gram370_run0_eq : (box27034_9_gram369_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_9_gram370_run0 := by decide +kernel

private theorem box27034_9_gram370_run : box27034_9_gram369_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_9_gram370_run0 :=
  box27034_9_gram370_run0_eq

def box27034_9_gram370 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_9_gram370_checked : box27034_9_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram369_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram370_run (by decide +kernel)

private def box27034_9_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram369_right.bind (run row27034Orientation.signs 2 0xb054b460))).map Grid.toRows)
private def box27034_9_gram371_run0 : Option (Grid 12) := box27034_9_gram371_run0Rows.map Grid.ofRows
private theorem box27034_9_gram371_run0_eq : (box27034_9_gram369_right.bind (run row27034Orientation.signs 2 0xb054b460)) = box27034_9_gram371_run0 := by decide +kernel

private theorem box27034_9_gram371_run : box27034_9_gram369_right.bind (run row27034Orientation.signs 2 0xb054b460) = box27034_9_gram371_run0 :=
  box27034_9_gram371_run0_eq

def box27034_9_gram371 : Tree 12 := .close 2 0xb054b460
private theorem box27034_9_gram371_checked : box27034_9_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram369_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram371_run (by decide +kernel)

def box27034_9_gram369 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-184461637789601) box27034_9_gram370 box27034_9_gram371
private theorem box27034_9_gram369_checked : box27034_9_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram368_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram369_run box27034_9_gram369_left_eq box27034_9_gram369_right_eq box27034_9_gram370_checked box27034_9_gram371_checked

private theorem box27034_9_gram372_run : box27034_9_gram368_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram368_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram368_right

private def box27034_9_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram368_right 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram372_left : Option (Grid 12) := box27034_9_gram372_leftRows.map Grid.ofRows
private theorem box27034_9_gram372_left_eq : splitChild? row27034Orientation.signs box27034_9_gram368_right 0 0 4 6 (-184461637789601) false = box27034_9_gram372_left := by decide +kernel

private def box27034_9_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram368_right 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram372_right : Option (Grid 12) := box27034_9_gram372_rightRows.map Grid.ofRows
private theorem box27034_9_gram372_right_eq : splitChild? row27034Orientation.signs box27034_9_gram368_right 0 0 4 6 (-184461637789601) true = box27034_9_gram372_right := by decide +kernel

private def box27034_9_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram372_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_9_gram373_run0 : Option (Grid 12) := box27034_9_gram373_run0Rows.map Grid.ofRows
private theorem box27034_9_gram373_run0_eq : (box27034_9_gram372_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_9_gram373_run0 := by decide +kernel

private theorem box27034_9_gram373_run : box27034_9_gram372_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_9_gram373_run0 :=
  box27034_9_gram373_run0_eq

def box27034_9_gram373 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_9_gram373_checked : box27034_9_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram372_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram373_run (by decide +kernel)

private def box27034_9_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram372_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_9_gram374_run0 : Option (Grid 12) := box27034_9_gram374_run0Rows.map Grid.ofRows
private theorem box27034_9_gram374_run0_eq : (box27034_9_gram372_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_9_gram374_run0 := by decide +kernel

private theorem box27034_9_gram374_run : box27034_9_gram372_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_9_gram374_run0 :=
  box27034_9_gram374_run0_eq

def box27034_9_gram374 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_9_gram374_checked : box27034_9_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram372_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram374_run (by decide +kernel)

def box27034_9_gram372 : Tree 12 := .split 0 0x0 4 6 (-184461637789601) box27034_9_gram373 box27034_9_gram374
private theorem box27034_9_gram372_checked : box27034_9_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram368_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram372_run box27034_9_gram372_left_eq box27034_9_gram372_right_eq box27034_9_gram373_checked box27034_9_gram374_checked

def box27034_9_gram368 : Tree 12 := .split 1 0xb310 0 6 (46338011280154) box27034_9_gram369 box27034_9_gram372
private theorem box27034_9_gram368_checked : box27034_9_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram367_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram368_run box27034_9_gram368_left_eq box27034_9_gram368_right_eq box27034_9_gram369_checked box27034_9_gram372_checked

private def box27034_9_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram367_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_9_gram375_run0 : Option (Grid 12) := box27034_9_gram375_run0Rows.map Grid.ofRows
private theorem box27034_9_gram375_run0_eq : (box27034_9_gram367_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_9_gram375_run0 := by decide +kernel

private theorem box27034_9_gram375_run : box27034_9_gram367_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_9_gram375_run0 :=
  box27034_9_gram375_run0_eq

private def box27034_9_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram375_run0 0 0 0 6 (46338011280154) false).map Grid.toRows)
private def box27034_9_gram375_left : Option (Grid 12) := box27034_9_gram375_leftRows.map Grid.ofRows
private theorem box27034_9_gram375_left_eq : splitChild? row27034Orientation.signs box27034_9_gram375_run0 0 0 0 6 (46338011280154) false = box27034_9_gram375_left := by decide +kernel

private def box27034_9_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram375_run0 0 0 0 6 (46338011280154) true).map Grid.toRows)
private def box27034_9_gram375_right : Option (Grid 12) := box27034_9_gram375_rightRows.map Grid.ofRows
private theorem box27034_9_gram375_right_eq : splitChild? row27034Orientation.signs box27034_9_gram375_run0 0 0 0 6 (46338011280154) true = box27034_9_gram375_right := by decide +kernel

private def box27034_9_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram375_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_9_gram376_run0 : Option (Grid 12) := box27034_9_gram376_run0Rows.map Grid.ofRows
private theorem box27034_9_gram376_run0_eq : (box27034_9_gram375_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_9_gram376_run0 := by decide +kernel

private theorem box27034_9_gram376_run : box27034_9_gram375_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_9_gram376_run0 :=
  box27034_9_gram376_run0_eq

private def box27034_9_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram376_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram376_left : Option (Grid 12) := box27034_9_gram376_leftRows.map Grid.ofRows
private theorem box27034_9_gram376_left_eq : splitChild? row27034Orientation.signs box27034_9_gram376_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram376_left := by decide +kernel

private def box27034_9_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram376_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram376_right : Option (Grid 12) := box27034_9_gram376_rightRows.map Grid.ofRows
private theorem box27034_9_gram376_right_eq : splitChild? row27034Orientation.signs box27034_9_gram376_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram376_right := by decide +kernel

private def box27034_9_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram376_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_9_gram377_run0 : Option (Grid 12) := box27034_9_gram377_run0Rows.map Grid.ofRows
private theorem box27034_9_gram377_run0_eq : (box27034_9_gram376_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_9_gram377_run0 := by decide +kernel

private theorem box27034_9_gram377_run : box27034_9_gram376_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_9_gram377_run0 :=
  box27034_9_gram377_run0_eq

def box27034_9_gram377 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_9_gram377_checked : box27034_9_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram376_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram377_run (by decide +kernel)

private def box27034_9_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram376_right.bind (run row27034Orientation.signs 2 0xb364b460))).map Grid.toRows)
private def box27034_9_gram378_run0 : Option (Grid 12) := box27034_9_gram378_run0Rows.map Grid.ofRows
private theorem box27034_9_gram378_run0_eq : (box27034_9_gram376_right.bind (run row27034Orientation.signs 2 0xb364b460)) = box27034_9_gram378_run0 := by decide +kernel

private theorem box27034_9_gram378_run : box27034_9_gram376_right.bind (run row27034Orientation.signs 2 0xb364b460) = box27034_9_gram378_run0 :=
  box27034_9_gram378_run0_eq

def box27034_9_gram378 : Tree 12 := .close 2 0xb364b460
private theorem box27034_9_gram378_checked : box27034_9_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram376_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram378_run (by decide +kernel)

def box27034_9_gram376 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-184461637789601) box27034_9_gram377 box27034_9_gram378
private theorem box27034_9_gram376_checked : box27034_9_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram375_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram376_run box27034_9_gram376_left_eq box27034_9_gram376_right_eq box27034_9_gram377_checked box27034_9_gram378_checked

private theorem box27034_9_gram379_run : box27034_9_gram375_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram375_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram375_right

private def box27034_9_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram375_right 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram379_left : Option (Grid 12) := box27034_9_gram379_leftRows.map Grid.ofRows
private theorem box27034_9_gram379_left_eq : splitChild? row27034Orientation.signs box27034_9_gram375_right 0 0 4 6 (-184461637789601) false = box27034_9_gram379_left := by decide +kernel

private def box27034_9_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram375_right 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram379_right : Option (Grid 12) := box27034_9_gram379_rightRows.map Grid.ofRows
private theorem box27034_9_gram379_right_eq : splitChild? row27034Orientation.signs box27034_9_gram375_right 0 0 4 6 (-184461637789601) true = box27034_9_gram379_right := by decide +kernel

private def box27034_9_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram379_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_9_gram380_run0 : Option (Grid 12) := box27034_9_gram380_run0Rows.map Grid.ofRows
private theorem box27034_9_gram380_run0_eq : (box27034_9_gram379_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_9_gram380_run0 := by decide +kernel

private theorem box27034_9_gram380_run : box27034_9_gram379_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_9_gram380_run0 :=
  box27034_9_gram380_run0_eq

def box27034_9_gram380 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_9_gram380_checked : box27034_9_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram379_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram380_run (by decide +kernel)

private def box27034_9_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram379_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_9_gram381_run0 : Option (Grid 12) := box27034_9_gram381_run0Rows.map Grid.ofRows
private theorem box27034_9_gram381_run0_eq : (box27034_9_gram379_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_9_gram381_run0 := by decide +kernel

private theorem box27034_9_gram381_run : box27034_9_gram379_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_9_gram381_run0 :=
  box27034_9_gram381_run0_eq

def box27034_9_gram381 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_9_gram381_checked : box27034_9_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram379_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram381_run (by decide +kernel)

def box27034_9_gram379 : Tree 12 := .split 0 0x0 4 6 (-184461637789601) box27034_9_gram380 box27034_9_gram381
private theorem box27034_9_gram379_checked : box27034_9_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram375_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram379_run box27034_9_gram379_left_eq box27034_9_gram379_right_eq box27034_9_gram380_checked box27034_9_gram381_checked

def box27034_9_gram375 : Tree 12 := .split 1 0xb310 0 6 (46338011280154) box27034_9_gram376 box27034_9_gram379
private theorem box27034_9_gram375_checked : box27034_9_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram367_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram375_run box27034_9_gram375_left_eq box27034_9_gram375_right_eq box27034_9_gram376_checked box27034_9_gram379_checked

def box27034_9_gram367 : Tree 12 := .split 2 0xb4966394 0 11 (136990246229558) box27034_9_gram368 box27034_9_gram375
private theorem box27034_9_gram367_checked : box27034_9_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram366_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram367_run box27034_9_gram367_left_eq box27034_9_gram367_right_eq box27034_9_gram368_checked box27034_9_gram375_checked

private theorem box27034_9_gram382_run : box27034_9_gram366_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram366_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram366_right

private def box27034_9_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram366_right 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram382_left : Option (Grid 12) := box27034_9_gram382_leftRows.map Grid.ofRows
private theorem box27034_9_gram382_left_eq : splitChild? row27034Orientation.signs box27034_9_gram366_right 0 0 0 11 (136990246229558) false = box27034_9_gram382_left := by decide +kernel

private def box27034_9_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram366_right 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram382_right : Option (Grid 12) := box27034_9_gram382_rightRows.map Grid.ofRows
private theorem box27034_9_gram382_right_eq : splitChild? row27034Orientation.signs box27034_9_gram366_right 0 0 0 11 (136990246229558) true = box27034_9_gram382_right := by decide +kernel

private def box27034_9_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram382_left.bind (run row27034Orientation.signs 6 0x61b0b260b430b130b410b310))).map Grid.toRows)
private def box27034_9_gram383_run0 : Option (Grid 12) := box27034_9_gram383_run0Rows.map Grid.ofRows
private theorem box27034_9_gram383_run0_eq : (box27034_9_gram382_left.bind (run row27034Orientation.signs 6 0x61b0b260b430b130b410b310)) = box27034_9_gram383_run0 := by decide +kernel

private theorem box27034_9_gram383_run : box27034_9_gram382_left.bind (run row27034Orientation.signs 6 0x61b0b260b430b130b410b310) = box27034_9_gram383_run0 :=
  box27034_9_gram383_run0_eq

private def box27034_9_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram383_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram383_left : Option (Grid 12) := box27034_9_gram383_leftRows.map Grid.ofRows
private theorem box27034_9_gram383_left_eq : splitChild? row27034Orientation.signs box27034_9_gram383_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram383_left := by decide +kernel

private def box27034_9_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram383_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram383_right : Option (Grid 12) := box27034_9_gram383_rightRows.map Grid.ofRows
private theorem box27034_9_gram383_right_eq : splitChild? row27034Orientation.signs box27034_9_gram383_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram383_right := by decide +kernel

private def box27034_9_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram383_left.bind (run row27034Orientation.signs 16 0x614064306130631063b4b364614361b0b460b140b42042b6b496639442606340))).map Grid.toRows)
private def box27034_9_gram384_run0 : Option (Grid 12) := box27034_9_gram384_run0Rows.map Grid.ofRows
private theorem box27034_9_gram384_run0_eq : (box27034_9_gram383_left.bind (run row27034Orientation.signs 16 0x614064306130631063b4b364614361b0b460b140b42042b6b496639442606340)) = box27034_9_gram384_run0 := by decide +kernel

private theorem box27034_9_gram384_run : box27034_9_gram383_left.bind (run row27034Orientation.signs 16 0x614064306130631063b4b364614361b0b460b140b42042b6b496639442606340) = box27034_9_gram384_run0 :=
  box27034_9_gram384_run0_eq

def box27034_9_gram384 : Tree 12 := .close 16 0x614064306130631063b4b364614361b0b460b140b42042b6b496639442606340
private theorem box27034_9_gram384_checked : box27034_9_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram383_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram384_run (by decide +kernel)

private def box27034_9_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram383_right.bind (run row27034Orientation.signs 6 0x6430631063b461b4b364b460))).map Grid.toRows)
private def box27034_9_gram385_run0 : Option (Grid 12) := box27034_9_gram385_run0Rows.map Grid.ofRows
private theorem box27034_9_gram385_run0_eq : (box27034_9_gram383_right.bind (run row27034Orientation.signs 6 0x6430631063b461b4b364b460)) = box27034_9_gram385_run0 := by decide +kernel

private theorem box27034_9_gram385_run : box27034_9_gram383_right.bind (run row27034Orientation.signs 6 0x6430631063b461b4b364b460) = box27034_9_gram385_run0 :=
  box27034_9_gram385_run0_eq

def box27034_9_gram385 : Tree 12 := .close 6 0x6430631063b461b4b364b460
private theorem box27034_9_gram385_checked : box27034_9_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram383_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram385_run (by decide +kernel)

def box27034_9_gram383 : Tree 12 := .split 6 0x61b0b260b430b130b410b310 4 6 (-138420428953119) box27034_9_gram384 box27034_9_gram385
private theorem box27034_9_gram383_checked : box27034_9_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram382_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram383_run box27034_9_gram383_left_eq box27034_9_gram383_right_eq box27034_9_gram384_checked box27034_9_gram385_checked

private def box27034_9_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram382_right.bind (run row27034Orientation.signs 16 0x32404230321042b6b4623241423121b0b140321042b621b0b460b260b430b130))).map Grid.toRows)
private def box27034_9_gram386_run0 : Option (Grid 12) := box27034_9_gram386_run0Rows.map Grid.ofRows
private theorem box27034_9_gram386_run0_eq : (box27034_9_gram382_right.bind (run row27034Orientation.signs 16 0x32404230321042b6b4623241423121b0b140321042b621b0b460b260b430b130)) = box27034_9_gram386_run0 := by decide +kernel

private theorem box27034_9_gram386_run : box27034_9_gram382_right.bind (run row27034Orientation.signs 16 0x32404230321042b6b4623241423121b0b140321042b621b0b460b260b430b130) = box27034_9_gram386_run0 :=
  box27034_9_gram386_run0_eq

def box27034_9_gram386 : Tree 12 := .close 16 0x32404230321042b6b4623241423121b0b140321042b621b0b460b260b430b130
private theorem box27034_9_gram386_checked : box27034_9_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram382_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram386_run (by decide +kernel)

def box27034_9_gram382 : Tree 12 := .split 0 0x0 0 11 (136990246229558) box27034_9_gram383 box27034_9_gram386
private theorem box27034_9_gram382_checked : box27034_9_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram366_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram382_run box27034_9_gram382_left_eq box27034_9_gram382_right_eq box27034_9_gram383_checked box27034_9_gram386_checked

def box27034_9_gram366 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box27034_9_gram367 box27034_9_gram382
private theorem box27034_9_gram366_checked : box27034_9_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram365_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram366_run box27034_9_gram366_left_eq box27034_9_gram366_right_eq box27034_9_gram367_checked box27034_9_gram382_checked

private theorem box27034_9_gram387_run : box27034_9_gram365_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram365_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram365_right

private def box27034_9_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram365_right 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram387_left : Option (Grid 12) := box27034_9_gram387_leftRows.map Grid.ofRows
private theorem box27034_9_gram387_left_eq : splitChild? row27034Orientation.signs box27034_9_gram365_right 0 0 4 6 (-161441033371360) false = box27034_9_gram387_left := by decide +kernel

private def box27034_9_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram365_right 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram387_right : Option (Grid 12) := box27034_9_gram387_rightRows.map Grid.ofRows
private theorem box27034_9_gram387_right_eq : splitChild? row27034Orientation.signs box27034_9_gram365_right 0 0 4 6 (-161441033371360) true = box27034_9_gram387_right := by decide +kernel

private def box27034_9_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram387_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_9_gram388_run0 : Option (Grid 12) := box27034_9_gram388_run0Rows.map Grid.ofRows
private theorem box27034_9_gram388_run0_eq : (box27034_9_gram387_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_9_gram388_run0 := by decide +kernel

private theorem box27034_9_gram388_run : box27034_9_gram387_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_9_gram388_run0 :=
  box27034_9_gram388_run0_eq

private def box27034_9_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram388_run0 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram388_left : Option (Grid 12) := box27034_9_gram388_leftRows.map Grid.ofRows
private theorem box27034_9_gram388_left_eq : splitChild? row27034Orientation.signs box27034_9_gram388_run0 0 0 0 11 (136990246229558) false = box27034_9_gram388_left := by decide +kernel

private def box27034_9_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram388_run0 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram388_right : Option (Grid 12) := box27034_9_gram388_rightRows.map Grid.ofRows
private theorem box27034_9_gram388_right_eq : splitChild? row27034Orientation.signs box27034_9_gram388_run0 0 0 0 11 (136990246229558) true = box27034_9_gram388_right := by decide +kernel

private def box27034_9_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram388_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_9_gram389_run0 : Option (Grid 12) := box27034_9_gram389_run0Rows.map Grid.ofRows
private theorem box27034_9_gram389_run0_eq : (box27034_9_gram388_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_9_gram389_run0 := by decide +kernel

private theorem box27034_9_gram389_run : box27034_9_gram388_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_9_gram389_run0 :=
  box27034_9_gram389_run0_eq

private def box27034_9_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram389_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram389_left : Option (Grid 12) := box27034_9_gram389_leftRows.map Grid.ofRows
private theorem box27034_9_gram389_left_eq : splitChild? row27034Orientation.signs box27034_9_gram389_run0 0 0 0 6 (92379220116636) false = box27034_9_gram389_left := by decide +kernel

private def box27034_9_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram389_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram389_right : Option (Grid 12) := box27034_9_gram389_rightRows.map Grid.ofRows
private theorem box27034_9_gram389_right_eq : splitChild? row27034Orientation.signs box27034_9_gram389_run0 0 0 0 6 (92379220116636) true = box27034_9_gram389_right := by decide +kernel

private theorem box27034_9_gram390_run : box27034_9_gram389_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram389_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram389_left

private def box27034_9_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram389_left 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram390_left : Option (Grid 12) := box27034_9_gram390_leftRows.map Grid.ofRows
private theorem box27034_9_gram390_left_eq : splitChild? row27034Orientation.signs box27034_9_gram389_left 0 0 4 6 (-184461637789601) false = box27034_9_gram390_left := by decide +kernel

private def box27034_9_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram389_left 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram390_right : Option (Grid 12) := box27034_9_gram390_rightRows.map Grid.ofRows
private theorem box27034_9_gram390_right_eq : splitChild? row27034Orientation.signs box27034_9_gram389_left 0 0 4 6 (-184461637789601) true = box27034_9_gram390_right := by decide +kernel

private def box27034_9_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram390_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394))).map Grid.toRows)
private def box27034_9_gram391_run0 : Option (Grid 12) := box27034_9_gram391_run0Rows.map Grid.ofRows
private theorem box27034_9_gram391_run0_eq : (box27034_9_gram390_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394)) = box27034_9_gram391_run0 := by decide +kernel

private theorem box27034_9_gram391_run : box27034_9_gram390_left.bind (run row27034Orientation.signs 9 0x60949064904390b6b96493646340b4966394) = box27034_9_gram391_run0 :=
  box27034_9_gram391_run0_eq

def box27034_9_gram391 : Tree 12 := .close 9 0x60949064904390b6b96493646340b4966394
private theorem box27034_9_gram391_checked : box27034_9_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram390_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram391_run (by decide +kernel)

private def box27034_9_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram390_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_9_gram392_run0 : Option (Grid 12) := box27034_9_gram392_run0Rows.map Grid.ofRows
private theorem box27034_9_gram392_run0_eq : (box27034_9_gram390_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_9_gram392_run0 := by decide +kernel

private theorem box27034_9_gram392_run : box27034_9_gram390_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_9_gram392_run0 :=
  box27034_9_gram392_run0_eq

def box27034_9_gram392 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_9_gram392_checked : box27034_9_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram390_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram392_run (by decide +kernel)

def box27034_9_gram390 : Tree 12 := .split 0 0x0 4 6 (-184461637789601) box27034_9_gram391 box27034_9_gram392
private theorem box27034_9_gram390_checked : box27034_9_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram389_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram390_run box27034_9_gram390_left_eq box27034_9_gram390_right_eq box27034_9_gram391_checked box27034_9_gram392_checked

private def box27034_9_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram389_right.bind (run row27034Orientation.signs 4 0x321021b0b120b260))).map Grid.toRows)
private def box27034_9_gram393_run0 : Option (Grid 12) := box27034_9_gram393_run0Rows.map Grid.ofRows
private theorem box27034_9_gram393_run0_eq : (box27034_9_gram389_right.bind (run row27034Orientation.signs 4 0x321021b0b120b260)) = box27034_9_gram393_run0 := by decide +kernel

private theorem box27034_9_gram393_run : box27034_9_gram389_right.bind (run row27034Orientation.signs 4 0x321021b0b120b260) = box27034_9_gram393_run0 :=
  box27034_9_gram393_run0_eq

private def box27034_9_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram393_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram393_left : Option (Grid 12) := box27034_9_gram393_leftRows.map Grid.ofRows
private theorem box27034_9_gram393_left_eq : splitChild? row27034Orientation.signs box27034_9_gram393_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram393_left := by decide +kernel

private def box27034_9_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram393_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram393_right : Option (Grid 12) := box27034_9_gram393_rightRows.map Grid.ofRows
private theorem box27034_9_gram393_right_eq : splitChild? row27034Orientation.signs box27034_9_gram393_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram393_right := by decide +kernel

private def box27034_9_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram393_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b96342609364423121b06340b140b4966394))).map Grid.toRows)
private def box27034_9_gram394_run0 : Option (Grid 12) := box27034_9_gram394_run0Rows.map Grid.ofRows
private theorem box27034_9_gram394_run0_eq : (box27034_9_gram393_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b96342609364423121b06340b140b4966394)) = box27034_9_gram394_run0 := by decide +kernel

private theorem box27034_9_gram394_run : box27034_9_gram393_left.bind (run row27034Orientation.signs 13 0x62406420429692b3b96342609364423121b06340b140b4966394) = box27034_9_gram394_run0 :=
  box27034_9_gram394_run0_eq

def box27034_9_gram394 : Tree 12 := .close 13 0x62406420429692b3b96342609364423121b06340b140b4966394
private theorem box27034_9_gram394_checked : box27034_9_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram393_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram394_run (by decide +kernel)

private def box27034_9_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram393_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340))).map Grid.toRows)
private def box27034_9_gram395_run0 : Option (Grid 12) := box27034_9_gram395_run0Rows.map Grid.ofRows
private theorem box27034_9_gram395_run0_eq : (box27034_9_gram393_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340)) = box27034_9_gram395_run0 := by decide +kernel

private theorem box27034_9_gram395_run : box27034_9_gram393_right.bind (run row27034Orientation.signs 10 0x9064904364b0b46090b6b9649364b064b4636340) = box27034_9_gram395_run0 :=
  box27034_9_gram395_run0_eq

def box27034_9_gram395 : Tree 12 := .close 10 0x9064904364b0b46090b6b9649364b064b4636340
private theorem box27034_9_gram395_checked : box27034_9_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram393_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram395_run (by decide +kernel)

def box27034_9_gram393 : Tree 12 := .split 4 0x321021b0b120b260 4 6 (-184461637789601) box27034_9_gram394 box27034_9_gram395
private theorem box27034_9_gram393_checked : box27034_9_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram389_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram393_run box27034_9_gram393_left_eq box27034_9_gram393_right_eq box27034_9_gram394_checked box27034_9_gram395_checked

def box27034_9_gram389 : Tree 12 := .split 2 0xb140b310 0 6 (92379220116636) box27034_9_gram390 box27034_9_gram393
private theorem box27034_9_gram389_checked : box27034_9_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram388_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram389_run box27034_9_gram389_left_eq box27034_9_gram389_right_eq box27034_9_gram390_checked box27034_9_gram393_checked

private def box27034_9_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram388_right.bind (run row27034Orientation.signs 2 0x50b3b130))).map Grid.toRows)
private def box27034_9_gram396_run0 : Option (Grid 12) := box27034_9_gram396_run0Rows.map Grid.ofRows
private theorem box27034_9_gram396_run0_eq : (box27034_9_gram388_right.bind (run row27034Orientation.signs 2 0x50b3b130)) = box27034_9_gram396_run0 := by decide +kernel

private theorem box27034_9_gram396_run : box27034_9_gram388_right.bind (run row27034Orientation.signs 2 0x50b3b130) = box27034_9_gram396_run0 :=
  box27034_9_gram396_run0_eq

private def box27034_9_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram396_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram396_left : Option (Grid 12) := box27034_9_gram396_leftRows.map Grid.ofRows
private theorem box27034_9_gram396_left_eq : splitChild? row27034Orientation.signs box27034_9_gram396_run0 0 0 0 6 (92379220116636) false = box27034_9_gram396_left := by decide +kernel

private def box27034_9_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram396_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram396_right : Option (Grid 12) := box27034_9_gram396_rightRows.map Grid.ofRows
private theorem box27034_9_gram396_right_eq : splitChild? row27034Orientation.signs box27034_9_gram396_run0 0 0 0 6 (92379220116636) true = box27034_9_gram396_right := by decide +kernel

private def box27034_9_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram396_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_9_gram397_run0 : Option (Grid 12) := box27034_9_gram397_run0Rows.map Grid.ofRows
private theorem box27034_9_gram397_run0_eq : (box27034_9_gram396_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_9_gram397_run0 := by decide +kernel

private theorem box27034_9_gram397_run : box27034_9_gram396_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_9_gram397_run0 :=
  box27034_9_gram397_run0_eq

private def box27034_9_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram397_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram397_left : Option (Grid 12) := box27034_9_gram397_leftRows.map Grid.ofRows
private theorem box27034_9_gram397_left_eq : splitChild? row27034Orientation.signs box27034_9_gram397_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram397_left := by decide +kernel

private def box27034_9_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram397_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram397_right : Option (Grid 12) := box27034_9_gram397_rightRows.map Grid.ofRows
private theorem box27034_9_gram397_right_eq : splitChild? row27034Orientation.signs box27034_9_gram397_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram397_right := by decide +kernel

private def box27034_9_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram397_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_9_gram398_run0 : Option (Grid 12) := box27034_9_gram398_run0Rows.map Grid.ofRows
private theorem box27034_9_gram398_run0_eq : (box27034_9_gram397_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_9_gram398_run0 := by decide +kernel

private theorem box27034_9_gram398_run : box27034_9_gram397_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_9_gram398_run0 :=
  box27034_9_gram398_run0_eq

def box27034_9_gram398 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_9_gram398_checked : box27034_9_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram397_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram398_run (by decide +kernel)

private def box27034_9_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram397_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_9_gram399_run0 : Option (Grid 12) := box27034_9_gram399_run0Rows.map Grid.ofRows
private theorem box27034_9_gram399_run0_eq : (box27034_9_gram397_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_9_gram399_run0 := by decide +kernel

private theorem box27034_9_gram399_run : box27034_9_gram397_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_9_gram399_run0 :=
  box27034_9_gram399_run0_eq

def box27034_9_gram399 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_9_gram399_checked : box27034_9_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram397_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram399_run (by decide +kernel)

def box27034_9_gram397 : Tree 12 := .split 1 0xb310 4 6 (-184461637789601) box27034_9_gram398 box27034_9_gram399
private theorem box27034_9_gram397_checked : box27034_9_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram396_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram397_run box27034_9_gram397_left_eq box27034_9_gram397_right_eq box27034_9_gram398_checked box27034_9_gram399_checked

private def box27034_9_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram396_right.bind (run row27034Orientation.signs 17 0x21b0b165423161b03210b16561b0b16561b021b065b3b310b120936465b0b2606340))).map Grid.toRows)
private def box27034_9_gram400_run0 : Option (Grid 12) := box27034_9_gram400_run0Rows.map Grid.ofRows
private theorem box27034_9_gram400_run0_eq : (box27034_9_gram396_right.bind (run row27034Orientation.signs 17 0x21b0b165423161b03210b16561b0b16561b021b065b3b310b120936465b0b2606340)) = box27034_9_gram400_run0 := by decide +kernel

private theorem box27034_9_gram400_run : box27034_9_gram396_right.bind (run row27034Orientation.signs 17 0x21b0b165423161b03210b16561b0b16561b021b065b3b310b120936465b0b2606340) = box27034_9_gram400_run0 :=
  box27034_9_gram400_run0_eq

private def box27034_9_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram400_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram400_left : Option (Grid 12) := box27034_9_gram400_leftRows.map Grid.ofRows
private theorem box27034_9_gram400_left_eq : splitChild? row27034Orientation.signs box27034_9_gram400_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram400_left := by decide +kernel

private def box27034_9_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram400_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram400_right : Option (Grid 12) := box27034_9_gram400_rightRows.map Grid.ofRows
private theorem box27034_9_gram400_right_eq : splitChild? row27034Orientation.signs box27034_9_gram400_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram400_right := by decide +kernel

private def box27034_9_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram400_left.bind (run row27034Orientation.signs 18 0x3240429692b3b9633241423121404296936492b3b963423121b06340b140b49663949364))).map Grid.toRows)
private def box27034_9_gram401_run0 : Option (Grid 12) := box27034_9_gram401_run0Rows.map Grid.ofRows
private theorem box27034_9_gram401_run0_eq : (box27034_9_gram400_left.bind (run row27034Orientation.signs 18 0x3240429692b3b9633241423121404296936492b3b963423121b06340b140b49663949364)) = box27034_9_gram401_run0 := by decide +kernel

private theorem box27034_9_gram401_run : box27034_9_gram400_left.bind (run row27034Orientation.signs 18 0x3240429692b3b9633241423121404296936492b3b963423121b06340b140b49663949364) = box27034_9_gram401_run0 :=
  box27034_9_gram401_run0_eq

def box27034_9_gram401 : Tree 12 := .close 18 0x3240429692b3b9633241423121404296936492b3b963423121b06340b140b49663949364
private theorem box27034_9_gram401_checked : box27034_9_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram400_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram401_run (by decide +kernel)

private def box27034_9_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram400_right.bind (run row27034Orientation.signs 9 0x604242606420429692b3b963426063403210))).map Grid.toRows)
private def box27034_9_gram402_run0 : Option (Grid 12) := box27034_9_gram402_run0Rows.map Grid.ofRows
private theorem box27034_9_gram402_run0_eq : (box27034_9_gram400_right.bind (run row27034Orientation.signs 9 0x604242606420429692b3b963426063403210)) = box27034_9_gram402_run0 := by decide +kernel

private theorem box27034_9_gram402_run : box27034_9_gram400_right.bind (run row27034Orientation.signs 9 0x604242606420429692b3b963426063403210) = box27034_9_gram402_run0 :=
  box27034_9_gram402_run0_eq

def box27034_9_gram402 : Tree 12 := .close 9 0x604242606420429692b3b963426063403210
private theorem box27034_9_gram402_checked : box27034_9_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram400_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram402_run (by decide +kernel)

def box27034_9_gram400 : Tree 12 := .split 17 0x21b0b165423161b03210b16561b0b16561b021b065b3b310b120936465b0b2606340 4 6 (-184461637789601) box27034_9_gram401 box27034_9_gram402
private theorem box27034_9_gram400_checked : box27034_9_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram396_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram400_run box27034_9_gram400_left_eq box27034_9_gram400_right_eq box27034_9_gram401_checked box27034_9_gram402_checked

def box27034_9_gram396 : Tree 12 := .split 2 0x50b3b130 0 6 (92379220116636) box27034_9_gram397 box27034_9_gram400
private theorem box27034_9_gram396_checked : box27034_9_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram388_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram396_run box27034_9_gram396_left_eq box27034_9_gram396_right_eq box27034_9_gram397_checked box27034_9_gram400_checked

def box27034_9_gram388 : Tree 12 := .split 3 0xb49642966394 0 11 (136990246229558) box27034_9_gram389 box27034_9_gram396
private theorem box27034_9_gram388_checked : box27034_9_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram387_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram388_run box27034_9_gram388_left_eq box27034_9_gram388_right_eq box27034_9_gram389_checked box27034_9_gram396_checked

private theorem box27034_9_gram403_run : box27034_9_gram387_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram387_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram387_right

private def box27034_9_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram387_right 0 0 0 11 (136990246229558) false).map Grid.toRows)
private def box27034_9_gram403_left : Option (Grid 12) := box27034_9_gram403_leftRows.map Grid.ofRows
private theorem box27034_9_gram403_left_eq : splitChild? row27034Orientation.signs box27034_9_gram387_right 0 0 0 11 (136990246229558) false = box27034_9_gram403_left := by decide +kernel

private def box27034_9_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram387_right 0 0 0 11 (136990246229558) true).map Grid.toRows)
private def box27034_9_gram403_right : Option (Grid 12) := box27034_9_gram403_rightRows.map Grid.ofRows
private theorem box27034_9_gram403_right_eq : splitChild? row27034Orientation.signs box27034_9_gram387_right 0 0 0 11 (136990246229558) true = box27034_9_gram403_right := by decide +kernel

private def box27034_9_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram403_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_9_gram404_run0 : Option (Grid 12) := box27034_9_gram404_run0Rows.map Grid.ofRows
private theorem box27034_9_gram404_run0_eq : (box27034_9_gram403_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_9_gram404_run0 := by decide +kernel

private theorem box27034_9_gram404_run : box27034_9_gram403_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_9_gram404_run0 :=
  box27034_9_gram404_run0_eq

private def box27034_9_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram404_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram404_left : Option (Grid 12) := box27034_9_gram404_leftRows.map Grid.ofRows
private theorem box27034_9_gram404_left_eq : splitChild? row27034Orientation.signs box27034_9_gram404_run0 0 0 0 6 (92379220116636) false = box27034_9_gram404_left := by decide +kernel

private def box27034_9_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram404_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram404_right : Option (Grid 12) := box27034_9_gram404_rightRows.map Grid.ofRows
private theorem box27034_9_gram404_right_eq : splitChild? row27034Orientation.signs box27034_9_gram404_run0 0 0 0 6 (92379220116636) true = box27034_9_gram404_right := by decide +kernel

private def box27034_9_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram404_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260))).map Grid.toRows)
private def box27034_9_gram405_run0 : Option (Grid 12) := box27034_9_gram405_run0Rows.map Grid.ofRows
private theorem box27034_9_gram405_run0_eq : (box27034_9_gram404_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260)) = box27034_9_gram405_run0 := by decide +kernel

private theorem box27034_9_gram405_run : box27034_9_gram404_left.bind (run row27034Orientation.signs 9 0xb054b462b4604260b42042b6423121b0b260) = box27034_9_gram405_run0 :=
  box27034_9_gram405_run0_eq

def box27034_9_gram405 : Tree 12 := .close 9 0xb054b462b4604260b42042b6423121b0b260
private theorem box27034_9_gram405_checked : box27034_9_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram404_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram405_run (by decide +kernel)

private def box27034_9_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram404_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_9_gram406_run0 : Option (Grid 12) := box27034_9_gram406_run0Rows.map Grid.ofRows
private theorem box27034_9_gram406_run0_eq : (box27034_9_gram404_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_9_gram406_run0 := by decide +kernel

private theorem box27034_9_gram406_run : box27034_9_gram404_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_9_gram406_run0 :=
  box27034_9_gram406_run0_eq

private def box27034_9_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram406_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram406_left : Option (Grid 12) := box27034_9_gram406_leftRows.map Grid.ofRows
private theorem box27034_9_gram406_left_eq : splitChild? row27034Orientation.signs box27034_9_gram406_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram406_left := by decide +kernel

private def box27034_9_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram406_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram406_right : Option (Grid 12) := box27034_9_gram406_rightRows.map Grid.ofRows
private theorem box27034_9_gram406_right_eq : splitChild? row27034Orientation.signs box27034_9_gram406_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram406_right := by decide +kernel

private def box27034_9_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram406_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_9_gram407_run0 : Option (Grid 12) := box27034_9_gram407_run0Rows.map Grid.ofRows
private theorem box27034_9_gram407_run0_eq : (box27034_9_gram406_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_9_gram407_run0 := by decide +kernel

private theorem box27034_9_gram407_run : box27034_9_gram406_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_9_gram407_run0 :=
  box27034_9_gram407_run0_eq

def box27034_9_gram407 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_9_gram407_checked : box27034_9_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram406_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram407_run (by decide +kernel)

private def box27034_9_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram406_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_9_gram408_run0 : Option (Grid 12) := box27034_9_gram408_run0Rows.map Grid.ofRows
private theorem box27034_9_gram408_run0_eq : (box27034_9_gram406_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_9_gram408_run0 := by decide +kernel

private theorem box27034_9_gram408_run : box27034_9_gram406_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_9_gram408_run0 :=
  box27034_9_gram408_run0_eq

def box27034_9_gram408 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_9_gram408_checked : box27034_9_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram406_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram408_run (by decide +kernel)

def box27034_9_gram406 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-138420428953119) box27034_9_gram407 box27034_9_gram408
private theorem box27034_9_gram406_checked : box27034_9_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram404_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram406_run box27034_9_gram406_left_eq box27034_9_gram406_right_eq box27034_9_gram407_checked box27034_9_gram408_checked

def box27034_9_gram404 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (92379220116636) box27034_9_gram405 box27034_9_gram406
private theorem box27034_9_gram404_checked : box27034_9_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram403_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram404_run box27034_9_gram404_left_eq box27034_9_gram404_right_eq box27034_9_gram405_checked box27034_9_gram406_checked

private def box27034_9_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram403_right.bind (run row27034Orientation.signs 15 0x426064206042423121b04210321042b6b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_9_gram409_run0 : Option (Grid 12) := box27034_9_gram409_run0Rows.map Grid.ofRows
private theorem box27034_9_gram409_run0_eq : (box27034_9_gram403_right.bind (run row27034Orientation.signs 15 0x426064206042423121b04210321042b6b14321b0b460b260b430b130b310)) = box27034_9_gram409_run0 := by decide +kernel

private theorem box27034_9_gram409_run : box27034_9_gram403_right.bind (run row27034Orientation.signs 15 0x426064206042423121b04210321042b6b14321b0b460b260b430b130b310) = box27034_9_gram409_run0 :=
  box27034_9_gram409_run0_eq

def box27034_9_gram409 : Tree 12 := .close 15 0x426064206042423121b04210321042b6b14321b0b460b260b430b130b310
private theorem box27034_9_gram409_checked : box27034_9_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram403_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram409_run (by decide +kernel)

def box27034_9_gram403 : Tree 12 := .split 0 0x0 0 11 (136990246229558) box27034_9_gram404 box27034_9_gram409
private theorem box27034_9_gram403_checked : box27034_9_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram387_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram403_run box27034_9_gram403_left_eq box27034_9_gram403_right_eq box27034_9_gram404_checked box27034_9_gram409_checked

def box27034_9_gram387 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box27034_9_gram388 box27034_9_gram403
private theorem box27034_9_gram387_checked : box27034_9_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram365_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram387_run box27034_9_gram387_left_eq box27034_9_gram387_right_eq box27034_9_gram388_checked box27034_9_gram403_checked

def box27034_9_gram365 : Tree 12 := .split 0 0x0 0 6 (69358615698395) box27034_9_gram366 box27034_9_gram387
private theorem box27034_9_gram365_checked : box27034_9_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram364_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram365_run box27034_9_gram365_left_eq box27034_9_gram365_right_eq box27034_9_gram366_checked box27034_9_gram387_checked

private def box27034_9_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram364_right.bind (run row27034Orientation.signs 5 0x843080b3b31050b3b120))).map Grid.toRows)
private def box27034_9_gram410_run0 : Option (Grid 12) := box27034_9_gram410_run0Rows.map Grid.ofRows
private theorem box27034_9_gram410_run0_eq : (box27034_9_gram364_right.bind (run row27034Orientation.signs 5 0x843080b3b31050b3b120)) = box27034_9_gram410_run0 := by decide +kernel

private theorem box27034_9_gram410_run : box27034_9_gram364_right.bind (run row27034Orientation.signs 5 0x843080b3b31050b3b120) = box27034_9_gram410_run0 :=
  box27034_9_gram410_run0_eq

private def box27034_9_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram410_run0 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram410_left : Option (Grid 12) := box27034_9_gram410_leftRows.map Grid.ofRows
private theorem box27034_9_gram410_left_eq : splitChild? row27034Orientation.signs box27034_9_gram410_run0 0 0 0 6 (69358615698395) false = box27034_9_gram410_left := by decide +kernel

private def box27034_9_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram410_run0 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram410_right : Option (Grid 12) := box27034_9_gram410_rightRows.map Grid.ofRows
private theorem box27034_9_gram410_right_eq : splitChild? row27034Orientation.signs box27034_9_gram410_run0 0 0 0 6 (69358615698395) true = box27034_9_gram410_right := by decide +kernel

private def box27034_9_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram410_left.bind (run row27034Orientation.signs 1 0x63b0))).map Grid.toRows)
private def box27034_9_gram411_run0 : Option (Grid 12) := box27034_9_gram411_run0Rows.map Grid.ofRows
private theorem box27034_9_gram411_run0_eq : (box27034_9_gram410_left.bind (run row27034Orientation.signs 1 0x63b0)) = box27034_9_gram411_run0 := by decide +kernel

private theorem box27034_9_gram411_run : box27034_9_gram410_left.bind (run row27034Orientation.signs 1 0x63b0) = box27034_9_gram411_run0 :=
  box27034_9_gram411_run0_eq

private def box27034_9_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram411_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram411_left : Option (Grid 12) := box27034_9_gram411_leftRows.map Grid.ofRows
private theorem box27034_9_gram411_left_eq : splitChild? row27034Orientation.signs box27034_9_gram411_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram411_left := by decide +kernel

private def box27034_9_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram411_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram411_right : Option (Grid 12) := box27034_9_gram411_rightRows.map Grid.ofRows
private theorem box27034_9_gram411_right_eq : splitChild? row27034Orientation.signs box27034_9_gram411_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram411_right := by decide +kernel

private def box27034_9_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram411_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_9_gram412_run0 : Option (Grid 12) := box27034_9_gram412_run0Rows.map Grid.ofRows
private theorem box27034_9_gram412_run0_eq : (box27034_9_gram411_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_9_gram412_run0 := by decide +kernel

private theorem box27034_9_gram412_run : box27034_9_gram411_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_9_gram412_run0 :=
  box27034_9_gram412_run0_eq

private def box27034_9_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram412_run0 0 0 0 11 (183984910215080) false).map Grid.toRows)
private def box27034_9_gram412_left : Option (Grid 12) := box27034_9_gram412_leftRows.map Grid.ofRows
private theorem box27034_9_gram412_left_eq : splitChild? row27034Orientation.signs box27034_9_gram412_run0 0 0 0 11 (183984910215080) false = box27034_9_gram412_left := by decide +kernel

private def box27034_9_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram412_run0 0 0 0 11 (183984910215080) true).map Grid.toRows)
private def box27034_9_gram412_right : Option (Grid 12) := box27034_9_gram412_rightRows.map Grid.ofRows
private theorem box27034_9_gram412_right_eq : splitChild? row27034Orientation.signs box27034_9_gram412_run0 0 0 0 11 (183984910215080) true = box27034_9_gram412_right := by decide +kernel

private def box27034_9_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram412_left.bind (run row27034Orientation.signs 5 0x936486b063b4b430b310))).map Grid.toRows)
private def box27034_9_gram413_run0 : Option (Grid 12) := box27034_9_gram413_run0Rows.map Grid.ofRows
private theorem box27034_9_gram413_run0_eq : (box27034_9_gram412_left.bind (run row27034Orientation.signs 5 0x936486b063b4b430b310)) = box27034_9_gram413_run0 := by decide +kernel

private theorem box27034_9_gram413_run : box27034_9_gram412_left.bind (run row27034Orientation.signs 5 0x936486b063b4b430b310) = box27034_9_gram413_run0 :=
  box27034_9_gram413_run0_eq

private def box27034_9_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram413_run0 0 0 0 6 (46338011280154) false).map Grid.toRows)
private def box27034_9_gram413_left : Option (Grid 12) := box27034_9_gram413_leftRows.map Grid.ofRows
private theorem box27034_9_gram413_left_eq : splitChild? row27034Orientation.signs box27034_9_gram413_run0 0 0 0 6 (46338011280154) false = box27034_9_gram413_left := by decide +kernel

private def box27034_9_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram413_run0 0 0 0 6 (46338011280154) true).map Grid.toRows)
private def box27034_9_gram413_right : Option (Grid 12) := box27034_9_gram413_rightRows.map Grid.ofRows
private theorem box27034_9_gram413_right_eq : splitChild? row27034Orientation.signs box27034_9_gram413_run0 0 0 0 6 (46338011280154) true = box27034_9_gram413_right := by decide +kernel

private def box27034_9_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram413_left.bind (run row27034Orientation.signs 18 0x91439182987221b0b14098b693b692b682b663b4b9649364b943b06286b063b0b460b260))).map Grid.toRows)
private def box27034_9_gram414_run0 : Option (Grid 12) := box27034_9_gram414_run0Rows.map Grid.ofRows
private theorem box27034_9_gram414_run0_eq : (box27034_9_gram413_left.bind (run row27034Orientation.signs 18 0x91439182987221b0b14098b693b692b682b663b4b9649364b943b06286b063b0b460b260)) = box27034_9_gram414_run0 := by decide +kernel

private theorem box27034_9_gram414_run : box27034_9_gram413_left.bind (run row27034Orientation.signs 18 0x91439182987221b0b14098b693b692b682b663b4b9649364b943b06286b063b0b460b260) = box27034_9_gram414_run0 :=
  box27034_9_gram414_run0_eq

def box27034_9_gram414 : Tree 12 := .close 18 0x91439182987221b0b14098b693b692b682b663b4b9649364b943b06286b063b0b460b260
private theorem box27034_9_gram414_checked : box27034_9_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram413_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram414_run (by decide +kernel)

private def box27034_9_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram413_right.bind (run row27034Orientation.signs 13 0x3194918221b0b14098b693b692b682b663b4b964b943b460b260))).map Grid.toRows)
private def box27034_9_gram415_run0 : Option (Grid 12) := box27034_9_gram415_run0Rows.map Grid.ofRows
private theorem box27034_9_gram415_run0_eq : (box27034_9_gram413_right.bind (run row27034Orientation.signs 13 0x3194918221b0b14098b693b692b682b663b4b964b943b460b260)) = box27034_9_gram415_run0 := by decide +kernel

private theorem box27034_9_gram415_run : box27034_9_gram413_right.bind (run row27034Orientation.signs 13 0x3194918221b0b14098b693b692b682b663b4b964b943b460b260) = box27034_9_gram415_run0 :=
  box27034_9_gram415_run0_eq

def box27034_9_gram415 : Tree 12 := .close 13 0x3194918221b0b14098b693b692b682b663b4b964b943b460b260
private theorem box27034_9_gram415_checked : box27034_9_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram413_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram415_run (by decide +kernel)

def box27034_9_gram413 : Tree 12 := .split 5 0x936486b063b4b430b310 0 6 (46338011280154) box27034_9_gram414 box27034_9_gram415
private theorem box27034_9_gram413_checked : box27034_9_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram412_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram413_run box27034_9_gram413_left_eq box27034_9_gram413_right_eq box27034_9_gram414_checked box27034_9_gram415_checked

private def box27034_9_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram412_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_9_gram416_run0 : Option (Grid 12) := box27034_9_gram416_run0Rows.map Grid.ofRows
private theorem box27034_9_gram416_run0_eq : (box27034_9_gram412_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_9_gram416_run0 := by decide +kernel

private theorem box27034_9_gram416_run : box27034_9_gram412_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_9_gram416_run0 :=
  box27034_9_gram416_run0_eq

def box27034_9_gram416 : Tree 12 := .close 1 0xb130
private theorem box27034_9_gram416_checked : box27034_9_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram412_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram416_run (by decide +kernel)

def box27034_9_gram412 : Tree 12 := .split 1 0x6394 0 11 (183984910215080) box27034_9_gram413 box27034_9_gram416
private theorem box27034_9_gram412_checked : box27034_9_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram411_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram412_run box27034_9_gram412_left_eq box27034_9_gram412_right_eq box27034_9_gram413_checked box27034_9_gram416_checked

private def box27034_9_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram411_right.bind (run row27034Orientation.signs 9 0x816061406084614380436480846086406340))).map Grid.toRows)
private def box27034_9_gram417_run0 : Option (Grid 12) := box27034_9_gram417_run0Rows.map Grid.ofRows
private theorem box27034_9_gram417_run0_eq : (box27034_9_gram411_right.bind (run row27034Orientation.signs 9 0x816061406084614380436480846086406340)) = box27034_9_gram417_run0 := by decide +kernel

private theorem box27034_9_gram417_run : box27034_9_gram411_right.bind (run row27034Orientation.signs 9 0x816061406084614380436480846086406340) = box27034_9_gram417_run0 :=
  box27034_9_gram417_run0_eq

def box27034_9_gram417 : Tree 12 := .close 9 0x816061406084614380436480846086406340
private theorem box27034_9_gram417_checked : box27034_9_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram411_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram417_run (by decide +kernel)

def box27034_9_gram411 : Tree 12 := .split 1 0x63b0 4 6 (-161441033371360) box27034_9_gram412 box27034_9_gram417
private theorem box27034_9_gram411_checked : box27034_9_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram410_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram411_run box27034_9_gram411_left_eq box27034_9_gram411_right_eq box27034_9_gram412_checked box27034_9_gram417_checked

private theorem box27034_9_gram418_run : box27034_9_gram410_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram410_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram410_right

private def box27034_9_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram410_right 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram418_left : Option (Grid 12) := box27034_9_gram418_leftRows.map Grid.ofRows
private theorem box27034_9_gram418_left_eq : splitChild? row27034Orientation.signs box27034_9_gram410_right 0 0 4 6 (-161441033371360) false = box27034_9_gram418_left := by decide +kernel

private def box27034_9_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram410_right 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram418_right : Option (Grid 12) := box27034_9_gram418_rightRows.map Grid.ofRows
private theorem box27034_9_gram418_right_eq : splitChild? row27034Orientation.signs box27034_9_gram410_right 0 0 4 6 (-161441033371360) true = box27034_9_gram418_right := by decide +kernel

private def box27034_9_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram418_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_9_gram419_run0 : Option (Grid 12) := box27034_9_gram419_run0Rows.map Grid.ofRows
private theorem box27034_9_gram419_run0_eq : (box27034_9_gram418_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_9_gram419_run0 := by decide +kernel

private theorem box27034_9_gram419_run : box27034_9_gram418_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_9_gram419_run0 :=
  box27034_9_gram419_run0_eq

private def box27034_9_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram419_run0 0 0 0 11 (183984910215080) false).map Grid.toRows)
private def box27034_9_gram419_left : Option (Grid 12) := box27034_9_gram419_leftRows.map Grid.ofRows
private theorem box27034_9_gram419_left_eq : splitChild? row27034Orientation.signs box27034_9_gram419_run0 0 0 0 11 (183984910215080) false = box27034_9_gram419_left := by decide +kernel

private def box27034_9_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram419_run0 0 0 0 11 (183984910215080) true).map Grid.toRows)
private def box27034_9_gram419_right : Option (Grid 12) := box27034_9_gram419_rightRows.map Grid.ofRows
private theorem box27034_9_gram419_right_eq : splitChild? row27034Orientation.signs box27034_9_gram419_run0 0 0 0 11 (183984910215080) true = box27034_9_gram419_right := by decide +kernel

private def box27034_9_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram419_left.bind (run row27034Orientation.signs 7 0x321042b621b0b210b430b130b310))).map Grid.toRows)
private def box27034_9_gram420_run0 : Option (Grid 12) := box27034_9_gram420_run0Rows.map Grid.ofRows
private theorem box27034_9_gram420_run0_eq : (box27034_9_gram419_left.bind (run row27034Orientation.signs 7 0x321042b621b0b210b430b130b310)) = box27034_9_gram420_run0 := by decide +kernel

private theorem box27034_9_gram420_run : box27034_9_gram419_left.bind (run row27034Orientation.signs 7 0x321042b621b0b210b430b130b310) = box27034_9_gram420_run0 :=
  box27034_9_gram420_run0_eq

private def box27034_9_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram420_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27034_9_gram420_left : Option (Grid 12) := box27034_9_gram420_leftRows.map Grid.ofRows
private theorem box27034_9_gram420_left_eq : splitChild? row27034Orientation.signs box27034_9_gram420_run0 0 0 0 6 (92379220116636) false = box27034_9_gram420_left := by decide +kernel

private def box27034_9_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram420_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27034_9_gram420_right : Option (Grid 12) := box27034_9_gram420_rightRows.map Grid.ofRows
private theorem box27034_9_gram420_right_eq : splitChild? row27034Orientation.signs box27034_9_gram420_run0 0 0 0 6 (92379220116636) true = box27034_9_gram420_right := by decide +kernel

private def box27034_9_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram420_left.bind (run row27034Orientation.signs 11 0xb3966394b943b431b140b12093b663b4b943b460b260))).map Grid.toRows)
private def box27034_9_gram421_run0 : Option (Grid 12) := box27034_9_gram421_run0Rows.map Grid.ofRows
private theorem box27034_9_gram421_run0_eq : (box27034_9_gram420_left.bind (run row27034Orientation.signs 11 0xb3966394b943b431b140b12093b663b4b943b460b260)) = box27034_9_gram421_run0 := by decide +kernel

private theorem box27034_9_gram421_run : box27034_9_gram420_left.bind (run row27034Orientation.signs 11 0xb3966394b943b431b140b12093b663b4b943b460b260) = box27034_9_gram421_run0 :=
  box27034_9_gram421_run0_eq

def box27034_9_gram421 : Tree 12 := .close 11 0xb3966394b943b431b140b12093b663b4b943b460b260
private theorem box27034_9_gram421_checked : box27034_9_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram420_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram421_run (by decide +kernel)

private def box27034_9_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram420_right.bind (run row27034Orientation.signs 30 0x429692b492b3b963b462423121404230321092b6b943324121404230b410b3103210324142312140b12042b69364b431423121b0b260b16063406120))).map Grid.toRows)
private def box27034_9_gram422_run0 : Option (Grid 12) := box27034_9_gram422_run0Rows.map Grid.ofRows
private theorem box27034_9_gram422_run0_eq : (box27034_9_gram420_right.bind (run row27034Orientation.signs 30 0x429692b492b3b963b462423121404230321092b6b943324121404230b410b3103210324142312140b12042b69364b431423121b0b260b16063406120)) = box27034_9_gram422_run0 := by decide +kernel

private theorem box27034_9_gram422_run : box27034_9_gram420_right.bind (run row27034Orientation.signs 30 0x429692b492b3b963b462423121404230321092b6b943324121404230b410b3103210324142312140b12042b69364b431423121b0b260b16063406120) = box27034_9_gram422_run0 :=
  box27034_9_gram422_run0_eq

def box27034_9_gram422 : Tree 12 := .close 30 0x429692b492b3b963b462423121404230321092b6b943324121404230b410b3103210324142312140b12042b69364b431423121b0b260b16063406120
private theorem box27034_9_gram422_checked : box27034_9_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram420_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram422_run (by decide +kernel)

def box27034_9_gram420 : Tree 12 := .split 7 0x321042b621b0b210b430b130b310 0 6 (92379220116636) box27034_9_gram421 box27034_9_gram422
private theorem box27034_9_gram420_checked : box27034_9_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram419_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram420_run box27034_9_gram420_left_eq box27034_9_gram420_right_eq box27034_9_gram421_checked box27034_9_gram422_checked

private def box27034_9_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram419_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_9_gram423_run0 : Option (Grid 12) := box27034_9_gram423_run0Rows.map Grid.ofRows
private theorem box27034_9_gram423_run0_eq : (box27034_9_gram419_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_9_gram423_run0 := by decide +kernel

private theorem box27034_9_gram423_run : box27034_9_gram419_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_9_gram423_run0 :=
  box27034_9_gram423_run0_eq

def box27034_9_gram423 : Tree 12 := .close 1 0xb130
private theorem box27034_9_gram423_checked : box27034_9_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram419_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram423_run (by decide +kernel)

def box27034_9_gram419 : Tree 12 := .split 3 0x936463946340 0 11 (183984910215080) box27034_9_gram420 box27034_9_gram423
private theorem box27034_9_gram419_checked : box27034_9_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram418_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram419_run box27034_9_gram419_left_eq box27034_9_gram419_right_eq box27034_9_gram420_checked box27034_9_gram423_checked

private def box27034_9_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram418_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_9_gram424_run0 : Option (Grid 12) := box27034_9_gram424_run0Rows.map Grid.ofRows
private theorem box27034_9_gram424_run0_eq : (box27034_9_gram418_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_9_gram424_run0 := by decide +kernel

private theorem box27034_9_gram424_run : box27034_9_gram418_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_9_gram424_run0 :=
  box27034_9_gram424_run0_eq

private def box27034_9_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram424_run0 0 0 0 11 (183984910215080) false).map Grid.toRows)
private def box27034_9_gram424_left : Option (Grid 12) := box27034_9_gram424_leftRows.map Grid.ofRows
private theorem box27034_9_gram424_left_eq : splitChild? row27034Orientation.signs box27034_9_gram424_run0 0 0 0 11 (183984910215080) false = box27034_9_gram424_left := by decide +kernel

private def box27034_9_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram424_run0 0 0 0 11 (183984910215080) true).map Grid.toRows)
private def box27034_9_gram424_right : Option (Grid 12) := box27034_9_gram424_rightRows.map Grid.ofRows
private theorem box27034_9_gram424_right_eq : splitChild? row27034Orientation.signs box27034_9_gram424_run0 0 0 0 11 (183984910215080) true = box27034_9_gram424_right := by decide +kernel

private def box27034_9_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram424_left.bind (run row27034Orientation.signs 10 0x60b5504154606540541065b354b365b0b430b310))).map Grid.toRows)
private def box27034_9_gram425_run0 : Option (Grid 12) := box27034_9_gram425_run0Rows.map Grid.ofRows
private theorem box27034_9_gram425_run0_eq : (box27034_9_gram424_left.bind (run row27034Orientation.signs 10 0x60b5504154606540541065b354b365b0b430b310)) = box27034_9_gram425_run0 := by decide +kernel

private theorem box27034_9_gram425_run : box27034_9_gram424_left.bind (run row27034Orientation.signs 10 0x60b5504154606540541065b354b365b0b430b310) = box27034_9_gram425_run0 :=
  box27034_9_gram425_run0_eq

def box27034_9_gram425 : Tree 12 := .close 10 0x60b5504154606540541065b354b365b0b430b310
private theorem box27034_9_gram425_checked : box27034_9_gram425.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram424_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram425_run (by decide +kernel)

private def box27034_9_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram424_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_9_gram426_run0 : Option (Grid 12) := box27034_9_gram426_run0Rows.map Grid.ofRows
private theorem box27034_9_gram426_run0_eq : (box27034_9_gram424_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_9_gram426_run0 := by decide +kernel

private theorem box27034_9_gram426_run : box27034_9_gram424_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_9_gram426_run0 :=
  box27034_9_gram426_run0_eq

def box27034_9_gram426 : Tree 12 := .close 1 0xb130
private theorem box27034_9_gram426_checked : box27034_9_gram426.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram424_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram426_run (by decide +kernel)

def box27034_9_gram424 : Tree 12 := .split 1 0x6340 0 11 (183984910215080) box27034_9_gram425 box27034_9_gram426
private theorem box27034_9_gram424_checked : box27034_9_gram424.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram418_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram424_run box27034_9_gram424_left_eq box27034_9_gram424_right_eq box27034_9_gram425_checked box27034_9_gram426_checked

def box27034_9_gram418 : Tree 12 := .split 0 0x0 4 6 (-161441033371360) box27034_9_gram419 box27034_9_gram424
private theorem box27034_9_gram418_checked : box27034_9_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram410_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram418_run box27034_9_gram418_left_eq box27034_9_gram418_right_eq box27034_9_gram419_checked box27034_9_gram424_checked

def box27034_9_gram410 : Tree 12 := .split 5 0x843080b3b31050b3b120 0 6 (69358615698395) box27034_9_gram411 box27034_9_gram418
private theorem box27034_9_gram410_checked : box27034_9_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram364_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram410_run box27034_9_gram410_left_eq box27034_9_gram410_right_eq box27034_9_gram411_checked box27034_9_gram418_checked

def box27034_9_gram364 : Tree 12 := .split 1 0x6394 0 11 (160487578222319) box27034_9_gram365 box27034_9_gram410
private theorem box27034_9_gram364_checked : box27034_9_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram363_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram364_run box27034_9_gram364_left_eq box27034_9_gram364_right_eq box27034_9_gram365_checked box27034_9_gram410_checked

private theorem box27034_9_gram427_run : box27034_9_gram363_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram363_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram363_right

private def box27034_9_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram363_right 0 0 0 11 (160487578222319) false).map Grid.toRows)
private def box27034_9_gram427_left : Option (Grid 12) := box27034_9_gram427_leftRows.map Grid.ofRows
private theorem box27034_9_gram427_left_eq : splitChild? row27034Orientation.signs box27034_9_gram363_right 0 0 0 11 (160487578222319) false = box27034_9_gram427_left := by decide +kernel

private def box27034_9_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram363_right 0 0 0 11 (160487578222319) true).map Grid.toRows)
private def box27034_9_gram427_right : Option (Grid 12) := box27034_9_gram427_rightRows.map Grid.ofRows
private theorem box27034_9_gram427_right_eq : splitChild? row27034Orientation.signs box27034_9_gram363_right 0 0 0 11 (160487578222319) true = box27034_9_gram427_right := by decide +kernel

private def box27034_9_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram427_left.bind (run row27034Orientation.signs 4 0x61b0b430b130b310))).map Grid.toRows)
private def box27034_9_gram428_run0 : Option (Grid 12) := box27034_9_gram428_run0Rows.map Grid.ofRows
private theorem box27034_9_gram428_run0_eq : (box27034_9_gram427_left.bind (run row27034Orientation.signs 4 0x61b0b430b130b310)) = box27034_9_gram428_run0 := by decide +kernel

private theorem box27034_9_gram428_run : box27034_9_gram427_left.bind (run row27034Orientation.signs 4 0x61b0b430b130b310) = box27034_9_gram428_run0 :=
  box27034_9_gram428_run0_eq

private def box27034_9_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram428_run0 0 0 4 6 (-69358615698396) false).map Grid.toRows)
private def box27034_9_gram428_left : Option (Grid 12) := box27034_9_gram428_leftRows.map Grid.ofRows
private theorem box27034_9_gram428_left_eq : splitChild? row27034Orientation.signs box27034_9_gram428_run0 0 0 4 6 (-69358615698396) false = box27034_9_gram428_left := by decide +kernel

private def box27034_9_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram428_run0 0 0 4 6 (-69358615698396) true).map Grid.toRows)
private def box27034_9_gram428_right : Option (Grid 12) := box27034_9_gram428_rightRows.map Grid.ofRows
private theorem box27034_9_gram428_right_eq : splitChild? row27034Orientation.signs box27034_9_gram428_run0 0 0 4 6 (-69358615698396) true = box27034_9_gram428_right := by decide +kernel

private theorem box27034_9_gram429_run : box27034_9_gram428_left.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram428_left :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram428_left

private def box27034_9_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram428_left 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27034_9_gram429_left : Option (Grid 12) := box27034_9_gram429_leftRows.map Grid.ofRows
private theorem box27034_9_gram429_left_eq : splitChild? row27034Orientation.signs box27034_9_gram428_left 0 0 0 6 (69358615698395) false = box27034_9_gram429_left := by decide +kernel

private def box27034_9_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram428_left 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27034_9_gram429_right : Option (Grid 12) := box27034_9_gram429_rightRows.map Grid.ofRows
private theorem box27034_9_gram429_right_eq : splitChild? row27034Orientation.signs box27034_9_gram428_left 0 0 0 6 (69358615698395) true = box27034_9_gram429_right := by decide +kernel

private def box27034_9_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram429_left.bind (run row27034Orientation.signs 11 0x6143634161b0b160b140631063b46143b46063406320))).map Grid.toRows)
private def box27034_9_gram430_run0 : Option (Grid 12) := box27034_9_gram430_run0Rows.map Grid.ofRows
private theorem box27034_9_gram430_run0_eq : (box27034_9_gram429_left.bind (run row27034Orientation.signs 11 0x6143634161b0b160b140631063b46143b46063406320)) = box27034_9_gram430_run0 := by decide +kernel

private theorem box27034_9_gram430_run : box27034_9_gram429_left.bind (run row27034Orientation.signs 11 0x6143634161b0b160b140631063b46143b46063406320) = box27034_9_gram430_run0 :=
  box27034_9_gram430_run0_eq

def box27034_9_gram430 : Tree 12 := .close 11 0x6143634161b0b160b140631063b46143b46063406320
private theorem box27034_9_gram430_checked : box27034_9_gram430.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram429_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram430_run (by decide +kernel)

private def box27034_9_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram429_right.bind (run row27034Orientation.signs 8 0x614363416140631061b0b140b4606340))).map Grid.toRows)
private def box27034_9_gram431_run0 : Option (Grid 12) := box27034_9_gram431_run0Rows.map Grid.ofRows
private theorem box27034_9_gram431_run0_eq : (box27034_9_gram429_right.bind (run row27034Orientation.signs 8 0x614363416140631061b0b140b4606340)) = box27034_9_gram431_run0 := by decide +kernel

private theorem box27034_9_gram431_run : box27034_9_gram429_right.bind (run row27034Orientation.signs 8 0x614363416140631061b0b140b4606340) = box27034_9_gram431_run0 :=
  box27034_9_gram431_run0_eq

def box27034_9_gram431 : Tree 12 := .close 8 0x614363416140631061b0b140b4606340
private theorem box27034_9_gram431_checked : box27034_9_gram431.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram429_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram431_run (by decide +kernel)

def box27034_9_gram429 : Tree 12 := .split 0 0x0 0 6 (69358615698395) box27034_9_gram430 box27034_9_gram431
private theorem box27034_9_gram429_checked : box27034_9_gram429.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram428_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram429_run box27034_9_gram429_left_eq box27034_9_gram429_right_eq box27034_9_gram430_checked box27034_9_gram431_checked

private def box27034_9_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram428_right.bind (run row27034Orientation.signs 9 0xb463634161b06340b14063106143b4606340))).map Grid.toRows)
private def box27034_9_gram432_run0 : Option (Grid 12) := box27034_9_gram432_run0Rows.map Grid.ofRows
private theorem box27034_9_gram432_run0_eq : (box27034_9_gram428_right.bind (run row27034Orientation.signs 9 0xb463634161b06340b14063106143b4606340)) = box27034_9_gram432_run0 := by decide +kernel

private theorem box27034_9_gram432_run : box27034_9_gram428_right.bind (run row27034Orientation.signs 9 0xb463634161b06340b14063106143b4606340) = box27034_9_gram432_run0 :=
  box27034_9_gram432_run0_eq

def box27034_9_gram432 : Tree 12 := .close 9 0xb463634161b06340b14063106143b4606340
private theorem box27034_9_gram432_checked : box27034_9_gram432.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram428_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram432_run (by decide +kernel)

def box27034_9_gram428 : Tree 12 := .split 4 0x61b0b430b130b310 4 6 (-69358615698396) box27034_9_gram429 box27034_9_gram432
private theorem box27034_9_gram428_checked : box27034_9_gram428.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram427_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram428_run box27034_9_gram428_left_eq box27034_9_gram428_right_eq box27034_9_gram429_checked box27034_9_gram432_checked

private def box27034_9_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram427_right.bind (run row27034Orientation.signs 19 0x302121404230213042b632b663b464b3b46363b4b463b310b21063b4b14363b0b430b120b310))).map Grid.toRows)
private def box27034_9_gram433_run0 : Option (Grid 12) := box27034_9_gram433_run0Rows.map Grid.ofRows
private theorem box27034_9_gram433_run0_eq : (box27034_9_gram427_right.bind (run row27034Orientation.signs 19 0x302121404230213042b632b663b464b3b46363b4b463b310b21063b4b14363b0b430b120b310)) = box27034_9_gram433_run0 := by decide +kernel

private theorem box27034_9_gram433_run : box27034_9_gram427_right.bind (run row27034Orientation.signs 19 0x302121404230213042b632b663b464b3b46363b4b463b310b21063b4b14363b0b430b120b310) = box27034_9_gram433_run0 :=
  box27034_9_gram433_run0_eq

def box27034_9_gram433 : Tree 12 := .close 19 0x302121404230213042b632b663b464b3b46363b4b463b310b21063b4b14363b0b430b120b310
private theorem box27034_9_gram433_checked : box27034_9_gram433.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram427_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram433_run (by decide +kernel)

def box27034_9_gram427 : Tree 12 := .split 0 0x0 0 11 (160487578222319) box27034_9_gram428 box27034_9_gram433
private theorem box27034_9_gram427_checked : box27034_9_gram427.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram363_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram427_run box27034_9_gram427_left_eq box27034_9_gram427_right_eq box27034_9_gram428_checked box27034_9_gram433_checked

def box27034_9_gram363 : Tree 12 := .split 1 0x6320 4 6 (-115399824534878) box27034_9_gram364 box27034_9_gram427
theorem box27034_9_gram363_checked : box27034_9_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram362_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram363_run box27034_9_gram363_left_eq box27034_9_gram363_right_eq box27034_9_gram364_checked box27034_9_gram427_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
