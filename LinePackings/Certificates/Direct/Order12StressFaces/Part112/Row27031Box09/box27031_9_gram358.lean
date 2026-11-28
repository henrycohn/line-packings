module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box09.Bounds

/-! # Gram checks for row 27031 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_9_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram357_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_9_gram358_run0 : Option (Grid 12) := box27031_9_gram358_run0Rows.map Grid.ofRows
private theorem box27031_9_gram358_run0_eq : (box27031_9_gram357_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_9_gram358_run0 := by decide +kernel

private theorem box27031_9_gram358_run : box27031_9_gram357_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_9_gram358_run0 :=
  box27031_9_gram358_run0_eq

private def box27031_9_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram358_run0 0 0 0 7 (89850038407935) false).map Grid.toRows)
private def box27031_9_gram358_left : Option (Grid 12) := box27031_9_gram358_leftRows.map Grid.ofRows
private theorem box27031_9_gram358_left_eq : splitChild? row27031Orientation.signs box27031_9_gram358_run0 0 0 0 7 (89850038407935) false = box27031_9_gram358_left := by decide +kernel

private def box27031_9_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram358_run0 0 0 0 7 (89850038407935) true).map Grid.toRows)
private def box27031_9_gram358_right : Option (Grid 12) := box27031_9_gram358_rightRows.map Grid.ofRows
private theorem box27031_9_gram358_right_eq : splitChild? row27031Orientation.signs box27031_9_gram358_run0 0 0 0 7 (89850038407935) true = box27031_9_gram358_right := by decide +kernel

private def box27031_9_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram358_left.bind (run row27031Orientation.signs 3 0x907242707340))).map Grid.toRows)
private def box27031_9_gram359_run0 : Option (Grid 12) := box27031_9_gram359_run0Rows.map Grid.ofRows
private theorem box27031_9_gram359_run0_eq : (box27031_9_gram358_left.bind (run row27031Orientation.signs 3 0x907242707340)) = box27031_9_gram359_run0 := by decide +kernel

private theorem box27031_9_gram359_run : box27031_9_gram358_left.bind (run row27031Orientation.signs 3 0x907242707340) = box27031_9_gram359_run0 :=
  box27031_9_gram359_run0_eq

private def box27031_9_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram359_run0 0 0 0 10 (27491077719765) false).map Grid.toRows)
private def box27031_9_gram359_left : Option (Grid 12) := box27031_9_gram359_leftRows.map Grid.ofRows
private theorem box27031_9_gram359_left_eq : splitChild? row27031Orientation.signs box27031_9_gram359_run0 0 0 0 10 (27491077719765) false = box27031_9_gram359_left := by decide +kernel

private def box27031_9_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram359_run0 0 0 0 10 (27491077719765) true).map Grid.toRows)
private def box27031_9_gram359_right : Option (Grid 12) := box27031_9_gram359_rightRows.map Grid.ofRows
private theorem box27031_9_gram359_right_eq : splitChild? row27031Orientation.signs box27031_9_gram359_run0 0 0 0 10 (27491077719765) true = box27031_9_gram359_right := by decide +kernel

private def box27031_9_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram359_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_9_gram360_run0 : Option (Grid 12) := box27031_9_gram360_run0Rows.map Grid.ofRows
private theorem box27031_9_gram360_run0_eq : (box27031_9_gram359_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_9_gram360_run0 := by decide +kernel

private theorem box27031_9_gram360_run : box27031_9_gram359_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_9_gram360_run0 :=
  box27031_9_gram360_run0_eq

private def box27031_9_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram360_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram360_left : Option (Grid 12) := box27031_9_gram360_leftRows.map Grid.ofRows
private theorem box27031_9_gram360_left_eq : splitChild? row27031Orientation.signs box27031_9_gram360_run0 0 0 4 7 (-161441033371360) false = box27031_9_gram360_left := by decide +kernel

private def box27031_9_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram360_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram360_right : Option (Grid 12) := box27031_9_gram360_rightRows.map Grid.ofRows
private theorem box27031_9_gram360_right_eq : splitChild? row27031Orientation.signs box27031_9_gram360_run0 0 0 4 7 (-161441033371360) true = box27031_9_gram360_right := by decide +kernel

private def box27031_9_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram360_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_9_gram361_run0 : Option (Grid 12) := box27031_9_gram361_run0Rows.map Grid.ofRows
private theorem box27031_9_gram361_run0_eq : (box27031_9_gram360_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_9_gram361_run0 := by decide +kernel

private theorem box27031_9_gram361_run : box27031_9_gram360_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_9_gram361_run0 :=
  box27031_9_gram361_run0_eq

private def box27031_9_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram361_run0 0 0 0 7 (56583722634924) false).map Grid.toRows)
private def box27031_9_gram361_left : Option (Grid 12) := box27031_9_gram361_leftRows.map Grid.ofRows
private theorem box27031_9_gram361_left_eq : splitChild? row27031Orientation.signs box27031_9_gram361_run0 0 0 0 7 (56583722634924) false = box27031_9_gram361_left := by decide +kernel

private def box27031_9_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram361_run0 0 0 0 7 (56583722634924) true).map Grid.toRows)
private def box27031_9_gram361_right : Option (Grid 12) := box27031_9_gram361_rightRows.map Grid.ofRows
private theorem box27031_9_gram361_right_eq : splitChild? row27031Orientation.signs box27031_9_gram361_run0 0 0 0 7 (56583722634924) true = box27031_9_gram361_right := by decide +kernel

private def box27031_9_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram361_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470))).map Grid.toRows)
private def box27031_9_gram362_run0 : Option (Grid 12) := box27031_9_gram362_run0Rows.map Grid.ofRows
private theorem box27031_9_gram362_run0_eq : (box27031_9_gram361_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470)) = box27031_9_gram362_run0 := by decide +kernel

private theorem box27031_9_gram362_run : box27031_9_gram361_left.bind (run row27031Orientation.signs 4 0xa497a94090a7a470) = box27031_9_gram362_run0 :=
  box27031_9_gram362_run0_eq

def box27031_9_gram362 : Tree 12 := .close 4 0xa497a94090a7a470
private theorem box27031_9_gram362_checked : box27031_9_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram361_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram362_run (by decide +kernel)

private def box27031_9_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram361_right.bind (run row27031Orientation.signs 6 0x9041917471407130734073a0))).map Grid.toRows)
private def box27031_9_gram363_run0 : Option (Grid 12) := box27031_9_gram363_run0Rows.map Grid.ofRows
private theorem box27031_9_gram363_run0_eq : (box27031_9_gram361_right.bind (run row27031Orientation.signs 6 0x9041917471407130734073a0)) = box27031_9_gram363_run0 := by decide +kernel

private theorem box27031_9_gram363_run : box27031_9_gram361_right.bind (run row27031Orientation.signs 6 0x9041917471407130734073a0) = box27031_9_gram363_run0 :=
  box27031_9_gram363_run0_eq

private def box27031_9_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram363_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram363_left : Option (Grid 12) := box27031_9_gram363_leftRows.map Grid.ofRows
private theorem box27031_9_gram363_left_eq : splitChild? row27031Orientation.signs box27031_9_gram363_run0 0 0 0 10 (3993745727004) false = box27031_9_gram363_left := by decide +kernel

private def box27031_9_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram363_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram363_right : Option (Grid 12) := box27031_9_gram363_rightRows.map Grid.ofRows
private theorem box27031_9_gram363_right_eq : splitChild? row27031Orientation.signs box27031_9_gram363_run0 0 0 0 10 (3993745727004) true = box27031_9_gram363_right := by decide +kernel

private def box27031_9_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram363_left.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_9_gram364_run0 : Option (Grid 12) := box27031_9_gram364_run0Rows.map Grid.ofRows
private theorem box27031_9_gram364_run0_eq : (box27031_9_gram363_left.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_9_gram364_run0 := by decide +kernel

private theorem box27031_9_gram364_run : box27031_9_gram363_left.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_9_gram364_run0 :=
  box27031_9_gram364_run0_eq

private def box27031_9_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram364_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram364_left : Option (Grid 12) := box27031_9_gram364_leftRows.map Grid.ofRows
private theorem box27031_9_gram364_left_eq : splitChild? row27031Orientation.signs box27031_9_gram364_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram364_left := by decide +kernel

private def box27031_9_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram364_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram364_right : Option (Grid 12) := box27031_9_gram364_rightRows.map Grid.ofRows
private theorem box27031_9_gram364_right_eq : splitChild? row27031Orientation.signs box27031_9_gram364_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram364_right := by decide +kernel

private def box27031_9_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram364_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974))).map Grid.toRows)
private def box27031_9_gram365_run0 : Option (Grid 12) := box27031_9_gram365_run0Rows.map Grid.ofRows
private theorem box27031_9_gram365_run0_eq : (box27031_9_gram364_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974)) = box27031_9_gram365_run0 := by decide +kernel

private theorem box27031_9_gram365_run : box27031_9_gram364_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974) = box27031_9_gram365_run0 :=
  box27031_9_gram365_run0_eq

def box27031_9_gram365 : Tree 12 := .close 6 0x9074907292a0a97090a4a974
private theorem box27031_9_gram365_checked : box27031_9_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram364_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram365_run (by decide +kernel)

private def box27031_9_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram364_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_9_gram366_run0 : Option (Grid 12) := box27031_9_gram366_run0Rows.map Grid.ofRows
private theorem box27031_9_gram366_run0_eq : (box27031_9_gram364_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_9_gram366_run0 := by decide +kernel

private theorem box27031_9_gram366_run : box27031_9_gram364_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_9_gram366_run0 :=
  box27031_9_gram366_run0_eq

def box27031_9_gram366 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_9_gram366_checked : box27031_9_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram364_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram366_run (by decide +kernel)

def box27031_9_gram364 : Tree 12 := .split 2 0xa470a270 4 7 (-184461637789601) box27031_9_gram365 box27031_9_gram366
private theorem box27031_9_gram364_checked : box27031_9_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram363_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram364_run box27031_9_gram364_left_eq box27031_9_gram364_right_eq box27031_9_gram365_checked box27031_9_gram366_checked

private def box27031_9_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram363_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_9_gram367_run0 : Option (Grid 12) := box27031_9_gram367_run0Rows.map Grid.ofRows
private theorem box27031_9_gram367_run0_eq : (box27031_9_gram363_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_9_gram367_run0 := by decide +kernel

private theorem box27031_9_gram367_run : box27031_9_gram363_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_9_gram367_run0 :=
  box27031_9_gram367_run0_eq

private def box27031_9_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram367_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram367_left : Option (Grid 12) := box27031_9_gram367_leftRows.map Grid.ofRows
private theorem box27031_9_gram367_left_eq : splitChild? row27031Orientation.signs box27031_9_gram367_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram367_left := by decide +kernel

private def box27031_9_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram367_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram367_right : Option (Grid 12) := box27031_9_gram367_rightRows.map Grid.ofRows
private theorem box27031_9_gram367_right_eq : splitChild? row27031Orientation.signs box27031_9_gram367_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram367_right := by decide +kernel

private def box27031_9_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram367_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_9_gram368_run0 : Option (Grid 12) := box27031_9_gram368_run0Rows.map Grid.ofRows
private theorem box27031_9_gram368_run0_eq : (box27031_9_gram367_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_9_gram368_run0 := by decide +kernel

private theorem box27031_9_gram368_run : box27031_9_gram367_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_9_gram368_run0 :=
  box27031_9_gram368_run0_eq

def box27031_9_gram368 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_9_gram368_checked : box27031_9_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram367_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram368_run (by decide +kernel)

private def box27031_9_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram367_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_9_gram369_run0 : Option (Grid 12) := box27031_9_gram369_run0Rows.map Grid.ofRows
private theorem box27031_9_gram369_run0_eq : (box27031_9_gram367_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_9_gram369_run0 := by decide +kernel

private theorem box27031_9_gram369_run : box27031_9_gram367_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_9_gram369_run0 :=
  box27031_9_gram369_run0_eq

def box27031_9_gram369 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_9_gram369_checked : box27031_9_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram367_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram369_run (by decide +kernel)

def box27031_9_gram367 : Tree 12 := .split 1 0xa270 4 7 (-184461637789601) box27031_9_gram368 box27031_9_gram369
private theorem box27031_9_gram367_checked : box27031_9_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram363_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram367_run box27031_9_gram367_left_eq box27031_9_gram367_right_eq box27031_9_gram368_checked box27031_9_gram369_checked

def box27031_9_gram363 : Tree 12 := .split 6 0x9041917471407130734073a0 0 10 (3993745727004) box27031_9_gram364 box27031_9_gram367
private theorem box27031_9_gram363_checked : box27031_9_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram361_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram363_run box27031_9_gram363_left_eq box27031_9_gram363_right_eq box27031_9_gram364_checked box27031_9_gram367_checked

def box27031_9_gram361 : Tree 12 := .split 1 0xa497 0 7 (56583722634924) box27031_9_gram362 box27031_9_gram363
private theorem box27031_9_gram361_checked : box27031_9_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram360_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram361_run box27031_9_gram361_left_eq box27031_9_gram361_right_eq box27031_9_gram362_checked box27031_9_gram363_checked

private theorem box27031_9_gram370_run : box27031_9_gram360_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram360_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram360_right

private def box27031_9_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram360_right 0 0 0 7 (56583722634924) false).map Grid.toRows)
private def box27031_9_gram370_left : Option (Grid 12) := box27031_9_gram370_leftRows.map Grid.ofRows
private theorem box27031_9_gram370_left_eq : splitChild? row27031Orientation.signs box27031_9_gram360_right 0 0 0 7 (56583722634924) false = box27031_9_gram370_left := by decide +kernel

private def box27031_9_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram360_right 0 0 0 7 (56583722634924) true).map Grid.toRows)
private def box27031_9_gram370_right : Option (Grid 12) := box27031_9_gram370_rightRows.map Grid.ofRows
private theorem box27031_9_gram370_right_eq : splitChild? row27031Orientation.signs box27031_9_gram360_right 0 0 0 7 (56583722634924) true = box27031_9_gram370_right := by decide +kernel

private def box27031_9_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram370_left.bind (run row27031Orientation.signs 6 0xa497a470a94074a990a7a470))).map Grid.toRows)
private def box27031_9_gram371_run0 : Option (Grid 12) := box27031_9_gram371_run0Rows.map Grid.ofRows
private theorem box27031_9_gram371_run0_eq : (box27031_9_gram370_left.bind (run row27031Orientation.signs 6 0xa497a470a94074a990a7a470)) = box27031_9_gram371_run0 := by decide +kernel

private theorem box27031_9_gram371_run : box27031_9_gram370_left.bind (run row27031Orientation.signs 6 0xa497a470a94074a990a7a470) = box27031_9_gram371_run0 :=
  box27031_9_gram371_run0_eq

def box27031_9_gram371 : Tree 12 := .close 6 0xa497a470a94074a990a7a470
private theorem box27031_9_gram371_checked : box27031_9_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram370_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram371_run (by decide +kernel)

private def box27031_9_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram370_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0))).map Grid.toRows)
private def box27031_9_gram372_run0 : Option (Grid 12) := box27031_9_gram372_run0Rows.map Grid.ofRows
private theorem box27031_9_gram372_run0_eq : (box27031_9_gram370_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0)) = box27031_9_gram372_run0 := by decide +kernel

private theorem box27031_9_gram372_run : box27031_9_gram370_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0) = box27031_9_gram372_run0 :=
  box27031_9_gram372_run0_eq

private def box27031_9_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram372_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram372_left : Option (Grid 12) := box27031_9_gram372_leftRows.map Grid.ofRows
private theorem box27031_9_gram372_left_eq : splitChild? row27031Orientation.signs box27031_9_gram372_run0 0 0 0 10 (3993745727004) false = box27031_9_gram372_left := by decide +kernel

private def box27031_9_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram372_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram372_right : Option (Grid 12) := box27031_9_gram372_rightRows.map Grid.ofRows
private theorem box27031_9_gram372_right_eq : splitChild? row27031Orientation.signs box27031_9_gram372_run0 0 0 0 10 (3993745727004) true = box27031_9_gram372_right := by decide +kernel

private def box27031_9_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram372_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_9_gram373_run0 : Option (Grid 12) := box27031_9_gram373_run0Rows.map Grid.ofRows
private theorem box27031_9_gram373_run0_eq : (box27031_9_gram372_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270)) = box27031_9_gram373_run0 := by decide +kernel

private theorem box27031_9_gram373_run : box27031_9_gram372_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270) = box27031_9_gram373_run0 :=
  box27031_9_gram373_run0_eq

def box27031_9_gram373 : Tree 12 := .close 9 0x7420429792a1a97121a0a14042a0a470a270
private theorem box27031_9_gram373_checked : box27031_9_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram372_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram373_run (by decide +kernel)

private def box27031_9_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram372_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_9_gram374_run0 : Option (Grid 12) := box27031_9_gram374_run0Rows.map Grid.ofRows
private theorem box27031_9_gram374_run0_eq : (box27031_9_gram372_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_9_gram374_run0 := by decide +kernel

private theorem box27031_9_gram374_run : box27031_9_gram372_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_9_gram374_run0 :=
  box27031_9_gram374_run0_eq

private def box27031_9_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram374_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram374_left : Option (Grid 12) := box27031_9_gram374_leftRows.map Grid.ofRows
private theorem box27031_9_gram374_left_eq : splitChild? row27031Orientation.signs box27031_9_gram374_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram374_left := by decide +kernel

private def box27031_9_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram374_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram374_right : Option (Grid 12) := box27031_9_gram374_rightRows.map Grid.ofRows
private theorem box27031_9_gram374_right_eq : splitChild? row27031Orientation.signs box27031_9_gram374_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram374_right := by decide +kernel

private def box27031_9_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram374_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_9_gram375_run0 : Option (Grid 12) := box27031_9_gram375_run0Rows.map Grid.ofRows
private theorem box27031_9_gram375_run0_eq : (box27031_9_gram374_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_9_gram375_run0 := by decide +kernel

private theorem box27031_9_gram375_run : box27031_9_gram374_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_9_gram375_run0 :=
  box27031_9_gram375_run0_eq

def box27031_9_gram375 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_9_gram375_checked : box27031_9_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram374_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram375_run (by decide +kernel)

private def box27031_9_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram374_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_9_gram376_run0 : Option (Grid 12) := box27031_9_gram376_run0Rows.map Grid.ofRows
private theorem box27031_9_gram376_run0_eq : (box27031_9_gram374_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_9_gram376_run0 := by decide +kernel

private theorem box27031_9_gram376_run : box27031_9_gram374_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_9_gram376_run0 :=
  box27031_9_gram376_run0_eq

def box27031_9_gram376 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_9_gram376_checked : box27031_9_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram374_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram376_run (by decide +kernel)

def box27031_9_gram374 : Tree 12 := .split 1 0xa270 4 7 (-138420428953119) box27031_9_gram375 box27031_9_gram376
private theorem box27031_9_gram374_checked : box27031_9_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram372_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram374_run box27031_9_gram374_left_eq box27031_9_gram374_right_eq box27031_9_gram375_checked box27031_9_gram376_checked

def box27031_9_gram372 : Tree 12 := .split 5 0x904191747140713073a0 0 10 (3993745727004) box27031_9_gram373 box27031_9_gram374
private theorem box27031_9_gram372_checked : box27031_9_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram370_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram372_run box27031_9_gram372_left_eq box27031_9_gram372_right_eq box27031_9_gram373_checked box27031_9_gram374_checked

def box27031_9_gram370 : Tree 12 := .split 0 0x0 0 7 (56583722634924) box27031_9_gram371 box27031_9_gram372
private theorem box27031_9_gram370_checked : box27031_9_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram360_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram370_run box27031_9_gram370_left_eq box27031_9_gram370_right_eq box27031_9_gram371_checked box27031_9_gram372_checked

def box27031_9_gram360 : Tree 12 := .split 1 0xa430 4 7 (-161441033371360) box27031_9_gram361 box27031_9_gram370
private theorem box27031_9_gram360_checked : box27031_9_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram359_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram360_run box27031_9_gram360_left_eq box27031_9_gram360_right_eq box27031_9_gram361_checked box27031_9_gram370_checked

private def box27031_9_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram359_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430))).map Grid.toRows)
private def box27031_9_gram377_run0 : Option (Grid 12) := box27031_9_gram377_run0Rows.map Grid.ofRows
private theorem box27031_9_gram377_run0_eq : (box27031_9_gram359_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430)) = box27031_9_gram377_run0 := by decide +kernel

private theorem box27031_9_gram377_run : box27031_9_gram359_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430) = box27031_9_gram377_run0 :=
  box27031_9_gram377_run0_eq

private def box27031_9_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram377_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram377_left : Option (Grid 12) := box27031_9_gram377_leftRows.map Grid.ofRows
private theorem box27031_9_gram377_left_eq : splitChild? row27031Orientation.signs box27031_9_gram377_run0 0 0 4 7 (-161441033371360) false = box27031_9_gram377_left := by decide +kernel

private def box27031_9_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram377_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram377_right : Option (Grid 12) := box27031_9_gram377_rightRows.map Grid.ofRows
private theorem box27031_9_gram377_right_eq : splitChild? row27031Orientation.signs box27031_9_gram377_run0 0 0 4 7 (-161441033371360) true = box27031_9_gram377_right := by decide +kernel

private def box27031_9_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram377_left.bind (run row27031Orientation.signs 3 0x54a1a140a497))).map Grid.toRows)
private def box27031_9_gram378_run0 : Option (Grid 12) := box27031_9_gram378_run0Rows.map Grid.ofRows
private theorem box27031_9_gram378_run0_eq : (box27031_9_gram377_left.bind (run row27031Orientation.signs 3 0x54a1a140a497)) = box27031_9_gram378_run0 := by decide +kernel

private theorem box27031_9_gram378_run : box27031_9_gram377_left.bind (run row27031Orientation.signs 3 0x54a1a140a497) = box27031_9_gram378_run0 :=
  box27031_9_gram378_run0_eq

private def box27031_9_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram378_run0 0 0 0 7 (56583722634924) false).map Grid.toRows)
private def box27031_9_gram378_left : Option (Grid 12) := box27031_9_gram378_leftRows.map Grid.ofRows
private theorem box27031_9_gram378_left_eq : splitChild? row27031Orientation.signs box27031_9_gram378_run0 0 0 0 7 (56583722634924) false = box27031_9_gram378_left := by decide +kernel

private def box27031_9_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram378_run0 0 0 0 7 (56583722634924) true).map Grid.toRows)
private def box27031_9_gram378_right : Option (Grid 12) := box27031_9_gram378_rightRows.map Grid.ofRows
private theorem box27031_9_gram378_right_eq : splitChild? row27031Orientation.signs box27031_9_gram378_run0 0 0 0 7 (56583722634924) true = box27031_9_gram378_right := by decide +kernel

private def box27031_9_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram378_left.bind (run row27031Orientation.signs 10 0x50a4541050a4541050a490419174907271407130))).map Grid.toRows)
private def box27031_9_gram379_run0 : Option (Grid 12) := box27031_9_gram379_run0Rows.map Grid.ofRows
private theorem box27031_9_gram379_run0_eq : (box27031_9_gram378_left.bind (run row27031Orientation.signs 10 0x50a4541050a4541050a490419174907271407130)) = box27031_9_gram379_run0 := by decide +kernel

private theorem box27031_9_gram379_run : box27031_9_gram378_left.bind (run row27031Orientation.signs 10 0x50a4541050a4541050a490419174907271407130) = box27031_9_gram379_run0 :=
  box27031_9_gram379_run0_eq

private def box27031_9_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram379_run0 0 0 0 10 (50988409712526) false).map Grid.toRows)
private def box27031_9_gram379_left : Option (Grid 12) := box27031_9_gram379_leftRows.map Grid.ofRows
private theorem box27031_9_gram379_left_eq : splitChild? row27031Orientation.signs box27031_9_gram379_run0 0 0 0 10 (50988409712526) false = box27031_9_gram379_left := by decide +kernel

private def box27031_9_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram379_run0 0 0 0 10 (50988409712526) true).map Grid.toRows)
private def box27031_9_gram379_right : Option (Grid 12) := box27031_9_gram379_rightRows.map Grid.ofRows
private theorem box27031_9_gram379_right_eq : splitChild? row27031Orientation.signs box27031_9_gram379_run0 0 0 0 10 (50988409712526) true = box27031_9_gram379_right := by decide +kernel

private def box27031_9_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram379_left.bind (run row27031Orientation.signs 1 0xa470))).map Grid.toRows)
private def box27031_9_gram380_run0 : Option (Grid 12) := box27031_9_gram380_run0Rows.map Grid.ofRows
private theorem box27031_9_gram380_run0_eq : (box27031_9_gram379_left.bind (run row27031Orientation.signs 1 0xa470)) = box27031_9_gram380_run0 := by decide +kernel

private theorem box27031_9_gram380_run : box27031_9_gram379_left.bind (run row27031Orientation.signs 1 0xa470) = box27031_9_gram380_run0 :=
  box27031_9_gram380_run0_eq

private def box27031_9_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram380_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram380_left : Option (Grid 12) := box27031_9_gram380_leftRows.map Grid.ofRows
private theorem box27031_9_gram380_left_eq : splitChild? row27031Orientation.signs box27031_9_gram380_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram380_left := by decide +kernel

private def box27031_9_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram380_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram380_right : Option (Grid 12) := box27031_9_gram380_rightRows.map Grid.ofRows
private theorem box27031_9_gram380_right_eq : splitChild? row27031Orientation.signs box27031_9_gram380_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram380_right := by decide +kernel

private def box27031_9_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram380_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974))).map Grid.toRows)
private def box27031_9_gram381_run0 : Option (Grid 12) := box27031_9_gram381_run0Rows.map Grid.ofRows
private theorem box27031_9_gram381_run0_eq : (box27031_9_gram380_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974)) = box27031_9_gram381_run0 := by decide +kernel

private theorem box27031_9_gram381_run : box27031_9_gram380_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974) = box27031_9_gram381_run0 :=
  box27031_9_gram381_run0_eq

def box27031_9_gram381 : Tree 12 := .close 4 0xa970a94090a4a974
private theorem box27031_9_gram381_checked : box27031_9_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram380_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram381_run (by decide +kernel)

private def box27031_9_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram380_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470))).map Grid.toRows)
private def box27031_9_gram382_run0 : Option (Grid 12) := box27031_9_gram382_run0Rows.map Grid.ofRows
private theorem box27031_9_gram382_run0_eq : (box27031_9_gram380_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470)) = box27031_9_gram382_run0 := by decide +kernel

private theorem box27031_9_gram382_run : box27031_9_gram380_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470) = box27031_9_gram382_run0 :=
  box27031_9_gram382_run0_eq

def box27031_9_gram382 : Tree 12 := .close 4 0x974090a4a974a470
private theorem box27031_9_gram382_checked : box27031_9_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram380_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram382_run (by decide +kernel)

def box27031_9_gram380 : Tree 12 := .split 1 0xa470 4 7 (-184461637789601) box27031_9_gram381 box27031_9_gram382
private theorem box27031_9_gram380_checked : box27031_9_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram379_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram380_run box27031_9_gram380_left_eq box27031_9_gram380_right_eq box27031_9_gram381_checked box27031_9_gram382_checked

private def box27031_9_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram379_right.bind (run row27031Orientation.signs 4 0xa05454a0a450a430))).map Grid.toRows)
private def box27031_9_gram383_run0 : Option (Grid 12) := box27031_9_gram383_run0Rows.map Grid.ofRows
private theorem box27031_9_gram383_run0_eq : (box27031_9_gram379_right.bind (run row27031Orientation.signs 4 0xa05454a0a450a430)) = box27031_9_gram383_run0 := by decide +kernel

private theorem box27031_9_gram383_run : box27031_9_gram379_right.bind (run row27031Orientation.signs 4 0xa05454a0a450a430) = box27031_9_gram383_run0 :=
  box27031_9_gram383_run0_eq

def box27031_9_gram383 : Tree 12 := .close 4 0xa05454a0a450a430
private theorem box27031_9_gram383_checked : box27031_9_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram379_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram383_run (by decide +kernel)

def box27031_9_gram379 : Tree 12 := .split 10 0x50a4541050a4541050a490419174907271407130 0 10 (50988409712526) box27031_9_gram380 box27031_9_gram383
private theorem box27031_9_gram379_checked : box27031_9_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram378_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram379_run box27031_9_gram379_left_eq box27031_9_gram379_right_eq box27031_9_gram380_checked box27031_9_gram383_checked

private def box27031_9_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram378_right.bind (run row27031Orientation.signs 9 0x50a4541050a49041541050a4917471307340))).map Grid.toRows)
private def box27031_9_gram384_run0 : Option (Grid 12) := box27031_9_gram384_run0Rows.map Grid.ofRows
private theorem box27031_9_gram384_run0_eq : (box27031_9_gram378_right.bind (run row27031Orientation.signs 9 0x50a4541050a49041541050a4917471307340)) = box27031_9_gram384_run0 := by decide +kernel

private theorem box27031_9_gram384_run : box27031_9_gram378_right.bind (run row27031Orientation.signs 9 0x50a4541050a49041541050a4917471307340) = box27031_9_gram384_run0 :=
  box27031_9_gram384_run0_eq

private def box27031_9_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram384_run0 0 0 0 10 (50988409712526) false).map Grid.toRows)
private def box27031_9_gram384_left : Option (Grid 12) := box27031_9_gram384_leftRows.map Grid.ofRows
private theorem box27031_9_gram384_left_eq : splitChild? row27031Orientation.signs box27031_9_gram384_run0 0 0 0 10 (50988409712526) false = box27031_9_gram384_left := by decide +kernel

private def box27031_9_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram384_run0 0 0 0 10 (50988409712526) true).map Grid.toRows)
private def box27031_9_gram384_right : Option (Grid 12) := box27031_9_gram384_rightRows.map Grid.ofRows
private theorem box27031_9_gram384_right_eq : splitChild? row27031Orientation.signs box27031_9_gram384_run0 0 0 0 10 (50988409712526) true = box27031_9_gram384_right := by decide +kernel

private def box27031_9_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram384_left.bind (run row27031Orientation.signs 9 0x541050a4541075a342a032a0a270a340a430))).map Grid.toRows)
private def box27031_9_gram385_run0 : Option (Grid 12) := box27031_9_gram385_run0Rows.map Grid.ofRows
private theorem box27031_9_gram385_run0_eq : (box27031_9_gram384_left.bind (run row27031Orientation.signs 9 0x541050a4541075a342a032a0a270a340a430)) = box27031_9_gram385_run0 := by decide +kernel

private theorem box27031_9_gram385_run : box27031_9_gram384_left.bind (run row27031Orientation.signs 9 0x541050a4541075a342a032a0a270a340a430) = box27031_9_gram385_run0 :=
  box27031_9_gram385_run0_eq

private def box27031_9_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram385_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram385_left : Option (Grid 12) := box27031_9_gram385_leftRows.map Grid.ofRows
private theorem box27031_9_gram385_left_eq : splitChild? row27031Orientation.signs box27031_9_gram385_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram385_left := by decide +kernel

private def box27031_9_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram385_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram385_right : Option (Grid 12) := box27031_9_gram385_rightRows.map Grid.ofRows
private theorem box27031_9_gram385_right_eq : splitChild? row27031Orientation.signs box27031_9_gram385_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram385_right := by decide +kernel

private def box27031_9_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram385_left.bind (run row27031Orientation.signs 5 0x9072924090a4a974a470))).map Grid.toRows)
private def box27031_9_gram386_run0 : Option (Grid 12) := box27031_9_gram386_run0Rows.map Grid.ofRows
private theorem box27031_9_gram386_run0_eq : (box27031_9_gram385_left.bind (run row27031Orientation.signs 5 0x9072924090a4a974a470)) = box27031_9_gram386_run0 := by decide +kernel

private theorem box27031_9_gram386_run : box27031_9_gram385_left.bind (run row27031Orientation.signs 5 0x9072924090a4a974a470) = box27031_9_gram386_run0 :=
  box27031_9_gram386_run0_eq

def box27031_9_gram386 : Tree 12 := .close 5 0x9072924090a4a974a470
private theorem box27031_9_gram386_checked : box27031_9_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram385_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram386_run (by decide +kernel)

private def box27031_9_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram385_right.bind (run row27031Orientation.signs 18 0x974292a0a9704270a24074204297927590a4a974957475a352a395714270327073407140))).map Grid.toRows)
private def box27031_9_gram387_run0 : Option (Grid 12) := box27031_9_gram387_run0Rows.map Grid.ofRows
private theorem box27031_9_gram387_run0_eq : (box27031_9_gram385_right.bind (run row27031Orientation.signs 18 0x974292a0a9704270a24074204297927590a4a974957475a352a395714270327073407140)) = box27031_9_gram387_run0 := by decide +kernel

private theorem box27031_9_gram387_run : box27031_9_gram385_right.bind (run row27031Orientation.signs 18 0x974292a0a9704270a24074204297927590a4a974957475a352a395714270327073407140) = box27031_9_gram387_run0 :=
  box27031_9_gram387_run0_eq

def box27031_9_gram387 : Tree 12 := .close 18 0x974292a0a9704270a24074204297927590a4a974957475a352a395714270327073407140
private theorem box27031_9_gram387_checked : box27031_9_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram385_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram387_run (by decide +kernel)

def box27031_9_gram385 : Tree 12 := .split 9 0x541050a4541075a342a032a0a270a340a430 4 7 (-184461637789601) box27031_9_gram386 box27031_9_gram387
private theorem box27031_9_gram385_checked : box27031_9_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram384_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram385_run box27031_9_gram385_left_eq box27031_9_gram385_right_eq box27031_9_gram386_checked box27031_9_gram387_checked

private def box27031_9_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram384_right.bind (run row27031Orientation.signs 4 0xa05454a0a450a430))).map Grid.toRows)
private def box27031_9_gram388_run0 : Option (Grid 12) := box27031_9_gram388_run0Rows.map Grid.ofRows
private theorem box27031_9_gram388_run0_eq : (box27031_9_gram384_right.bind (run row27031Orientation.signs 4 0xa05454a0a450a430)) = box27031_9_gram388_run0 := by decide +kernel

private theorem box27031_9_gram388_run : box27031_9_gram384_right.bind (run row27031Orientation.signs 4 0xa05454a0a450a430) = box27031_9_gram388_run0 :=
  box27031_9_gram388_run0_eq

def box27031_9_gram388 : Tree 12 := .close 4 0xa05454a0a450a430
private theorem box27031_9_gram388_checked : box27031_9_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram384_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram388_run (by decide +kernel)

def box27031_9_gram384 : Tree 12 := .split 9 0x50a4541050a49041541050a4917471307340 0 10 (50988409712526) box27031_9_gram385 box27031_9_gram388
private theorem box27031_9_gram384_checked : box27031_9_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram378_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram384_run box27031_9_gram384_left_eq box27031_9_gram384_right_eq box27031_9_gram385_checked box27031_9_gram388_checked

def box27031_9_gram378 : Tree 12 := .split 3 0x54a1a140a497 0 7 (56583722634924) box27031_9_gram379 box27031_9_gram384
private theorem box27031_9_gram378_checked : box27031_9_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram377_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram378_run box27031_9_gram378_left_eq box27031_9_gram378_right_eq box27031_9_gram379_checked box27031_9_gram384_checked

private theorem box27031_9_gram389_run : box27031_9_gram377_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram377_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram377_right

private def box27031_9_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram377_right 0 0 0 7 (56583722634924) false).map Grid.toRows)
private def box27031_9_gram389_left : Option (Grid 12) := box27031_9_gram389_leftRows.map Grid.ofRows
private theorem box27031_9_gram389_left_eq : splitChild? row27031Orientation.signs box27031_9_gram377_right 0 0 0 7 (56583722634924) false = box27031_9_gram389_left := by decide +kernel

private def box27031_9_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram377_right 0 0 0 7 (56583722634924) true).map Grid.toRows)
private def box27031_9_gram389_right : Option (Grid 12) := box27031_9_gram389_rightRows.map Grid.ofRows
private theorem box27031_9_gram389_right_eq : splitChild? row27031Orientation.signs box27031_9_gram377_right 0 0 0 7 (56583722634924) true = box27031_9_gram389_right := by decide +kernel

private def box27031_9_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram389_left.bind (run row27031Orientation.signs 12 0x4231321021303210213091745073a4703270734071407130))).map Grid.toRows)
private def box27031_9_gram390_run0 : Option (Grid 12) := box27031_9_gram390_run0Rows.map Grid.ofRows
private theorem box27031_9_gram390_run0_eq : (box27031_9_gram389_left.bind (run row27031Orientation.signs 12 0x4231321021303210213091745073a4703270734071407130)) = box27031_9_gram390_run0 := by decide +kernel

private theorem box27031_9_gram390_run : box27031_9_gram389_left.bind (run row27031Orientation.signs 12 0x4231321021303210213091745073a4703270734071407130) = box27031_9_gram390_run0 :=
  box27031_9_gram390_run0_eq

private def box27031_9_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram390_run0 0 0 0 10 (50988409712526) false).map Grid.toRows)
private def box27031_9_gram390_left : Option (Grid 12) := box27031_9_gram390_leftRows.map Grid.ofRows
private theorem box27031_9_gram390_left_eq : splitChild? row27031Orientation.signs box27031_9_gram390_run0 0 0 0 10 (50988409712526) false = box27031_9_gram390_left := by decide +kernel

private def box27031_9_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram390_run0 0 0 0 10 (50988409712526) true).map Grid.toRows)
private def box27031_9_gram390_right : Option (Grid 12) := box27031_9_gram390_rightRows.map Grid.ofRows
private theorem box27031_9_gram390_right_eq : splitChild? row27031Orientation.signs box27031_9_gram390_run0 0 0 0 10 (50988409712526) true = box27031_9_gram390_right := by decide +kernel

private def box27031_9_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram390_left.bind (run row27031Orientation.signs 25 0x40a550a450215240214042979231527093549541541095a750a47540541050a4541050a49341541091a450a454a1a140a470))).map Grid.toRows)
private def box27031_9_gram391_run0 : Option (Grid 12) := box27031_9_gram391_run0Rows.map Grid.ofRows
private theorem box27031_9_gram391_run0_eq : (box27031_9_gram390_left.bind (run row27031Orientation.signs 25 0x40a550a450215240214042979231527093549541541095a750a47540541050a4541050a49341541091a450a454a1a140a470)) = box27031_9_gram391_run0 := by decide +kernel

private theorem box27031_9_gram391_run : box27031_9_gram390_left.bind (run row27031Orientation.signs 25 0x40a550a450215240214042979231527093549541541095a750a47540541050a4541050a49341541091a450a454a1a140a470) = box27031_9_gram391_run0 :=
  box27031_9_gram391_run0_eq

def box27031_9_gram391 : Tree 12 := .close 25 0x40a550a450215240214042979231527093549541541095a750a47540541050a4541050a49341541091a450a454a1a140a470
private theorem box27031_9_gram391_checked : box27031_9_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram390_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram391_run (by decide +kernel)

private def box27031_9_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram390_right.bind (run row27031Orientation.signs 7 0xa450541050a454a1a45154a0a140))).map Grid.toRows)
private def box27031_9_gram392_run0 : Option (Grid 12) := box27031_9_gram392_run0Rows.map Grid.ofRows
private theorem box27031_9_gram392_run0_eq : (box27031_9_gram390_right.bind (run row27031Orientation.signs 7 0xa450541050a454a1a45154a0a140)) = box27031_9_gram392_run0 := by decide +kernel

private theorem box27031_9_gram392_run : box27031_9_gram390_right.bind (run row27031Orientation.signs 7 0xa450541050a454a1a45154a0a140) = box27031_9_gram392_run0 :=
  box27031_9_gram392_run0_eq

def box27031_9_gram392 : Tree 12 := .close 7 0xa450541050a454a1a45154a0a140
private theorem box27031_9_gram392_checked : box27031_9_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram390_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram392_run (by decide +kernel)

def box27031_9_gram390 : Tree 12 := .split 12 0x4231321021303210213091745073a4703270734071407130 0 10 (50988409712526) box27031_9_gram391 box27031_9_gram392
private theorem box27031_9_gram390_checked : box27031_9_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram389_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram390_run box27031_9_gram390_left_eq box27031_9_gram390_right_eq box27031_9_gram391_checked box27031_9_gram392_checked

private def box27031_9_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram389_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_9_gram393_run0 : Option (Grid 12) := box27031_9_gram393_run0Rows.map Grid.ofRows
private theorem box27031_9_gram393_run0_eq : (box27031_9_gram389_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_9_gram393_run0 := by decide +kernel

private theorem box27031_9_gram393_run : box27031_9_gram389_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_9_gram393_run0 :=
  box27031_9_gram393_run0_eq

private def box27031_9_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram393_run0 0 0 0 10 (50988409712526) false).map Grid.toRows)
private def box27031_9_gram393_left : Option (Grid 12) := box27031_9_gram393_leftRows.map Grid.ofRows
private theorem box27031_9_gram393_left_eq : splitChild? row27031Orientation.signs box27031_9_gram393_run0 0 0 0 10 (50988409712526) false = box27031_9_gram393_left := by decide +kernel

private def box27031_9_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram393_run0 0 0 0 10 (50988409712526) true).map Grid.toRows)
private def box27031_9_gram393_right : Option (Grid 12) := box27031_9_gram393_rightRows.map Grid.ofRows
private theorem box27031_9_gram393_right_eq : splitChild? row27031Orientation.signs box27031_9_gram393_run0 0 0 0 10 (50988409712526) true = box27031_9_gram393_right := by decide +kernel

private def box27031_9_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram393_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_9_gram394_run0 : Option (Grid 12) := box27031_9_gram394_run0Rows.map Grid.ofRows
private theorem box27031_9_gram394_run0_eq : (box27031_9_gram393_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_9_gram394_run0 := by decide +kernel

private theorem box27031_9_gram394_run : box27031_9_gram393_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_9_gram394_run0 :=
  box27031_9_gram394_run0_eq

private def box27031_9_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram394_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram394_left : Option (Grid 12) := box27031_9_gram394_leftRows.map Grid.ofRows
private theorem box27031_9_gram394_left_eq : splitChild? row27031Orientation.signs box27031_9_gram394_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram394_left := by decide +kernel

private def box27031_9_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram394_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram394_right : Option (Grid 12) := box27031_9_gram394_rightRows.map Grid.ofRows
private theorem box27031_9_gram394_right_eq : splitChild? row27031Orientation.signs box27031_9_gram394_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram394_right := by decide +kernel

private def box27031_9_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram394_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_9_gram395_run0 : Option (Grid 12) := box27031_9_gram395_run0Rows.map Grid.ofRows
private theorem box27031_9_gram395_run0_eq : (box27031_9_gram394_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_9_gram395_run0 := by decide +kernel

private theorem box27031_9_gram395_run : box27031_9_gram394_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_9_gram395_run0 :=
  box27031_9_gram395_run0_eq

def box27031_9_gram395 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_9_gram395_checked : box27031_9_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram394_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram395_run (by decide +kernel)

private def box27031_9_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram394_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_9_gram396_run0 : Option (Grid 12) := box27031_9_gram396_run0Rows.map Grid.ofRows
private theorem box27031_9_gram396_run0_eq : (box27031_9_gram394_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_9_gram396_run0 := by decide +kernel

private theorem box27031_9_gram396_run : box27031_9_gram394_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_9_gram396_run0 :=
  box27031_9_gram396_run0_eq

def box27031_9_gram396 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_9_gram396_checked : box27031_9_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram394_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram396_run (by decide +kernel)

def box27031_9_gram394 : Tree 12 := .split 1 0xa270 4 7 (-138420428953119) box27031_9_gram395 box27031_9_gram396
private theorem box27031_9_gram394_checked : box27031_9_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram393_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram394_run box27031_9_gram394_left_eq box27031_9_gram394_right_eq box27031_9_gram395_checked box27031_9_gram396_checked

private def box27031_9_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram393_right.bind (run row27031Orientation.signs 32 0x54a0a490a9705410a49790a450a4a9749072a940541092a7a49750a4a974a451a940a140541050a49072a451a14092a7a97454a1a451a140a4515021a1402130321052a3a451a340a14021303210a451a14032a0a470a270a430a130))).map Grid.toRows)
private def box27031_9_gram397_run0 : Option (Grid 12) := box27031_9_gram397_run0Rows.map Grid.ofRows
private theorem box27031_9_gram397_run0_eq : (box27031_9_gram393_right.bind (run row27031Orientation.signs 32 0x54a0a490a9705410a49790a450a4a9749072a940541092a7a49750a4a974a451a940a140541050a49072a451a14092a7a97454a1a451a140a4515021a1402130321052a3a451a340a14021303210a451a14032a0a470a270a430a130)) = box27031_9_gram397_run0 := by decide +kernel

private def box27031_9_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram397_run0.bind (run row27031Orientation.signs 14 0x54a0a490a9705410a49790a450a4a9749072a940541092a7a49750a4))).map Grid.toRows)
private def box27031_9_gram397_run32 : Option (Grid 12) := box27031_9_gram397_run32Rows.map Grid.ofRows
private theorem box27031_9_gram397_run32_eq : (box27031_9_gram397_run0.bind (run row27031Orientation.signs 14 0x54a0a490a9705410a49790a450a4a9749072a940541092a7a49750a4)) = box27031_9_gram397_run32 := by decide +kernel

private theorem box27031_9_gram397_run : box27031_9_gram393_right.bind (run row27031Orientation.signs 46 0x54a0a490a9705410a49790a450a4a9749072a940541092a7a49750a4a974a451a940a140541050a49072a451a14092a7a97454a1a451a140a4515021a1402130321052a3a451a340a14021303210a451a14032a0a470a270a430a130) = box27031_9_gram397_run32 :=
  run_from_eq row27031Orientation.signs 32 14 0x54a0a490a9705410a49790a450a4a9749072a940541092a7a49750a4a974a451a940a140541050a49072a451a14092a7a97454a1a451a140a4515021a1402130321052a3a451a340a14021303210a451a14032a0a470a270a430a130 box27031_9_gram397_run0_eq (box27031_9_gram397_run32_eq)

def box27031_9_gram397 : Tree 12 := .close 46 0x54a0a490a9705410a49790a450a4a9749072a940541092a7a49750a4a974a451a940a140541050a49072a451a14092a7a97454a1a451a140a4515021a1402130321052a3a451a340a14021303210a451a14032a0a470a270a430a130
private theorem box27031_9_gram397_checked : box27031_9_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram393_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram397_run (by decide +kernel)

def box27031_9_gram393 : Tree 12 := .split 4 0x9041917471407130 0 10 (50988409712526) box27031_9_gram394 box27031_9_gram397
private theorem box27031_9_gram393_checked : box27031_9_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram389_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram393_run box27031_9_gram393_left_eq box27031_9_gram393_right_eq box27031_9_gram394_checked box27031_9_gram397_checked

def box27031_9_gram389 : Tree 12 := .split 0 0x0 0 7 (56583722634924) box27031_9_gram390 box27031_9_gram393
private theorem box27031_9_gram389_checked : box27031_9_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram377_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram389_run box27031_9_gram389_left_eq box27031_9_gram389_right_eq box27031_9_gram390_checked box27031_9_gram393_checked

def box27031_9_gram377 : Tree 12 := .split 5 0xa120213073a032a0a430 4 7 (-161441033371360) box27031_9_gram378 box27031_9_gram389
private theorem box27031_9_gram377_checked : box27031_9_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram359_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram377_run box27031_9_gram377_left_eq box27031_9_gram377_right_eq box27031_9_gram378_checked box27031_9_gram389_checked

def box27031_9_gram359 : Tree 12 := .split 3 0x907242707340 0 10 (27491077719765) box27031_9_gram360 box27031_9_gram377
private theorem box27031_9_gram359_checked : box27031_9_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram358_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram359_run box27031_9_gram359_left_eq box27031_9_gram359_right_eq box27031_9_gram360_checked box27031_9_gram377_checked

private theorem box27031_9_gram398_run : box27031_9_gram358_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram358_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram358_right

private def box27031_9_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram358_right 0 0 0 10 (27491077719765) false).map Grid.toRows)
private def box27031_9_gram398_left : Option (Grid 12) := box27031_9_gram398_leftRows.map Grid.ofRows
private theorem box27031_9_gram398_left_eq : splitChild? row27031Orientation.signs box27031_9_gram358_right 0 0 0 10 (27491077719765) false = box27031_9_gram398_left := by decide +kernel

private def box27031_9_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram358_right 0 0 0 10 (27491077719765) true).map Grid.toRows)
private def box27031_9_gram398_right : Option (Grid 12) := box27031_9_gram398_rightRows.map Grid.ofRows
private theorem box27031_9_gram398_right_eq : splitChild? row27031Orientation.signs box27031_9_gram358_right 0 0 0 10 (27491077719765) true = box27031_9_gram398_right := by decide +kernel

private def box27031_9_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram398_left.bind (run row27031Orientation.signs 2 0x70a2a430))).map Grid.toRows)
private def box27031_9_gram399_run0 : Option (Grid 12) := box27031_9_gram399_run0Rows.map Grid.ofRows
private theorem box27031_9_gram399_run0_eq : (box27031_9_gram398_left.bind (run row27031Orientation.signs 2 0x70a2a430)) = box27031_9_gram399_run0 := by decide +kernel

private theorem box27031_9_gram399_run : box27031_9_gram398_left.bind (run row27031Orientation.signs 2 0x70a2a430) = box27031_9_gram399_run0 :=
  box27031_9_gram399_run0_eq

private def box27031_9_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram399_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram399_left : Option (Grid 12) := box27031_9_gram399_leftRows.map Grid.ofRows
private theorem box27031_9_gram399_left_eq : splitChild? row27031Orientation.signs box27031_9_gram399_run0 0 0 4 7 (-161441033371360) false = box27031_9_gram399_left := by decide +kernel

private def box27031_9_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram399_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram399_right : Option (Grid 12) := box27031_9_gram399_rightRows.map Grid.ofRows
private theorem box27031_9_gram399_right_eq : splitChild? row27031Orientation.signs box27031_9_gram399_run0 0 0 4 7 (-161441033371360) true = box27031_9_gram399_right := by decide +kernel

private def box27031_9_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram399_left.bind (run row27031Orientation.signs 3 0x42a7a4977194))).map Grid.toRows)
private def box27031_9_gram400_run0 : Option (Grid 12) := box27031_9_gram400_run0Rows.map Grid.ofRows
private theorem box27031_9_gram400_run0_eq : (box27031_9_gram399_left.bind (run row27031Orientation.signs 3 0x42a7a4977194)) = box27031_9_gram400_run0 := by decide +kernel

private theorem box27031_9_gram400_run : box27031_9_gram399_left.bind (run row27031Orientation.signs 3 0x42a7a4977194) = box27031_9_gram400_run0 :=
  box27031_9_gram400_run0_eq

private def box27031_9_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram400_run0 0 0 0 7 (122496047289278) false).map Grid.toRows)
private def box27031_9_gram400_left : Option (Grid 12) := box27031_9_gram400_leftRows.map Grid.ofRows
private theorem box27031_9_gram400_left_eq : splitChild? row27031Orientation.signs box27031_9_gram400_run0 0 0 0 7 (122496047289278) false = box27031_9_gram400_left := by decide +kernel

private def box27031_9_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram400_run0 0 0 0 7 (122496047289278) true).map Grid.toRows)
private def box27031_9_gram400_right : Option (Grid 12) := box27031_9_gram400_rightRows.map Grid.ofRows
private theorem box27031_9_gram400_right_eq : splitChild? row27031Orientation.signs box27031_9_gram400_run0 0 0 0 7 (122496047289278) true = box27031_9_gram400_right := by decide +kernel

private def box27031_9_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram400_left.bind (run row27031Orientation.signs 3 0x917490727140))).map Grid.toRows)
private def box27031_9_gram401_run0 : Option (Grid 12) := box27031_9_gram401_run0Rows.map Grid.ofRows
private theorem box27031_9_gram401_run0_eq : (box27031_9_gram400_left.bind (run row27031Orientation.signs 3 0x917490727140)) = box27031_9_gram401_run0 := by decide +kernel

private theorem box27031_9_gram401_run : box27031_9_gram400_left.bind (run row27031Orientation.signs 3 0x917490727140) = box27031_9_gram401_run0 :=
  box27031_9_gram401_run0_eq

private def box27031_9_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram401_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram401_left : Option (Grid 12) := box27031_9_gram401_leftRows.map Grid.ofRows
private theorem box27031_9_gram401_left_eq : splitChild? row27031Orientation.signs box27031_9_gram401_run0 0 0 0 10 (3993745727004) false = box27031_9_gram401_left := by decide +kernel

private def box27031_9_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram401_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram401_right : Option (Grid 12) := box27031_9_gram401_rightRows.map Grid.ofRows
private theorem box27031_9_gram401_right_eq : splitChild? row27031Orientation.signs box27031_9_gram401_run0 0 0 0 10 (3993745727004) true = box27031_9_gram401_right := by decide +kernel

private def box27031_9_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram401_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_9_gram402_run0 : Option (Grid 12) := box27031_9_gram402_run0Rows.map Grid.ofRows
private theorem box27031_9_gram402_run0_eq : (box27031_9_gram401_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_9_gram402_run0 := by decide +kernel

private theorem box27031_9_gram402_run : box27031_9_gram401_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_9_gram402_run0 :=
  box27031_9_gram402_run0_eq

private def box27031_9_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram402_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram402_left : Option (Grid 12) := box27031_9_gram402_leftRows.map Grid.ofRows
private theorem box27031_9_gram402_left_eq : splitChild? row27031Orientation.signs box27031_9_gram402_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram402_left := by decide +kernel

private def box27031_9_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram402_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram402_right : Option (Grid 12) := box27031_9_gram402_rightRows.map Grid.ofRows
private theorem box27031_9_gram402_right_eq : splitChild? row27031Orientation.signs box27031_9_gram402_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram402_right := by decide +kernel

private def box27031_9_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram402_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470))).map Grid.toRows)
private def box27031_9_gram403_run0 : Option (Grid 12) := box27031_9_gram403_run0Rows.map Grid.ofRows
private theorem box27031_9_gram403_run0_eq : (box27031_9_gram402_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470)) = box27031_9_gram403_run0 := by decide +kernel

private theorem box27031_9_gram403_run : box27031_9_gram402_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470) = box27031_9_gram403_run0 :=
  box27031_9_gram403_run0_eq

def box27031_9_gram403 : Tree 12 := .close 7 0xa094a974907292a7a497a974a470
private theorem box27031_9_gram403_checked : box27031_9_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram402_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram403_run (by decide +kernel)

private def box27031_9_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram402_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140))).map Grid.toRows)
private def box27031_9_gram404_run0 : Option (Grid 12) := box27031_9_gram404_run0Rows.map Grid.ofRows
private theorem box27031_9_gram404_run0_eq : (box27031_9_gram402_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140)) = box27031_9_gram404_run0 := by decide +kernel

private theorem box27031_9_gram404_run : box27031_9_gram402_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140) = box27031_9_gram404_run0 :=
  box27031_9_gram404_run0_eq

def box27031_9_gram404 : Tree 12 := .close 7 0x907292a090a4a9749071a4707140
private theorem box27031_9_gram404_checked : box27031_9_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram402_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram404_run (by decide +kernel)

def box27031_9_gram402 : Tree 12 := .split 1 0xa270 4 7 (-184461637789601) box27031_9_gram403 box27031_9_gram404
private theorem box27031_9_gram402_checked : box27031_9_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram401_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram402_run box27031_9_gram402_left_eq box27031_9_gram402_right_eq box27031_9_gram403_checked box27031_9_gram404_checked

private def box27031_9_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram401_right.bind (run row27031Orientation.signs 3 0x90a7a270a430))).map Grid.toRows)
private def box27031_9_gram405_run0 : Option (Grid 12) := box27031_9_gram405_run0Rows.map Grid.ofRows
private theorem box27031_9_gram405_run0_eq : (box27031_9_gram401_right.bind (run row27031Orientation.signs 3 0x90a7a270a430)) = box27031_9_gram405_run0 := by decide +kernel

private theorem box27031_9_gram405_run : box27031_9_gram401_right.bind (run row27031Orientation.signs 3 0x90a7a270a430) = box27031_9_gram405_run0 :=
  box27031_9_gram405_run0_eq

private def box27031_9_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram405_run0 0 0 4 7 (-184461637789601) false).map Grid.toRows)
private def box27031_9_gram405_left : Option (Grid 12) := box27031_9_gram405_leftRows.map Grid.ofRows
private theorem box27031_9_gram405_left_eq : splitChild? row27031Orientation.signs box27031_9_gram405_run0 0 0 4 7 (-184461637789601) false = box27031_9_gram405_left := by decide +kernel

private def box27031_9_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram405_run0 0 0 4 7 (-184461637789601) true).map Grid.toRows)
private def box27031_9_gram405_right : Option (Grid 12) := box27031_9_gram405_rightRows.map Grid.ofRows
private theorem box27031_9_gram405_right_eq : splitChild? row27031Orientation.signs box27031_9_gram405_run0 0 0 4 7 (-184461637789601) true = box27031_9_gram405_right := by decide +kernel

private def box27031_9_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram405_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_9_gram406_run0 : Option (Grid 12) := box27031_9_gram406_run0Rows.map Grid.ofRows
private theorem box27031_9_gram406_run0_eq : (box27031_9_gram405_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_9_gram406_run0 := by decide +kernel

private theorem box27031_9_gram406_run : box27031_9_gram405_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_9_gram406_run0 :=
  box27031_9_gram406_run0_eq

def box27031_9_gram406 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_9_gram406_checked : box27031_9_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram405_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram406_run (by decide +kernel)

private def box27031_9_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram405_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_9_gram407_run0 : Option (Grid 12) := box27031_9_gram407_run0Rows.map Grid.ofRows
private theorem box27031_9_gram407_run0_eq : (box27031_9_gram405_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_9_gram407_run0 := by decide +kernel

private theorem box27031_9_gram407_run : box27031_9_gram405_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_9_gram407_run0 :=
  box27031_9_gram407_run0_eq

def box27031_9_gram407 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_9_gram407_checked : box27031_9_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram405_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram407_run (by decide +kernel)

def box27031_9_gram405 : Tree 12 := .split 3 0x90a7a270a430 4 7 (-184461637789601) box27031_9_gram406 box27031_9_gram407
private theorem box27031_9_gram405_checked : box27031_9_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram401_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram405_run box27031_9_gram405_left_eq box27031_9_gram405_right_eq box27031_9_gram406_checked box27031_9_gram407_checked

def box27031_9_gram401 : Tree 12 := .split 3 0x917490727140 0 10 (3993745727004) box27031_9_gram402 box27031_9_gram405
private theorem box27031_9_gram401_checked : box27031_9_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram400_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram401_run box27031_9_gram401_left_eq box27031_9_gram401_right_eq box27031_9_gram402_checked box27031_9_gram405_checked

private def box27031_9_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram400_right.bind (run row27031Orientation.signs 7 0x907290a7a97470a2a470a2707340))).map Grid.toRows)
private def box27031_9_gram408_run0 : Option (Grid 12) := box27031_9_gram408_run0Rows.map Grid.ofRows
private theorem box27031_9_gram408_run0_eq : (box27031_9_gram400_right.bind (run row27031Orientation.signs 7 0x907290a7a97470a2a470a2707340)) = box27031_9_gram408_run0 := by decide +kernel

private theorem box27031_9_gram408_run : box27031_9_gram400_right.bind (run row27031Orientation.signs 7 0x907290a7a97470a2a470a2707340) = box27031_9_gram408_run0 :=
  box27031_9_gram408_run0_eq

private def box27031_9_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram408_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram408_left : Option (Grid 12) := box27031_9_gram408_leftRows.map Grid.ofRows
private theorem box27031_9_gram408_left_eq : splitChild? row27031Orientation.signs box27031_9_gram408_run0 0 0 0 10 (3993745727004) false = box27031_9_gram408_left := by decide +kernel

private def box27031_9_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram408_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram408_right : Option (Grid 12) := box27031_9_gram408_rightRows.map Grid.ofRows
private theorem box27031_9_gram408_right_eq : splitChild? row27031Orientation.signs box27031_9_gram408_run0 0 0 0 10 (3993745727004) true = box27031_9_gram408_right := by decide +kernel

private def box27031_9_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram408_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a4a97442a0a270a430))).map Grid.toRows)
private def box27031_9_gram409_run0 : Option (Grid 12) := box27031_9_gram409_run0Rows.map Grid.ofRows
private theorem box27031_9_gram409_run0_eq : (box27031_9_gram408_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a4a97442a0a270a430)) = box27031_9_gram409_run0 := by decide +kernel

private theorem box27031_9_gram409_run : box27031_9_gram408_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a4a97442a0a270a430) = box27031_9_gram409_run0 :=
  box27031_9_gram409_run0_eq

def box27031_9_gram409 : Tree 12 := .close 9 0xa0949072a970924090a4a97442a0a270a430
private theorem box27031_9_gram409_checked : box27031_9_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram408_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram409_run (by decide +kernel)

private def box27031_9_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram408_right.bind (run row27031Orientation.signs 25 0xa93293a032a0a290a970a27092703270a34073409240a92092a790a4a974a27370a274a073a042a032a0a470a270a340a430))).map Grid.toRows)
private def box27031_9_gram410_run0 : Option (Grid 12) := box27031_9_gram410_run0Rows.map Grid.ofRows
private theorem box27031_9_gram410_run0_eq : (box27031_9_gram408_right.bind (run row27031Orientation.signs 25 0xa93293a032a0a290a970a27092703270a34073409240a92092a790a4a974a27370a274a073a042a032a0a470a270a340a430)) = box27031_9_gram410_run0 := by decide +kernel

private theorem box27031_9_gram410_run : box27031_9_gram408_right.bind (run row27031Orientation.signs 25 0xa93293a032a0a290a970a27092703270a34073409240a92092a790a4a974a27370a274a073a042a032a0a470a270a340a430) = box27031_9_gram410_run0 :=
  box27031_9_gram410_run0_eq

def box27031_9_gram410 : Tree 12 := .close 25 0xa93293a032a0a290a970a27092703270a34073409240a92092a790a4a974a27370a274a073a042a032a0a470a270a340a430
private theorem box27031_9_gram410_checked : box27031_9_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram408_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram410_run (by decide +kernel)

def box27031_9_gram408 : Tree 12 := .split 7 0x907290a7a97470a2a470a2707340 0 10 (3993745727004) box27031_9_gram409 box27031_9_gram410
private theorem box27031_9_gram408_checked : box27031_9_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram400_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram408_run box27031_9_gram408_left_eq box27031_9_gram408_right_eq box27031_9_gram409_checked box27031_9_gram410_checked

def box27031_9_gram400 : Tree 12 := .split 3 0x42a7a4977194 0 7 (122496047289278) box27031_9_gram401 box27031_9_gram408
private theorem box27031_9_gram400_checked : box27031_9_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram399_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram400_run box27031_9_gram400_left_eq box27031_9_gram400_right_eq box27031_9_gram401_checked box27031_9_gram408_checked

private theorem box27031_9_gram411_run : box27031_9_gram399_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram399_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram399_right

private def box27031_9_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram399_right 0 0 0 7 (122496047289278) false).map Grid.toRows)
private def box27031_9_gram411_left : Option (Grid 12) := box27031_9_gram411_leftRows.map Grid.ofRows
private theorem box27031_9_gram411_left_eq : splitChild? row27031Orientation.signs box27031_9_gram399_right 0 0 0 7 (122496047289278) false = box27031_9_gram411_left := by decide +kernel

private def box27031_9_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram399_right 0 0 0 7 (122496047289278) true).map Grid.toRows)
private def box27031_9_gram411_right : Option (Grid 12) := box27031_9_gram411_rightRows.map Grid.ofRows
private theorem box27031_9_gram411_right_eq : splitChild? row27031Orientation.signs box27031_9_gram399_right 0 0 0 7 (122496047289278) true = box27031_9_gram411_right := by decide +kernel

private def box27031_9_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram411_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_9_gram412_run0 : Option (Grid 12) := box27031_9_gram412_run0Rows.map Grid.ofRows
private theorem box27031_9_gram412_run0_eq : (box27031_9_gram411_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_9_gram412_run0 := by decide +kernel

private theorem box27031_9_gram412_run : box27031_9_gram411_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_9_gram412_run0 :=
  box27031_9_gram412_run0_eq

private def box27031_9_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram412_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram412_left : Option (Grid 12) := box27031_9_gram412_leftRows.map Grid.ofRows
private theorem box27031_9_gram412_left_eq : splitChild? row27031Orientation.signs box27031_9_gram412_run0 0 0 0 10 (3993745727004) false = box27031_9_gram412_left := by decide +kernel

private def box27031_9_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram412_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram412_right : Option (Grid 12) := box27031_9_gram412_rightRows.map Grid.ofRows
private theorem box27031_9_gram412_right_eq : splitChild? row27031Orientation.signs box27031_9_gram412_run0 0 0 0 10 (3993745727004) true = box27031_9_gram412_right := by decide +kernel

private def box27031_9_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram412_left.bind (run row27031Orientation.signs 11 0x91747140713021a07340a140214073a042a0a470a270))).map Grid.toRows)
private def box27031_9_gram413_run0 : Option (Grid 12) := box27031_9_gram413_run0Rows.map Grid.ofRows
private theorem box27031_9_gram413_run0_eq : (box27031_9_gram412_left.bind (run row27031Orientation.signs 11 0x91747140713021a07340a140214073a042a0a470a270)) = box27031_9_gram413_run0 := by decide +kernel

private theorem box27031_9_gram413_run : box27031_9_gram412_left.bind (run row27031Orientation.signs 11 0x91747140713021a07340a140214073a042a0a470a270) = box27031_9_gram413_run0 :=
  box27031_9_gram413_run0_eq

private def box27031_9_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram413_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram413_left : Option (Grid 12) := box27031_9_gram413_leftRows.map Grid.ofRows
private theorem box27031_9_gram413_left_eq : splitChild? row27031Orientation.signs box27031_9_gram413_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram413_left := by decide +kernel

private def box27031_9_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram413_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram413_right : Option (Grid 12) := box27031_9_gram413_rightRows.map Grid.ofRows
private theorem box27031_9_gram413_right_eq : splitChild? row27031Orientation.signs box27031_9_gram413_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram413_right := by decide +kernel

private def box27031_9_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram413_left.bind (run row27031Orientation.signs 14 0x947292a042a0a970a497429790a4a974907292a1a9719071a4707140))).map Grid.toRows)
private def box27031_9_gram414_run0 : Option (Grid 12) := box27031_9_gram414_run0Rows.map Grid.ofRows
private theorem box27031_9_gram414_run0_eq : (box27031_9_gram413_left.bind (run row27031Orientation.signs 14 0x947292a042a0a970a497429790a4a974907292a1a9719071a4707140)) = box27031_9_gram414_run0 := by decide +kernel

private theorem box27031_9_gram414_run : box27031_9_gram413_left.bind (run row27031Orientation.signs 14 0x947292a042a0a970a497429790a4a974907292a1a9719071a4707140) = box27031_9_gram414_run0 :=
  box27031_9_gram414_run0_eq

def box27031_9_gram414 : Tree 12 := .close 14 0x947292a042a0a970a497429790a4a974907292a1a9719071a4707140
private theorem box27031_9_gram414_checked : box27031_9_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram413_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram414_run (by decide +kernel)

private def box27031_9_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram413_right.bind (run row27031Orientation.signs 11 0xa970a92092a790a4a974907292a1a9719071a4707140))).map Grid.toRows)
private def box27031_9_gram415_run0 : Option (Grid 12) := box27031_9_gram415_run0Rows.map Grid.ofRows
private theorem box27031_9_gram415_run0_eq : (box27031_9_gram413_right.bind (run row27031Orientation.signs 11 0xa970a92092a790a4a974907292a1a9719071a4707140)) = box27031_9_gram415_run0 := by decide +kernel

private theorem box27031_9_gram415_run : box27031_9_gram413_right.bind (run row27031Orientation.signs 11 0xa970a92092a790a4a974907292a1a9719071a4707140) = box27031_9_gram415_run0 :=
  box27031_9_gram415_run0_eq

def box27031_9_gram415 : Tree 12 := .close 11 0xa970a92092a790a4a974907292a1a9719071a4707140
private theorem box27031_9_gram415_checked : box27031_9_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram413_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram415_run (by decide +kernel)

def box27031_9_gram413 : Tree 12 := .split 11 0x91747140713021a07340a140214073a042a0a470a270 4 7 (-138420428953119) box27031_9_gram414 box27031_9_gram415
private theorem box27031_9_gram413_checked : box27031_9_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram412_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram413_run box27031_9_gram413_left_eq box27031_9_gram413_right_eq box27031_9_gram414_checked box27031_9_gram415_checked

private def box27031_9_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram412_right.bind (run row27031Orientation.signs 4 0x9174713073a0a270))).map Grid.toRows)
private def box27031_9_gram416_run0 : Option (Grid 12) := box27031_9_gram416_run0Rows.map Grid.ofRows
private theorem box27031_9_gram416_run0_eq : (box27031_9_gram412_right.bind (run row27031Orientation.signs 4 0x9174713073a0a270)) = box27031_9_gram416_run0 := by decide +kernel

private theorem box27031_9_gram416_run : box27031_9_gram412_right.bind (run row27031Orientation.signs 4 0x9174713073a0a270) = box27031_9_gram416_run0 :=
  box27031_9_gram416_run0_eq

private def box27031_9_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram416_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram416_left : Option (Grid 12) := box27031_9_gram416_leftRows.map Grid.ofRows
private theorem box27031_9_gram416_left_eq : splitChild? row27031Orientation.signs box27031_9_gram416_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram416_left := by decide +kernel

private def box27031_9_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram416_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram416_right : Option (Grid 12) := box27031_9_gram416_rightRows.map Grid.ofRows
private theorem box27031_9_gram416_right_eq : splitChild? row27031Orientation.signs box27031_9_gram416_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram416_right := by decide +kernel

private def box27031_9_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram416_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_9_gram417_run0 : Option (Grid 12) := box27031_9_gram417_run0Rows.map Grid.ofRows
private theorem box27031_9_gram417_run0_eq : (box27031_9_gram416_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_9_gram417_run0 := by decide +kernel

private theorem box27031_9_gram417_run : box27031_9_gram416_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_9_gram417_run0 :=
  box27031_9_gram417_run0_eq

def box27031_9_gram417 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_9_gram417_checked : box27031_9_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram416_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram417_run (by decide +kernel)

private def box27031_9_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram416_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_9_gram418_run0 : Option (Grid 12) := box27031_9_gram418_run0Rows.map Grid.ofRows
private theorem box27031_9_gram418_run0_eq : (box27031_9_gram416_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_9_gram418_run0 := by decide +kernel

private theorem box27031_9_gram418_run : box27031_9_gram416_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_9_gram418_run0 :=
  box27031_9_gram418_run0_eq

def box27031_9_gram418 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_9_gram418_checked : box27031_9_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram416_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram418_run (by decide +kernel)

def box27031_9_gram416 : Tree 12 := .split 4 0x9174713073a0a270 4 7 (-138420428953119) box27031_9_gram417 box27031_9_gram418
private theorem box27031_9_gram416_checked : box27031_9_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram412_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram416_run box27031_9_gram416_left_eq box27031_9_gram416_right_eq box27031_9_gram417_checked box27031_9_gram418_checked

def box27031_9_gram412 : Tree 12 := .split 1 0x7340 0 10 (3993745727004) box27031_9_gram413 box27031_9_gram416
private theorem box27031_9_gram412_checked : box27031_9_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram411_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram412_run box27031_9_gram412_left_eq box27031_9_gram412_right_eq box27031_9_gram413_checked box27031_9_gram416_checked

private def box27031_9_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram411_right.bind (run row27031Orientation.signs 5 0x7130734070a273a0a270))).map Grid.toRows)
private def box27031_9_gram419_run0 : Option (Grid 12) := box27031_9_gram419_run0Rows.map Grid.ofRows
private theorem box27031_9_gram419_run0_eq : (box27031_9_gram411_right.bind (run row27031Orientation.signs 5 0x7130734070a273a0a270)) = box27031_9_gram419_run0 := by decide +kernel

private theorem box27031_9_gram419_run : box27031_9_gram411_right.bind (run row27031Orientation.signs 5 0x7130734070a273a0a270) = box27031_9_gram419_run0 :=
  box27031_9_gram419_run0_eq

private def box27031_9_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram419_run0 0 0 0 10 (3993745727004) false).map Grid.toRows)
private def box27031_9_gram419_left : Option (Grid 12) := box27031_9_gram419_leftRows.map Grid.ofRows
private theorem box27031_9_gram419_left_eq : splitChild? row27031Orientation.signs box27031_9_gram419_run0 0 0 0 10 (3993745727004) false = box27031_9_gram419_left := by decide +kernel

private def box27031_9_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram419_run0 0 0 0 10 (3993745727004) true).map Grid.toRows)
private def box27031_9_gram419_right : Option (Grid 12) := box27031_9_gram419_rightRows.map Grid.ofRows
private theorem box27031_9_gram419_right_eq : splitChild? row27031Orientation.signs box27031_9_gram419_run0 0 0 0 10 (3993745727004) true = box27031_9_gram419_right := by decide +kernel

private def box27031_9_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram419_left.bind (run row27031Orientation.signs 4 0x91749072a270a430))).map Grid.toRows)
private def box27031_9_gram420_run0 : Option (Grid 12) := box27031_9_gram420_run0Rows.map Grid.ofRows
private theorem box27031_9_gram420_run0_eq : (box27031_9_gram419_left.bind (run row27031Orientation.signs 4 0x91749072a270a430)) = box27031_9_gram420_run0 := by decide +kernel

private theorem box27031_9_gram420_run : box27031_9_gram419_left.bind (run row27031Orientation.signs 4 0x91749072a270a430) = box27031_9_gram420_run0 :=
  box27031_9_gram420_run0_eq

private def box27031_9_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram420_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram420_left : Option (Grid 12) := box27031_9_gram420_leftRows.map Grid.ofRows
private theorem box27031_9_gram420_left_eq : splitChild? row27031Orientation.signs box27031_9_gram420_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram420_left := by decide +kernel

private def box27031_9_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram420_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram420_right : Option (Grid 12) := box27031_9_gram420_rightRows.map Grid.ofRows
private theorem box27031_9_gram420_right_eq : splitChild? row27031Orientation.signs box27031_9_gram420_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram420_right := by decide +kernel

private def box27031_9_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram420_left.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_9_gram421_run0 : Option (Grid 12) := box27031_9_gram421_run0Rows.map Grid.ofRows
private theorem box27031_9_gram421_run0_eq : (box27031_9_gram420_left.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140)) = box27031_9_gram421_run0 := by decide +kernel

private theorem box27031_9_gram421_run : box27031_9_gram420_left.bind (run row27031Orientation.signs 9 0x9074907292a092a790a4a9749071a4707140) = box27031_9_gram421_run0 :=
  box27031_9_gram421_run0_eq

def box27031_9_gram421 : Tree 12 := .close 9 0x9074907292a092a790a4a9749071a4707140
private theorem box27031_9_gram421_checked : box27031_9_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram420_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram421_run (by decide +kernel)

private def box27031_9_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram420_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470))).map Grid.toRows)
private def box27031_9_gram422_run0 : Option (Grid 12) := box27031_9_gram422_run0Rows.map Grid.ofRows
private theorem box27031_9_gram422_run0_eq : (box27031_9_gram420_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470)) = box27031_9_gram422_run0 := by decide +kernel

private theorem box27031_9_gram422_run : box27031_9_gram420_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470) = box27031_9_gram422_run0 :=
  box27031_9_gram422_run0_eq

def box27031_9_gram422 : Tree 12 := .close 5 0x429792a7a97442a0a470
private theorem box27031_9_gram422_checked : box27031_9_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram422_run (by decide +kernel)

def box27031_9_gram420 : Tree 12 := .split 4 0x91749072a270a430 4 7 (-138420428953119) box27031_9_gram421 box27031_9_gram422
private theorem box27031_9_gram420_checked : box27031_9_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram419_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram420_run box27031_9_gram420_left_eq box27031_9_gram420_right_eq box27031_9_gram421_checked box27031_9_gram422_checked

private def box27031_9_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram419_right.bind (run row27031Orientation.signs 10 0x7420429742a092a7a270a97470a2a470a270a430))).map Grid.toRows)
private def box27031_9_gram423_run0 : Option (Grid 12) := box27031_9_gram423_run0Rows.map Grid.ofRows
private theorem box27031_9_gram423_run0_eq : (box27031_9_gram419_right.bind (run row27031Orientation.signs 10 0x7420429742a092a7a270a97470a2a470a270a430)) = box27031_9_gram423_run0 := by decide +kernel

private theorem box27031_9_gram423_run : box27031_9_gram419_right.bind (run row27031Orientation.signs 10 0x7420429742a092a7a270a97470a2a470a270a430) = box27031_9_gram423_run0 :=
  box27031_9_gram423_run0_eq

def box27031_9_gram423 : Tree 12 := .close 10 0x7420429742a092a7a270a97470a2a470a270a430
private theorem box27031_9_gram423_checked : box27031_9_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram419_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram423_run (by decide +kernel)

def box27031_9_gram419 : Tree 12 := .split 5 0x7130734070a273a0a270 0 10 (3993745727004) box27031_9_gram420 box27031_9_gram423
private theorem box27031_9_gram419_checked : box27031_9_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram411_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram419_run box27031_9_gram419_left_eq box27031_9_gram419_right_eq box27031_9_gram420_checked box27031_9_gram423_checked

def box27031_9_gram411 : Tree 12 := .split 0 0x0 0 7 (122496047289278) box27031_9_gram412 box27031_9_gram419
private theorem box27031_9_gram411_checked : box27031_9_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram399_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram411_run box27031_9_gram411_left_eq box27031_9_gram411_right_eq box27031_9_gram412_checked box27031_9_gram419_checked

def box27031_9_gram399 : Tree 12 := .split 2 0x70a2a430 4 7 (-161441033371360) box27031_9_gram400 box27031_9_gram411
private theorem box27031_9_gram399_checked : box27031_9_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram398_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram399_run box27031_9_gram399_left_eq box27031_9_gram399_right_eq box27031_9_gram400_checked box27031_9_gram411_checked

private def box27031_9_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram398_right.bind (run row27031Orientation.signs 7 0x70a2a270a340a47070a273a0a430))).map Grid.toRows)
private def box27031_9_gram424_run0 : Option (Grid 12) := box27031_9_gram424_run0Rows.map Grid.ofRows
private theorem box27031_9_gram424_run0_eq : (box27031_9_gram398_right.bind (run row27031Orientation.signs 7 0x70a2a270a340a47070a273a0a430)) = box27031_9_gram424_run0 := by decide +kernel

private theorem box27031_9_gram424_run : box27031_9_gram398_right.bind (run row27031Orientation.signs 7 0x70a2a270a340a47070a273a0a430) = box27031_9_gram424_run0 :=
  box27031_9_gram424_run0_eq

private def box27031_9_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram424_run0 0 0 4 7 (-161441033371360) false).map Grid.toRows)
private def box27031_9_gram424_left : Option (Grid 12) := box27031_9_gram424_leftRows.map Grid.ofRows
private theorem box27031_9_gram424_left_eq : splitChild? row27031Orientation.signs box27031_9_gram424_run0 0 0 4 7 (-161441033371360) false = box27031_9_gram424_left := by decide +kernel

private def box27031_9_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram424_run0 0 0 4 7 (-161441033371360) true).map Grid.toRows)
private def box27031_9_gram424_right : Option (Grid 12) := box27031_9_gram424_rightRows.map Grid.ofRows
private theorem box27031_9_gram424_right_eq : splitChild? row27031Orientation.signs box27031_9_gram424_run0 0 0 4 7 (-161441033371360) true = box27031_9_gram424_right := by decide +kernel

private def box27031_9_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram424_left.bind (run row27031Orientation.signs 11 0xa497a94090a4907292a790a7a974a273a47032707340))).map Grid.toRows)
private def box27031_9_gram425_run0 : Option (Grid 12) := box27031_9_gram425_run0Rows.map Grid.ofRows
private theorem box27031_9_gram425_run0_eq : (box27031_9_gram424_left.bind (run row27031Orientation.signs 11 0xa497a94090a4907292a790a7a974a273a47032707340)) = box27031_9_gram425_run0 := by decide +kernel

private theorem box27031_9_gram425_run : box27031_9_gram424_left.bind (run row27031Orientation.signs 11 0xa497a94090a4907292a790a7a974a273a47032707340) = box27031_9_gram425_run0 :=
  box27031_9_gram425_run0_eq

def box27031_9_gram425 : Tree 12 := .close 11 0xa497a94090a4907292a790a7a974a273a47032707340
private theorem box27031_9_gram425_checked : box27031_9_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram424_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram425_run (by decide +kernel)

private theorem box27031_9_gram426_run : box27031_9_gram424_right.bind (run row27031Orientation.signs 0 0x0) = box27031_9_gram424_right :=
  run_from_zero row27031Orientation.signs 0 box27031_9_gram424_right

private def box27031_9_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram424_right 0 0 0 10 (50988409712526) false).map Grid.toRows)
private def box27031_9_gram426_left : Option (Grid 12) := box27031_9_gram426_leftRows.map Grid.ofRows
private theorem box27031_9_gram426_left_eq : splitChild? row27031Orientation.signs box27031_9_gram424_right 0 0 0 10 (50988409712526) false = box27031_9_gram426_left := by decide +kernel

private def box27031_9_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram424_right 0 0 0 10 (50988409712526) true).map Grid.toRows)
private def box27031_9_gram426_right : Option (Grid 12) := box27031_9_gram426_rightRows.map Grid.ofRows
private theorem box27031_9_gram426_right_eq : splitChild? row27031Orientation.signs box27031_9_gram424_right 0 0 0 10 (50988409712526) true = box27031_9_gram426_right := by decide +kernel

private def box27031_9_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram426_left.bind (run row27031Orientation.signs 11 0x90a7a97470a24231427021303270734032a0a270a430))).map Grid.toRows)
private def box27031_9_gram427_run0 : Option (Grid 12) := box27031_9_gram427_run0Rows.map Grid.ofRows
private theorem box27031_9_gram427_run0_eq : (box27031_9_gram426_left.bind (run row27031Orientation.signs 11 0x90a7a97470a24231427021303270734032a0a270a430)) = box27031_9_gram427_run0 := by decide +kernel

private theorem box27031_9_gram427_run : box27031_9_gram426_left.bind (run row27031Orientation.signs 11 0x90a7a97470a24231427021303270734032a0a270a430) = box27031_9_gram427_run0 :=
  box27031_9_gram427_run0_eq

private def box27031_9_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram427_run0 0 0 4 7 (-138420428953119) false).map Grid.toRows)
private def box27031_9_gram427_left : Option (Grid 12) := box27031_9_gram427_leftRows.map Grid.ofRows
private theorem box27031_9_gram427_left_eq : splitChild? row27031Orientation.signs box27031_9_gram427_run0 0 0 4 7 (-138420428953119) false = box27031_9_gram427_left := by decide +kernel

private def box27031_9_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_9_gram427_run0 0 0 4 7 (-138420428953119) true).map Grid.toRows)
private def box27031_9_gram427_right : Option (Grid 12) := box27031_9_gram427_rightRows.map Grid.ofRows
private theorem box27031_9_gram427_right_eq : splitChild? row27031Orientation.signs box27031_9_gram427_run0 0 0 4 7 (-138420428953119) true = box27031_9_gram427_right := by decide +kernel

private def box27031_9_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram427_left.bind (run row27031Orientation.signs 6 0x9072924090a4a974a4704270))).map Grid.toRows)
private def box27031_9_gram428_run0 : Option (Grid 12) := box27031_9_gram428_run0Rows.map Grid.ofRows
private theorem box27031_9_gram428_run0_eq : (box27031_9_gram427_left.bind (run row27031Orientation.signs 6 0x9072924090a4a974a4704270)) = box27031_9_gram428_run0 := by decide +kernel

private theorem box27031_9_gram428_run : box27031_9_gram427_left.bind (run row27031Orientation.signs 6 0x9072924090a4a974a4704270) = box27031_9_gram428_run0 :=
  box27031_9_gram428_run0_eq

def box27031_9_gram428 : Tree 12 := .close 6 0x9072924090a4a974a4704270
private theorem box27031_9_gram428_checked : box27031_9_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram427_left = true :=
  Tree.checkToFrom_close_eq box27031_9_gram428_run (by decide +kernel)

private def box27031_9_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram427_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974))).map Grid.toRows)
private def box27031_9_gram429_run0 : Option (Grid 12) := box27031_9_gram429_run0Rows.map Grid.ofRows
private theorem box27031_9_gram429_run0_eq : (box27031_9_gram427_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974)) = box27031_9_gram429_run0 := by decide +kernel

private theorem box27031_9_gram429_run : box27031_9_gram427_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974) = box27031_9_gram429_run0 :=
  box27031_9_gram429_run0_eq

def box27031_9_gram429 : Tree 12 := .close 6 0x70949074907292a790a4a974
private theorem box27031_9_gram429_checked : box27031_9_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram427_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram429_run (by decide +kernel)

def box27031_9_gram427 : Tree 12 := .split 11 0x90a7a97470a24231427021303270734032a0a270a430 4 7 (-138420428953119) box27031_9_gram428 box27031_9_gram429
private theorem box27031_9_gram427_checked : box27031_9_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram426_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram427_run box27031_9_gram427_left_eq box27031_9_gram427_right_eq box27031_9_gram428_checked box27031_9_gram429_checked

private def box27031_9_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_9_gram426_right.bind (run row27031Orientation.signs 10 0xa05454a0a450541050a454a1a470a140a430a130))).map Grid.toRows)
private def box27031_9_gram430_run0 : Option (Grid 12) := box27031_9_gram430_run0Rows.map Grid.ofRows
private theorem box27031_9_gram430_run0_eq : (box27031_9_gram426_right.bind (run row27031Orientation.signs 10 0xa05454a0a450541050a454a1a470a140a430a130)) = box27031_9_gram430_run0 := by decide +kernel

private theorem box27031_9_gram430_run : box27031_9_gram426_right.bind (run row27031Orientation.signs 10 0xa05454a0a450541050a454a1a470a140a430a130) = box27031_9_gram430_run0 :=
  box27031_9_gram430_run0_eq

def box27031_9_gram430 : Tree 12 := .close 10 0xa05454a0a450541050a454a1a470a140a430a130
private theorem box27031_9_gram430_checked : box27031_9_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram426_right = true :=
  Tree.checkToFrom_close_eq box27031_9_gram430_run (by decide +kernel)

def box27031_9_gram426 : Tree 12 := .split 0 0x0 0 10 (50988409712526) box27031_9_gram427 box27031_9_gram430
private theorem box27031_9_gram426_checked : box27031_9_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram424_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram426_run box27031_9_gram426_left_eq box27031_9_gram426_right_eq box27031_9_gram427_checked box27031_9_gram430_checked

def box27031_9_gram424 : Tree 12 := .split 7 0x70a2a270a340a47070a273a0a430 4 7 (-161441033371360) box27031_9_gram425 box27031_9_gram426
private theorem box27031_9_gram424_checked : box27031_9_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram398_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram424_run box27031_9_gram424_left_eq box27031_9_gram424_right_eq box27031_9_gram425_checked box27031_9_gram426_checked

def box27031_9_gram398 : Tree 12 := .split 0 0x0 0 10 (27491077719765) box27031_9_gram399 box27031_9_gram424
private theorem box27031_9_gram398_checked : box27031_9_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram358_right = true :=
  Tree.checkToFrom_split_eq box27031_9_gram398_run box27031_9_gram398_left_eq box27031_9_gram398_right_eq box27031_9_gram399_checked box27031_9_gram424_checked

def box27031_9_gram358 : Tree 12 := .split 1 0xa497 0 7 (89850038407935) box27031_9_gram359 box27031_9_gram398
theorem box27031_9_gram358_checked : box27031_9_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_9_gram357_left = true :=
  Tree.checkToFrom_split_eq box27031_9_gram358_run box27031_9_gram358_left_eq box27031_9_gram358_right_eq box27031_9_gram359_checked box27031_9_gram398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
