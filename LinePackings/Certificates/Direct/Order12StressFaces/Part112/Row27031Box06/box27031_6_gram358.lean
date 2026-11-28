module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box06.Bounds

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_6_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram357_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_6_gram358_run0 : Option (Grid 12) := box27031_6_gram358_run0Rows.map Grid.ofRows
private theorem box27031_6_gram358_run0_eq : (box27031_6_gram357_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_6_gram358_run0 := by decide +kernel

private theorem box27031_6_gram358_run : box27031_6_gram357_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_6_gram358_run0 :=
  box27031_6_gram358_run0_eq

private def box27031_6_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram358_run0 0 0 0 7 (87513890605758) false).map Grid.toRows)
private def box27031_6_gram358_left : Option (Grid 12) := box27031_6_gram358_leftRows.map Grid.ofRows
private theorem box27031_6_gram358_left_eq : splitChild? row27031Orientation.signs box27031_6_gram358_run0 0 0 0 7 (87513890605758) false = box27031_6_gram358_left := by decide +kernel

private def box27031_6_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram358_run0 0 0 0 7 (87513890605758) true).map Grid.toRows)
private def box27031_6_gram358_right : Option (Grid 12) := box27031_6_gram358_rightRows.map Grid.ofRows
private theorem box27031_6_gram358_right_eq : splitChild? row27031Orientation.signs box27031_6_gram358_run0 0 0 0 7 (87513890605758) true = box27031_6_gram358_right := by decide +kernel

private def box27031_6_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram358_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_6_gram359_run0 : Option (Grid 12) := box27031_6_gram359_run0Rows.map Grid.ofRows
private theorem box27031_6_gram359_run0_eq : (box27031_6_gram358_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_6_gram359_run0 := by decide +kernel

private theorem box27031_6_gram359_run : box27031_6_gram358_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_6_gram359_run0 :=
  box27031_6_gram359_run0_eq

private def box27031_6_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram359_run0 0 0 0 10 (30132248973081) false).map Grid.toRows)
private def box27031_6_gram359_left : Option (Grid 12) := box27031_6_gram359_leftRows.map Grid.ofRows
private theorem box27031_6_gram359_left_eq : splitChild? row27031Orientation.signs box27031_6_gram359_run0 0 0 0 10 (30132248973081) false = box27031_6_gram359_left := by decide +kernel

private def box27031_6_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram359_run0 0 0 0 10 (30132248973081) true).map Grid.toRows)
private def box27031_6_gram359_right : Option (Grid 12) := box27031_6_gram359_rightRows.map Grid.ofRows
private theorem box27031_6_gram359_right_eq : splitChild? row27031Orientation.signs box27031_6_gram359_run0 0 0 0 10 (30132248973081) true = box27031_6_gram359_right := by decide +kernel

private def box27031_6_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram359_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_6_gram360_run0 : Option (Grid 12) := box27031_6_gram360_run0Rows.map Grid.ofRows
private theorem box27031_6_gram360_run0_eq : (box27031_6_gram359_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_6_gram360_run0 := by decide +kernel

private theorem box27031_6_gram360_run : box27031_6_gram359_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_6_gram360_run0 :=
  box27031_6_gram360_run0_eq

private def box27031_6_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram360_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram360_left : Option (Grid 12) := box27031_6_gram360_leftRows.map Grid.ofRows
private theorem box27031_6_gram360_left_eq : splitChild? row27031Orientation.signs box27031_6_gram360_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram360_left := by decide +kernel

private def box27031_6_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram360_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram360_right : Option (Grid 12) := box27031_6_gram360_rightRows.map Grid.ofRows
private theorem box27031_6_gram360_right_eq : splitChild? row27031Orientation.signs box27031_6_gram360_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram360_right := by decide +kernel

private def box27031_6_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram360_left.bind (run row27031Orientation.signs 2 0xa4977340))).map Grid.toRows)
private def box27031_6_gram361_run0 : Option (Grid 12) := box27031_6_gram361_run0Rows.map Grid.ofRows
private theorem box27031_6_gram361_run0_eq : (box27031_6_gram360_left.bind (run row27031Orientation.signs 2 0xa4977340)) = box27031_6_gram361_run0 := by decide +kernel

private theorem box27031_6_gram361_run : box27031_6_gram360_left.bind (run row27031Orientation.signs 2 0xa4977340) = box27031_6_gram361_run0 :=
  box27031_6_gram361_run0_eq

private def box27031_6_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram361_run0 0 0 0 7 (53788999345868) false).map Grid.toRows)
private def box27031_6_gram361_left : Option (Grid 12) := box27031_6_gram361_leftRows.map Grid.ofRows
private theorem box27031_6_gram361_left_eq : splitChild? row27031Orientation.signs box27031_6_gram361_run0 0 0 0 7 (53788999345868) false = box27031_6_gram361_left := by decide +kernel

private def box27031_6_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram361_run0 0 0 0 7 (53788999345868) true).map Grid.toRows)
private def box27031_6_gram361_right : Option (Grid 12) := box27031_6_gram361_rightRows.map Grid.ofRows
private theorem box27031_6_gram361_right_eq : splitChild? row27031Orientation.signs box27031_6_gram361_run0 0 0 0 7 (53788999345868) true = box27031_6_gram361_right := by decide +kernel

private def box27031_6_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram361_left.bind (run row27031Orientation.signs 13 0xa09790a4a974904174a0a94090a7a497917474a0a47071407130))).map Grid.toRows)
private def box27031_6_gram362_run0 : Option (Grid 12) := box27031_6_gram362_run0Rows.map Grid.ofRows
private theorem box27031_6_gram362_run0_eq : (box27031_6_gram361_left.bind (run row27031Orientation.signs 13 0xa09790a4a974904174a0a94090a7a497917474a0a47071407130)) = box27031_6_gram362_run0 := by decide +kernel

private theorem box27031_6_gram362_run : box27031_6_gram361_left.bind (run row27031Orientation.signs 13 0xa09790a4a974904174a0a94090a7a497917474a0a47071407130) = box27031_6_gram362_run0 :=
  box27031_6_gram362_run0_eq

def box27031_6_gram362 : Tree 12 := .close 13 0xa09790a4a974904174a0a94090a7a497917474a0a47071407130
private theorem box27031_6_gram362_checked : box27031_6_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram361_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram362_run (by decide +kernel)

private theorem box27031_6_gram363_run : box27031_6_gram361_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram361_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram361_right

private def box27031_6_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram361_right 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram363_left : Option (Grid 12) := box27031_6_gram363_leftRows.map Grid.ofRows
private theorem box27031_6_gram363_left_eq : splitChild? row27031Orientation.signs box27031_6_gram361_right 0 0 0 10 (6481630627068) false = box27031_6_gram363_left := by decide +kernel

private def box27031_6_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram361_right 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram363_right : Option (Grid 12) := box27031_6_gram363_rightRows.map Grid.ofRows
private theorem box27031_6_gram363_right_eq : splitChild? row27031Orientation.signs box27031_6_gram361_right 0 0 0 10 (6481630627068) true = box27031_6_gram363_right := by decide +kernel

private def box27031_6_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram363_left.bind (run row27031Orientation.signs 7 0x904191747130734073a0a470a270))).map Grid.toRows)
private def box27031_6_gram364_run0 : Option (Grid 12) := box27031_6_gram364_run0Rows.map Grid.ofRows
private theorem box27031_6_gram364_run0_eq : (box27031_6_gram363_left.bind (run row27031Orientation.signs 7 0x904191747130734073a0a470a270)) = box27031_6_gram364_run0 := by decide +kernel

private theorem box27031_6_gram364_run : box27031_6_gram363_left.bind (run row27031Orientation.signs 7 0x904191747130734073a0a470a270) = box27031_6_gram364_run0 :=
  box27031_6_gram364_run0_eq

private def box27031_6_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram364_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram364_left : Option (Grid 12) := box27031_6_gram364_leftRows.map Grid.ofRows
private theorem box27031_6_gram364_left_eq : splitChild? row27031Orientation.signs box27031_6_gram364_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram364_left := by decide +kernel

private def box27031_6_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram364_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram364_right : Option (Grid 12) := box27031_6_gram364_rightRows.map Grid.ofRows
private theorem box27031_6_gram364_right_eq : splitChild? row27031Orientation.signs box27031_6_gram364_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram364_right := by decide +kernel

private def box27031_6_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram364_left.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_6_gram365_run0 : Option (Grid 12) := box27031_6_gram365_run0Rows.map Grid.ofRows
private theorem box27031_6_gram365_run0_eq : (box27031_6_gram364_left.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_6_gram365_run0 := by decide +kernel

private theorem box27031_6_gram365_run : box27031_6_gram364_left.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_6_gram365_run0 :=
  box27031_6_gram365_run0_eq

def box27031_6_gram365 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_6_gram365_checked : box27031_6_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram364_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram365_run (by decide +kernel)

private def box27031_6_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram364_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_6_gram366_run0 : Option (Grid 12) := box27031_6_gram366_run0Rows.map Grid.ofRows
private theorem box27031_6_gram366_run0_eq : (box27031_6_gram364_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_6_gram366_run0 := by decide +kernel

private theorem box27031_6_gram366_run : box27031_6_gram364_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_6_gram366_run0 :=
  box27031_6_gram366_run0_eq

def box27031_6_gram366 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_6_gram366_checked : box27031_6_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram364_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram366_run (by decide +kernel)

def box27031_6_gram364 : Tree 12 := .split 7 0x904191747130734073a0a470a270 4 7 (-183085206186910) box27031_6_gram365 box27031_6_gram366
private theorem box27031_6_gram364_checked : box27031_6_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram363_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram364_run box27031_6_gram364_left_eq box27031_6_gram364_right_eq box27031_6_gram365_checked box27031_6_gram366_checked

private def box27031_6_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram363_right.bind (run row27031Orientation.signs 7 0x9041917471407130734073a0a270))).map Grid.toRows)
private def box27031_6_gram367_run0 : Option (Grid 12) := box27031_6_gram367_run0Rows.map Grid.ofRows
private theorem box27031_6_gram367_run0_eq : (box27031_6_gram363_right.bind (run row27031Orientation.signs 7 0x9041917471407130734073a0a270)) = box27031_6_gram367_run0 := by decide +kernel

private theorem box27031_6_gram367_run : box27031_6_gram363_right.bind (run row27031Orientation.signs 7 0x9041917471407130734073a0a270) = box27031_6_gram367_run0 :=
  box27031_6_gram367_run0_eq

private def box27031_6_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram367_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram367_left : Option (Grid 12) := box27031_6_gram367_leftRows.map Grid.ofRows
private theorem box27031_6_gram367_left_eq : splitChild? row27031Orientation.signs box27031_6_gram367_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram367_left := by decide +kernel

private def box27031_6_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram367_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram367_right : Option (Grid 12) := box27031_6_gram367_rightRows.map Grid.ofRows
private theorem box27031_6_gram367_right_eq : splitChild? row27031Orientation.signs box27031_6_gram367_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram367_right := by decide +kernel

private def box27031_6_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram367_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_6_gram368_run0 : Option (Grid 12) := box27031_6_gram368_run0Rows.map Grid.ofRows
private theorem box27031_6_gram368_run0_eq : (box27031_6_gram367_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_6_gram368_run0 := by decide +kernel

private theorem box27031_6_gram368_run : box27031_6_gram367_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_6_gram368_run0 :=
  box27031_6_gram368_run0_eq

def box27031_6_gram368 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_6_gram368_checked : box27031_6_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram367_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram368_run (by decide +kernel)

private def box27031_6_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram367_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470))).map Grid.toRows)
private def box27031_6_gram369_run0 : Option (Grid 12) := box27031_6_gram369_run0Rows.map Grid.ofRows
private theorem box27031_6_gram369_run0_eq : (box27031_6_gram367_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470)) = box27031_6_gram369_run0 := by decide +kernel

private theorem box27031_6_gram369_run : box27031_6_gram367_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470) = box27031_6_gram369_run0 :=
  box27031_6_gram369_run0_eq

def box27031_6_gram369 : Tree 12 := .close 4 0x974090a4a974a470
private theorem box27031_6_gram369_checked : box27031_6_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram367_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram369_run (by decide +kernel)

def box27031_6_gram367 : Tree 12 := .split 7 0x9041917471407130734073a0a270 4 7 (-183085206186910) box27031_6_gram368 box27031_6_gram369
private theorem box27031_6_gram367_checked : box27031_6_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram363_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram367_run box27031_6_gram367_left_eq box27031_6_gram367_right_eq box27031_6_gram368_checked box27031_6_gram369_checked

def box27031_6_gram363 : Tree 12 := .split 0 0x0 0 10 (6481630627068) box27031_6_gram364 box27031_6_gram367
private theorem box27031_6_gram363_checked : box27031_6_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram361_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram363_run box27031_6_gram363_left_eq box27031_6_gram363_right_eq box27031_6_gram364_checked box27031_6_gram367_checked

def box27031_6_gram361 : Tree 12 := .split 2 0xa4977340 0 7 (53788999345868) box27031_6_gram362 box27031_6_gram363
private theorem box27031_6_gram361_checked : box27031_6_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram360_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram361_run box27031_6_gram361_left_eq box27031_6_gram361_right_eq box27031_6_gram362_checked box27031_6_gram363_checked

private def box27031_6_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram360_right.bind (run row27031Orientation.signs 3 0x73a0a340a470))).map Grid.toRows)
private def box27031_6_gram370_run0 : Option (Grid 12) := box27031_6_gram370_run0Rows.map Grid.ofRows
private theorem box27031_6_gram370_run0_eq : (box27031_6_gram360_right.bind (run row27031Orientation.signs 3 0x73a0a340a470)) = box27031_6_gram370_run0 := by decide +kernel

private theorem box27031_6_gram370_run : box27031_6_gram360_right.bind (run row27031Orientation.signs 3 0x73a0a340a470) = box27031_6_gram370_run0 :=
  box27031_6_gram370_run0_eq

private def box27031_6_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram370_run0 0 0 0 7 (53788999345868) false).map Grid.toRows)
private def box27031_6_gram370_left : Option (Grid 12) := box27031_6_gram370_leftRows.map Grid.ofRows
private theorem box27031_6_gram370_left_eq : splitChild? row27031Orientation.signs box27031_6_gram370_run0 0 0 0 7 (53788999345868) false = box27031_6_gram370_left := by decide +kernel

private def box27031_6_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram370_run0 0 0 0 7 (53788999345868) true).map Grid.toRows)
private def box27031_6_gram370_right : Option (Grid 12) := box27031_6_gram370_rightRows.map Grid.ofRows
private theorem box27031_6_gram370_right_eq : splitChild? row27031Orientation.signs box27031_6_gram370_run0 0 0 0 7 (53788999345868) true = box27031_6_gram370_right := by decide +kernel

private def box27031_6_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram370_left.bind (run row27031Orientation.signs 12 0xa09790a4a9749041a94074a990a7917474a0a47071407130))).map Grid.toRows)
private def box27031_6_gram371_run0 : Option (Grid 12) := box27031_6_gram371_run0Rows.map Grid.ofRows
private theorem box27031_6_gram371_run0_eq : (box27031_6_gram370_left.bind (run row27031Orientation.signs 12 0xa09790a4a9749041a94074a990a7917474a0a47071407130)) = box27031_6_gram371_run0 := by decide +kernel

private theorem box27031_6_gram371_run : box27031_6_gram370_left.bind (run row27031Orientation.signs 12 0xa09790a4a9749041a94074a990a7917474a0a47071407130) = box27031_6_gram371_run0 :=
  box27031_6_gram371_run0_eq

def box27031_6_gram371 : Tree 12 := .close 12 0xa09790a4a9749041a94074a990a7917474a0a47071407130
private theorem box27031_6_gram371_checked : box27031_6_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram370_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram371_run (by decide +kernel)

private def box27031_6_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram370_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_6_gram372_run0 : Option (Grid 12) := box27031_6_gram372_run0Rows.map Grid.ofRows
private theorem box27031_6_gram372_run0_eq : (box27031_6_gram370_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_6_gram372_run0 := by decide +kernel

private theorem box27031_6_gram372_run : box27031_6_gram370_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_6_gram372_run0 :=
  box27031_6_gram372_run0_eq

private def box27031_6_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram372_run0 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram372_left : Option (Grid 12) := box27031_6_gram372_leftRows.map Grid.ofRows
private theorem box27031_6_gram372_left_eq : splitChild? row27031Orientation.signs box27031_6_gram372_run0 0 0 0 10 (6481630627068) false = box27031_6_gram372_left := by decide +kernel

private def box27031_6_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram372_run0 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram372_right : Option (Grid 12) := box27031_6_gram372_rightRows.map Grid.ofRows
private theorem box27031_6_gram372_right_eq : splitChild? row27031Orientation.signs box27031_6_gram372_run0 0 0 0 10 (6481630627068) true = box27031_6_gram372_right := by decide +kernel

private def box27031_6_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram372_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_6_gram373_run0 : Option (Grid 12) := box27031_6_gram373_run0Rows.map Grid.ofRows
private theorem box27031_6_gram373_run0_eq : (box27031_6_gram372_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270)) = box27031_6_gram373_run0 := by decide +kernel

private theorem box27031_6_gram373_run : box27031_6_gram372_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270) = box27031_6_gram373_run0 :=
  box27031_6_gram373_run0_eq

def box27031_6_gram373 : Tree 12 := .close 8 0x429792a1a97121a0a14042a0a470a270
private theorem box27031_6_gram373_checked : box27031_6_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram372_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram373_run (by decide +kernel)

private def box27031_6_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram372_right.bind (run row27031Orientation.signs 27 0x409790a4a9749072928198a0a940a497907292818270a9409072928187a082a0804384a0804384a0804384a080a321a0a270a340a140))).map Grid.toRows)
private def box27031_6_gram374_run0 : Option (Grid 12) := box27031_6_gram374_run0Rows.map Grid.ofRows
private theorem box27031_6_gram374_run0_eq : (box27031_6_gram372_right.bind (run row27031Orientation.signs 27 0x409790a4a9749072928198a0a940a497907292818270a9409072928187a082a0804384a0804384a0804384a080a321a0a270a340a140)) = box27031_6_gram374_run0 := by decide +kernel

private theorem box27031_6_gram374_run : box27031_6_gram372_right.bind (run row27031Orientation.signs 27 0x409790a4a9749072928198a0a940a497907292818270a9409072928187a082a0804384a0804384a0804384a080a321a0a270a340a140) = box27031_6_gram374_run0 :=
  box27031_6_gram374_run0_eq

def box27031_6_gram374 : Tree 12 := .close 27 0x409790a4a9749072928198a0a940a497907292818270a9409072928187a082a0804384a0804384a0804384a080a321a0a270a340a140
private theorem box27031_6_gram374_checked : box27031_6_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram372_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram374_run (by decide +kernel)

def box27031_6_gram372 : Tree 12 := .split 4 0x9041917471407130 0 10 (6481630627068) box27031_6_gram373 box27031_6_gram374
private theorem box27031_6_gram372_checked : box27031_6_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram370_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram372_run box27031_6_gram372_left_eq box27031_6_gram372_right_eq box27031_6_gram373_checked box27031_6_gram374_checked

def box27031_6_gram370 : Tree 12 := .split 3 0x73a0a340a470 0 7 (53788999345868) box27031_6_gram371 box27031_6_gram372
private theorem box27031_6_gram370_checked : box27031_6_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram360_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram370_run box27031_6_gram370_left_eq box27031_6_gram370_right_eq box27031_6_gram371_checked box27031_6_gram372_checked

def box27031_6_gram360 : Tree 12 := .split 2 0x73a0a430 4 7 (-159796477886777) box27031_6_gram361 box27031_6_gram370
private theorem box27031_6_gram360_checked : box27031_6_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram359_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram360_run box27031_6_gram360_left_eq box27031_6_gram360_right_eq box27031_6_gram361_checked box27031_6_gram370_checked

private def box27031_6_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram359_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430))).map Grid.toRows)
private def box27031_6_gram375_run0 : Option (Grid 12) := box27031_6_gram375_run0Rows.map Grid.ofRows
private theorem box27031_6_gram375_run0_eq : (box27031_6_gram359_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430)) = box27031_6_gram375_run0 := by decide +kernel

private theorem box27031_6_gram375_run : box27031_6_gram359_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430) = box27031_6_gram375_run0 :=
  box27031_6_gram375_run0_eq

private def box27031_6_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram375_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram375_left : Option (Grid 12) := box27031_6_gram375_leftRows.map Grid.ofRows
private theorem box27031_6_gram375_left_eq : splitChild? row27031Orientation.signs box27031_6_gram375_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram375_left := by decide +kernel

private def box27031_6_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram375_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram375_right : Option (Grid 12) := box27031_6_gram375_rightRows.map Grid.ofRows
private theorem box27031_6_gram375_right_eq : splitChild? row27031Orientation.signs box27031_6_gram375_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram375_right := by decide +kernel

private def box27031_6_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram375_left.bind (run row27031Orientation.signs 5 0x54a1a140a49742707340))).map Grid.toRows)
private def box27031_6_gram376_run0 : Option (Grid 12) := box27031_6_gram376_run0Rows.map Grid.ofRows
private theorem box27031_6_gram376_run0_eq : (box27031_6_gram375_left.bind (run row27031Orientation.signs 5 0x54a1a140a49742707340)) = box27031_6_gram376_run0 := by decide +kernel

private theorem box27031_6_gram376_run : box27031_6_gram375_left.bind (run row27031Orientation.signs 5 0x54a1a140a49742707340) = box27031_6_gram376_run0 :=
  box27031_6_gram376_run0_eq

private def box27031_6_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram376_run0 0 0 0 7 (53788999345868) false).map Grid.toRows)
private def box27031_6_gram376_left : Option (Grid 12) := box27031_6_gram376_leftRows.map Grid.ofRows
private theorem box27031_6_gram376_left_eq : splitChild? row27031Orientation.signs box27031_6_gram376_run0 0 0 0 7 (53788999345868) false = box27031_6_gram376_left := by decide +kernel

private def box27031_6_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram376_run0 0 0 0 7 (53788999345868) true).map Grid.toRows)
private def box27031_6_gram376_right : Option (Grid 12) := box27031_6_gram376_rightRows.map Grid.ofRows
private theorem box27031_6_gram376_right_eq : splitChild? row27031Orientation.signs box27031_6_gram376_run0 0 0 0 7 (53788999345868) true = box27031_6_gram376_right := by decide +kernel

private def box27031_6_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram376_left.bind (run row27031Orientation.signs 11 0x541050a4541050a49041541050a49174907271407130))).map Grid.toRows)
private def box27031_6_gram377_run0 : Option (Grid 12) := box27031_6_gram377_run0Rows.map Grid.ofRows
private theorem box27031_6_gram377_run0_eq : (box27031_6_gram376_left.bind (run row27031Orientation.signs 11 0x541050a4541050a49041541050a49174907271407130)) = box27031_6_gram377_run0 := by decide +kernel

private theorem box27031_6_gram377_run : box27031_6_gram376_left.bind (run row27031Orientation.signs 11 0x541050a4541050a49041541050a49174907271407130) = box27031_6_gram377_run0 :=
  box27031_6_gram377_run0_eq

private def box27031_6_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram377_run0 0 0 0 10 (53673418254170) false).map Grid.toRows)
private def box27031_6_gram377_left : Option (Grid 12) := box27031_6_gram377_leftRows.map Grid.ofRows
private theorem box27031_6_gram377_left_eq : splitChild? row27031Orientation.signs box27031_6_gram377_run0 0 0 0 10 (53673418254170) false = box27031_6_gram377_left := by decide +kernel

private def box27031_6_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram377_run0 0 0 0 10 (53673418254170) true).map Grid.toRows)
private def box27031_6_gram377_right : Option (Grid 12) := box27031_6_gram377_rightRows.map Grid.ofRows
private theorem box27031_6_gram377_right_eq : splitChild? row27031Orientation.signs box27031_6_gram377_run0 0 0 0 10 (53673418254170) true = box27031_6_gram377_right := by decide +kernel

private def box27031_6_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram377_left.bind (run row27031Orientation.signs 7 0xa09790a4a974a450a94050a4a470))).map Grid.toRows)
private def box27031_6_gram378_run0 : Option (Grid 12) := box27031_6_gram378_run0Rows.map Grid.ofRows
private theorem box27031_6_gram378_run0_eq : (box27031_6_gram377_left.bind (run row27031Orientation.signs 7 0xa09790a4a974a450a94050a4a470)) = box27031_6_gram378_run0 := by decide +kernel

private theorem box27031_6_gram378_run : box27031_6_gram377_left.bind (run row27031Orientation.signs 7 0xa09790a4a974a450a94050a4a470) = box27031_6_gram378_run0 :=
  box27031_6_gram378_run0_eq

def box27031_6_gram378 : Tree 12 := .close 7 0xa09790a4a974a450a94050a4a470
private theorem box27031_6_gram378_checked : box27031_6_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram377_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram378_run (by decide +kernel)

private def box27031_6_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram377_right.bind (run row27031Orientation.signs 3 0xa05454a0a430))).map Grid.toRows)
private def box27031_6_gram379_run0 : Option (Grid 12) := box27031_6_gram379_run0Rows.map Grid.ofRows
private theorem box27031_6_gram379_run0_eq : (box27031_6_gram377_right.bind (run row27031Orientation.signs 3 0xa05454a0a430)) = box27031_6_gram379_run0 := by decide +kernel

private theorem box27031_6_gram379_run : box27031_6_gram377_right.bind (run row27031Orientation.signs 3 0xa05454a0a430) = box27031_6_gram379_run0 :=
  box27031_6_gram379_run0_eq

def box27031_6_gram379 : Tree 12 := .close 3 0xa05454a0a430
private theorem box27031_6_gram379_checked : box27031_6_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram377_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram379_run (by decide +kernel)

def box27031_6_gram377 : Tree 12 := .split 11 0x541050a4541050a49041541050a49174907271407130 0 10 (53673418254170) box27031_6_gram378 box27031_6_gram379
private theorem box27031_6_gram377_checked : box27031_6_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram376_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram377_run box27031_6_gram377_left_eq box27031_6_gram377_right_eq box27031_6_gram378_checked box27031_6_gram379_checked

private def box27031_6_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram376_right.bind (run row27031Orientation.signs 11 0x541050a47130541090a750a4a974917473a071407130))).map Grid.toRows)
private def box27031_6_gram380_run0 : Option (Grid 12) := box27031_6_gram380_run0Rows.map Grid.ofRows
private theorem box27031_6_gram380_run0_eq : (box27031_6_gram376_right.bind (run row27031Orientation.signs 11 0x541050a47130541090a750a4a974917473a071407130)) = box27031_6_gram380_run0 := by decide +kernel

private theorem box27031_6_gram380_run : box27031_6_gram376_right.bind (run row27031Orientation.signs 11 0x541050a47130541090a750a4a974917473a071407130) = box27031_6_gram380_run0 :=
  box27031_6_gram380_run0_eq

private def box27031_6_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram380_run0 0 0 0 10 (53673418254170) false).map Grid.toRows)
private def box27031_6_gram380_left : Option (Grid 12) := box27031_6_gram380_leftRows.map Grid.ofRows
private theorem box27031_6_gram380_left_eq : splitChild? row27031Orientation.signs box27031_6_gram380_run0 0 0 0 10 (53673418254170) false = box27031_6_gram380_left := by decide +kernel

private def box27031_6_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram380_run0 0 0 0 10 (53673418254170) true).map Grid.toRows)
private def box27031_6_gram380_right : Option (Grid 12) := box27031_6_gram380_rightRows.map Grid.ofRows
private theorem box27031_6_gram380_right_eq : splitChild? row27031Orientation.signs box27031_6_gram380_run0 0 0 0 10 (53673418254170) true = box27031_6_gram380_right := by decide +kernel

private def box27031_6_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram380_left.bind (run row27031Orientation.signs 10 0x75a3a340541050a4541050a473a042a0a270a430))).map Grid.toRows)
private def box27031_6_gram381_run0 : Option (Grid 12) := box27031_6_gram381_run0Rows.map Grid.ofRows
private theorem box27031_6_gram381_run0_eq : (box27031_6_gram380_left.bind (run row27031Orientation.signs 10 0x75a3a340541050a4541050a473a042a0a270a430)) = box27031_6_gram381_run0 := by decide +kernel

private theorem box27031_6_gram381_run : box27031_6_gram380_left.bind (run row27031Orientation.signs 10 0x75a3a340541050a4541050a473a042a0a270a430) = box27031_6_gram381_run0 :=
  box27031_6_gram381_run0_eq

private def box27031_6_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram381_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram381_left : Option (Grid 12) := box27031_6_gram381_leftRows.map Grid.ofRows
private theorem box27031_6_gram381_left_eq : splitChild? row27031Orientation.signs box27031_6_gram381_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram381_left := by decide +kernel

private def box27031_6_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram381_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram381_right : Option (Grid 12) := box27031_6_gram381_rightRows.map Grid.ofRows
private theorem box27031_6_gram381_right_eq : splitChild? row27031Orientation.signs box27031_6_gram381_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram381_right := by decide +kernel

private def box27031_6_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram381_left.bind (run row27031Orientation.signs 18 0x974292a042a0a490a970a240a4974297927590a4a974957452a39571a470327073407140))).map Grid.toRows)
private def box27031_6_gram382_run0 : Option (Grid 12) := box27031_6_gram382_run0Rows.map Grid.ofRows
private theorem box27031_6_gram382_run0_eq : (box27031_6_gram381_left.bind (run row27031Orientation.signs 18 0x974292a042a0a490a970a240a4974297927590a4a974957452a39571a470327073407140)) = box27031_6_gram382_run0 := by decide +kernel

private theorem box27031_6_gram382_run : box27031_6_gram381_left.bind (run row27031Orientation.signs 18 0x974292a042a0a490a970a240a4974297927590a4a974957452a39571a470327073407140) = box27031_6_gram382_run0 :=
  box27031_6_gram382_run0_eq

def box27031_6_gram382 : Tree 12 := .close 18 0x974292a042a0a490a970a240a4974297927590a4a974957452a39571a470327073407140
private theorem box27031_6_gram382_checked : box27031_6_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram381_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram382_run (by decide +kernel)

private def box27031_6_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram381_right.bind (run row27031Orientation.signs 10 0x742042979275957475a352a39571327073407140))).map Grid.toRows)
private def box27031_6_gram383_run0 : Option (Grid 12) := box27031_6_gram383_run0Rows.map Grid.ofRows
private theorem box27031_6_gram383_run0_eq : (box27031_6_gram381_right.bind (run row27031Orientation.signs 10 0x742042979275957475a352a39571327073407140)) = box27031_6_gram383_run0 := by decide +kernel

private theorem box27031_6_gram383_run : box27031_6_gram381_right.bind (run row27031Orientation.signs 10 0x742042979275957475a352a39571327073407140) = box27031_6_gram383_run0 :=
  box27031_6_gram383_run0_eq

def box27031_6_gram383 : Tree 12 := .close 10 0x742042979275957475a352a39571327073407140
private theorem box27031_6_gram383_checked : box27031_6_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram381_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram383_run (by decide +kernel)

def box27031_6_gram381 : Tree 12 := .split 10 0x75a3a340541050a4541050a473a042a0a270a430 4 7 (-183085206186910) box27031_6_gram382 box27031_6_gram383
private theorem box27031_6_gram381_checked : box27031_6_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram380_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram381_run box27031_6_gram381_left_eq box27031_6_gram381_right_eq box27031_6_gram382_checked box27031_6_gram383_checked

private def box27031_6_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram380_right.bind (run row27031Orientation.signs 3 0xa05454a0a430))).map Grid.toRows)
private def box27031_6_gram384_run0 : Option (Grid 12) := box27031_6_gram384_run0Rows.map Grid.ofRows
private theorem box27031_6_gram384_run0_eq : (box27031_6_gram380_right.bind (run row27031Orientation.signs 3 0xa05454a0a430)) = box27031_6_gram384_run0 := by decide +kernel

private theorem box27031_6_gram384_run : box27031_6_gram380_right.bind (run row27031Orientation.signs 3 0xa05454a0a430) = box27031_6_gram384_run0 :=
  box27031_6_gram384_run0_eq

def box27031_6_gram384 : Tree 12 := .close 3 0xa05454a0a430
private theorem box27031_6_gram384_checked : box27031_6_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram380_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram384_run (by decide +kernel)

def box27031_6_gram380 : Tree 12 := .split 11 0x541050a47130541090a750a4a974917473a071407130 0 10 (53673418254170) box27031_6_gram381 box27031_6_gram384
private theorem box27031_6_gram380_checked : box27031_6_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram376_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram380_run box27031_6_gram380_left_eq box27031_6_gram380_right_eq box27031_6_gram381_checked box27031_6_gram384_checked

def box27031_6_gram376 : Tree 12 := .split 5 0x54a1a140a49742707340 0 7 (53788999345868) box27031_6_gram377 box27031_6_gram380
private theorem box27031_6_gram376_checked : box27031_6_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram375_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram376_run box27031_6_gram376_left_eq box27031_6_gram376_right_eq box27031_6_gram377_checked box27031_6_gram380_checked

private theorem box27031_6_gram385_run : box27031_6_gram375_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram375_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram375_right

private def box27031_6_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram375_right 0 0 0 7 (53788999345868) false).map Grid.toRows)
private def box27031_6_gram385_left : Option (Grid 12) := box27031_6_gram385_leftRows.map Grid.ofRows
private theorem box27031_6_gram385_left_eq : splitChild? row27031Orientation.signs box27031_6_gram375_right 0 0 0 7 (53788999345868) false = box27031_6_gram385_left := by decide +kernel

private def box27031_6_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram375_right 0 0 0 7 (53788999345868) true).map Grid.toRows)
private def box27031_6_gram385_right : Option (Grid 12) := box27031_6_gram385_rightRows.map Grid.ofRows
private theorem box27031_6_gram385_right_eq : splitChild? row27031Orientation.signs box27031_6_gram375_right 0 0 0 7 (53788999345868) true = box27031_6_gram385_right := by decide +kernel

private def box27031_6_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram385_left.bind (run row27031Orientation.signs 7 0x50a454a1a14050739072a4707340))).map Grid.toRows)
private def box27031_6_gram386_run0 : Option (Grid 12) := box27031_6_gram386_run0Rows.map Grid.ofRows
private theorem box27031_6_gram386_run0_eq : (box27031_6_gram385_left.bind (run row27031Orientation.signs 7 0x50a454a1a14050739072a4707340)) = box27031_6_gram386_run0 := by decide +kernel

private theorem box27031_6_gram386_run : box27031_6_gram385_left.bind (run row27031Orientation.signs 7 0x50a454a1a14050739072a4707340) = box27031_6_gram386_run0 :=
  box27031_6_gram386_run0_eq

private def box27031_6_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram386_run0 0 0 0 10 (53782867319093) false).map Grid.toRows)
private def box27031_6_gram386_left : Option (Grid 12) := box27031_6_gram386_leftRows.map Grid.ofRows
private theorem box27031_6_gram386_left_eq : splitChild? row27031Orientation.signs box27031_6_gram386_run0 0 0 0 10 (53782867319093) false = box27031_6_gram386_left := by decide +kernel

private def box27031_6_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram386_run0 0 0 0 10 (53782867319093) true).map Grid.toRows)
private def box27031_6_gram386_right : Option (Grid 12) := box27031_6_gram386_rightRows.map Grid.ofRows
private theorem box27031_6_gram386_right_eq : splitChild? row27031Orientation.signs box27031_6_gram386_run0 0 0 0 10 (53782867319093) true = box27031_6_gram386_right := by decide +kernel

private def box27031_6_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram386_left.bind (run row27031Orientation.signs 9 0xa09790a4a974a94090a7a497a974a470a940))).map Grid.toRows)
private def box27031_6_gram387_run0 : Option (Grid 12) := box27031_6_gram387_run0Rows.map Grid.ofRows
private theorem box27031_6_gram387_run0_eq : (box27031_6_gram386_left.bind (run row27031Orientation.signs 9 0xa09790a4a974a94090a7a497a974a470a940)) = box27031_6_gram387_run0 := by decide +kernel

private theorem box27031_6_gram387_run : box27031_6_gram386_left.bind (run row27031Orientation.signs 9 0xa09790a4a974a94090a7a497a974a470a940) = box27031_6_gram387_run0 :=
  box27031_6_gram387_run0_eq

def box27031_6_gram387 : Tree 12 := .close 9 0xa09790a4a974a94090a7a497a974a470a940
private theorem box27031_6_gram387_checked : box27031_6_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram386_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram387_run (by decide +kernel)

private def box27031_6_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram386_right.bind (run row27031Orientation.signs 4 0xa051504154a0a140))).map Grid.toRows)
private def box27031_6_gram388_run0 : Option (Grid 12) := box27031_6_gram388_run0Rows.map Grid.ofRows
private theorem box27031_6_gram388_run0_eq : (box27031_6_gram386_right.bind (run row27031Orientation.signs 4 0xa051504154a0a140)) = box27031_6_gram388_run0 := by decide +kernel

private theorem box27031_6_gram388_run : box27031_6_gram386_right.bind (run row27031Orientation.signs 4 0xa051504154a0a140) = box27031_6_gram388_run0 :=
  box27031_6_gram388_run0_eq

def box27031_6_gram388 : Tree 12 := .close 4 0xa051504154a0a140
private theorem box27031_6_gram388_checked : box27031_6_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram386_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram388_run (by decide +kernel)

def box27031_6_gram386 : Tree 12 := .split 7 0x50a454a1a14050739072a4707340 0 10 (53782867319093) box27031_6_gram387 box27031_6_gram388
private theorem box27031_6_gram386_checked : box27031_6_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram385_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram386_run box27031_6_gram386_left_eq box27031_6_gram386_right_eq box27031_6_gram387_checked box27031_6_gram388_checked

private def box27031_6_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram385_right.bind (run row27031Orientation.signs 5 0x90419174427071407130))).map Grid.toRows)
private def box27031_6_gram389_run0 : Option (Grid 12) := box27031_6_gram389_run0Rows.map Grid.ofRows
private theorem box27031_6_gram389_run0_eq : (box27031_6_gram385_right.bind (run row27031Orientation.signs 5 0x90419174427071407130)) = box27031_6_gram389_run0 := by decide +kernel

private theorem box27031_6_gram389_run : box27031_6_gram385_right.bind (run row27031Orientation.signs 5 0x90419174427071407130) = box27031_6_gram389_run0 :=
  box27031_6_gram389_run0_eq

private def box27031_6_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram389_run0 0 0 0 10 (53782867319093) false).map Grid.toRows)
private def box27031_6_gram389_left : Option (Grid 12) := box27031_6_gram389_leftRows.map Grid.ofRows
private theorem box27031_6_gram389_left_eq : splitChild? row27031Orientation.signs box27031_6_gram389_run0 0 0 0 10 (53782867319093) false = box27031_6_gram389_left := by decide +kernel

private def box27031_6_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram389_run0 0 0 0 10 (53782867319093) true).map Grid.toRows)
private def box27031_6_gram389_right : Option (Grid 12) := box27031_6_gram389_rightRows.map Grid.ofRows
private theorem box27031_6_gram389_right_eq : splitChild? row27031Orientation.signs box27031_6_gram389_run0 0 0 0 10 (53782867319093) true = box27031_6_gram389_right := by decide +kernel

private def box27031_6_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram389_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_6_gram390_run0 : Option (Grid 12) := box27031_6_gram390_run0Rows.map Grid.ofRows
private theorem box27031_6_gram390_run0_eq : (box27031_6_gram389_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_6_gram390_run0 := by decide +kernel

private theorem box27031_6_gram390_run : box27031_6_gram389_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_6_gram390_run0 :=
  box27031_6_gram390_run0_eq

private def box27031_6_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram390_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram390_left : Option (Grid 12) := box27031_6_gram390_leftRows.map Grid.ofRows
private theorem box27031_6_gram390_left_eq : splitChild? row27031Orientation.signs box27031_6_gram390_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram390_left := by decide +kernel

private def box27031_6_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram390_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram390_right : Option (Grid 12) := box27031_6_gram390_rightRows.map Grid.ofRows
private theorem box27031_6_gram390_right_eq : splitChild? row27031Orientation.signs box27031_6_gram390_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram390_right := by decide +kernel

private def box27031_6_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram390_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_6_gram391_run0 : Option (Grid 12) := box27031_6_gram391_run0Rows.map Grid.ofRows
private theorem box27031_6_gram391_run0_eq : (box27031_6_gram390_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_6_gram391_run0 := by decide +kernel

private theorem box27031_6_gram391_run : box27031_6_gram390_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_6_gram391_run0 :=
  box27031_6_gram391_run0_eq

def box27031_6_gram391 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_6_gram391_checked : box27031_6_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram390_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram391_run (by decide +kernel)

private def box27031_6_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_6_gram392_run0 : Option (Grid 12) := box27031_6_gram392_run0Rows.map Grid.ofRows
private theorem box27031_6_gram392_run0_eq : (box27031_6_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_6_gram392_run0 := by decide +kernel

private theorem box27031_6_gram392_run : box27031_6_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_6_gram392_run0 :=
  box27031_6_gram392_run0_eq

def box27031_6_gram392 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_6_gram392_checked : box27031_6_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram390_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram392_run (by decide +kernel)

def box27031_6_gram390 : Tree 12 := .split 1 0xa270 4 7 (-136507749586644) box27031_6_gram391 box27031_6_gram392
private theorem box27031_6_gram390_checked : box27031_6_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram389_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram390_run box27031_6_gram390_left_eq box27031_6_gram390_right_eq box27031_6_gram391_checked box27031_6_gram392_checked

private def box27031_6_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram389_right.bind (run row27031Orientation.signs 22 0xa4707420a4974297a94092a7a9749072a451a14092a7a974a451a140a4514270a14042a0a470a270a430a130))).map Grid.toRows)
private def box27031_6_gram393_run0 : Option (Grid 12) := box27031_6_gram393_run0Rows.map Grid.ofRows
private theorem box27031_6_gram393_run0_eq : (box27031_6_gram389_right.bind (run row27031Orientation.signs 22 0xa4707420a4974297a94092a7a9749072a451a14092a7a974a451a140a4514270a14042a0a470a270a430a130)) = box27031_6_gram393_run0 := by decide +kernel

private theorem box27031_6_gram393_run : box27031_6_gram389_right.bind (run row27031Orientation.signs 22 0xa4707420a4974297a94092a7a9749072a451a14092a7a974a451a140a4514270a14042a0a470a270a430a130) = box27031_6_gram393_run0 :=
  box27031_6_gram393_run0_eq

def box27031_6_gram393 : Tree 12 := .close 22 0xa4707420a4974297a94092a7a9749072a451a14092a7a974a451a140a4514270a14042a0a470a270a430a130
private theorem box27031_6_gram393_checked : box27031_6_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram389_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram393_run (by decide +kernel)

def box27031_6_gram389 : Tree 12 := .split 5 0x90419174427071407130 0 10 (53782867319093) box27031_6_gram390 box27031_6_gram393
private theorem box27031_6_gram389_checked : box27031_6_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram385_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram389_run box27031_6_gram389_left_eq box27031_6_gram389_right_eq box27031_6_gram390_checked box27031_6_gram393_checked

def box27031_6_gram385 : Tree 12 := .split 0 0x0 0 7 (53788999345868) box27031_6_gram386 box27031_6_gram389
private theorem box27031_6_gram385_checked : box27031_6_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram375_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram385_run box27031_6_gram385_left_eq box27031_6_gram385_right_eq box27031_6_gram386_checked box27031_6_gram389_checked

def box27031_6_gram375 : Tree 12 := .split 5 0xa120213073a032a0a430 4 7 (-159796477886777) box27031_6_gram376 box27031_6_gram385
private theorem box27031_6_gram375_checked : box27031_6_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram359_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram375_run box27031_6_gram375_left_eq box27031_6_gram375_right_eq box27031_6_gram376_checked box27031_6_gram385_checked

def box27031_6_gram359 : Tree 12 := .split 2 0x90727340 0 10 (30132248973081) box27031_6_gram360 box27031_6_gram375
private theorem box27031_6_gram359_checked : box27031_6_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram358_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram359_run box27031_6_gram359_left_eq box27031_6_gram359_right_eq box27031_6_gram360_checked box27031_6_gram375_checked

private theorem box27031_6_gram394_run : box27031_6_gram358_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram358_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram358_right

private def box27031_6_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram358_right 0 0 0 10 (30132248973081) false).map Grid.toRows)
private def box27031_6_gram394_left : Option (Grid 12) := box27031_6_gram394_leftRows.map Grid.ofRows
private theorem box27031_6_gram394_left_eq : splitChild? row27031Orientation.signs box27031_6_gram358_right 0 0 0 10 (30132248973081) false = box27031_6_gram394_left := by decide +kernel

private def box27031_6_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram358_right 0 0 0 10 (30132248973081) true).map Grid.toRows)
private def box27031_6_gram394_right : Option (Grid 12) := box27031_6_gram394_rightRows.map Grid.ofRows
private theorem box27031_6_gram394_right_eq : splitChild? row27031Orientation.signs box27031_6_gram358_right 0 0 0 10 (30132248973081) true = box27031_6_gram394_right := by decide +kernel

private def box27031_6_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram394_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_6_gram395_run0 : Option (Grid 12) := box27031_6_gram395_run0Rows.map Grid.ofRows
private theorem box27031_6_gram395_run0_eq : (box27031_6_gram394_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_6_gram395_run0 := by decide +kernel

private theorem box27031_6_gram395_run : box27031_6_gram394_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_6_gram395_run0 :=
  box27031_6_gram395_run0_eq

private def box27031_6_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram395_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram395_left : Option (Grid 12) := box27031_6_gram395_leftRows.map Grid.ofRows
private theorem box27031_6_gram395_left_eq : splitChild? row27031Orientation.signs box27031_6_gram395_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram395_left := by decide +kernel

private def box27031_6_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram395_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram395_right : Option (Grid 12) := box27031_6_gram395_rightRows.map Grid.ofRows
private theorem box27031_6_gram395_right_eq : splitChild? row27031Orientation.signs box27031_6_gram395_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram395_right := by decide +kernel

private def box27031_6_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram395_left.bind (run row27031Orientation.signs 3 0x42a7a4977194))).map Grid.toRows)
private def box27031_6_gram396_run0 : Option (Grid 12) := box27031_6_gram396_run0Rows.map Grid.ofRows
private theorem box27031_6_gram396_run0_eq : (box27031_6_gram395_left.bind (run row27031Orientation.signs 3 0x42a7a4977194)) = box27031_6_gram396_run0 := by decide +kernel

private theorem box27031_6_gram396_run : box27031_6_gram395_left.bind (run row27031Orientation.signs 3 0x42a7a4977194) = box27031_6_gram396_run0 :=
  box27031_6_gram396_run0_eq

private def box27031_6_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram396_run0 0 0 0 7 (120568026758399) false).map Grid.toRows)
private def box27031_6_gram396_left : Option (Grid 12) := box27031_6_gram396_leftRows.map Grid.ofRows
private theorem box27031_6_gram396_left_eq : splitChild? row27031Orientation.signs box27031_6_gram396_run0 0 0 0 7 (120568026758399) false = box27031_6_gram396_left := by decide +kernel

private def box27031_6_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram396_run0 0 0 0 7 (120568026758399) true).map Grid.toRows)
private def box27031_6_gram396_right : Option (Grid 12) := box27031_6_gram396_rightRows.map Grid.ofRows
private theorem box27031_6_gram396_right_eq : splitChild? row27031Orientation.signs box27031_6_gram396_run0 0 0 0 7 (120568026758399) true = box27031_6_gram396_right := by decide +kernel

private def box27031_6_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram396_left.bind (run row27031Orientation.signs 3 0x917490727140))).map Grid.toRows)
private def box27031_6_gram397_run0 : Option (Grid 12) := box27031_6_gram397_run0Rows.map Grid.ofRows
private theorem box27031_6_gram397_run0_eq : (box27031_6_gram396_left.bind (run row27031Orientation.signs 3 0x917490727140)) = box27031_6_gram397_run0 := by decide +kernel

private theorem box27031_6_gram397_run : box27031_6_gram396_left.bind (run row27031Orientation.signs 3 0x917490727140) = box27031_6_gram397_run0 :=
  box27031_6_gram397_run0_eq

private def box27031_6_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram397_run0 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram397_left : Option (Grid 12) := box27031_6_gram397_leftRows.map Grid.ofRows
private theorem box27031_6_gram397_left_eq : splitChild? row27031Orientation.signs box27031_6_gram397_run0 0 0 0 10 (6481630627068) false = box27031_6_gram397_left := by decide +kernel

private def box27031_6_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram397_run0 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram397_right : Option (Grid 12) := box27031_6_gram397_rightRows.map Grid.ofRows
private theorem box27031_6_gram397_right_eq : splitChild? row27031Orientation.signs box27031_6_gram397_run0 0 0 0 10 (6481630627068) true = box27031_6_gram397_right := by decide +kernel

private def box27031_6_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram397_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_6_gram398_run0 : Option (Grid 12) := box27031_6_gram398_run0Rows.map Grid.ofRows
private theorem box27031_6_gram398_run0_eq : (box27031_6_gram397_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_6_gram398_run0 := by decide +kernel

private theorem box27031_6_gram398_run : box27031_6_gram397_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_6_gram398_run0 :=
  box27031_6_gram398_run0_eq

private def box27031_6_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram398_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram398_left : Option (Grid 12) := box27031_6_gram398_leftRows.map Grid.ofRows
private theorem box27031_6_gram398_left_eq : splitChild? row27031Orientation.signs box27031_6_gram398_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram398_left := by decide +kernel

private def box27031_6_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram398_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram398_right : Option (Grid 12) := box27031_6_gram398_rightRows.map Grid.ofRows
private theorem box27031_6_gram398_right_eq : splitChild? row27031Orientation.signs box27031_6_gram398_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram398_right := by decide +kernel

private def box27031_6_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram398_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470))).map Grid.toRows)
private def box27031_6_gram399_run0 : Option (Grid 12) := box27031_6_gram399_run0Rows.map Grid.ofRows
private theorem box27031_6_gram399_run0_eq : (box27031_6_gram398_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470)) = box27031_6_gram399_run0 := by decide +kernel

private theorem box27031_6_gram399_run : box27031_6_gram398_left.bind (run row27031Orientation.signs 7 0xa094a974907292a7a497a974a470) = box27031_6_gram399_run0 :=
  box27031_6_gram399_run0_eq

def box27031_6_gram399 : Tree 12 := .close 7 0xa094a974907292a7a497a974a470
private theorem box27031_6_gram399_checked : box27031_6_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram398_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram399_run (by decide +kernel)

private def box27031_6_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram398_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_6_gram400_run0 : Option (Grid 12) := box27031_6_gram400_run0Rows.map Grid.ofRows
private theorem box27031_6_gram400_run0_eq : (box27031_6_gram398_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140)) = box27031_6_gram400_run0 := by decide +kernel

private theorem box27031_6_gram400_run : box27031_6_gram398_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140) = box27031_6_gram400_run0 :=
  box27031_6_gram400_run0_eq

def box27031_6_gram400 : Tree 12 := .close 8 0xa970a92092a790a4a9749071a4707140
private theorem box27031_6_gram400_checked : box27031_6_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram398_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram400_run (by decide +kernel)

def box27031_6_gram398 : Tree 12 := .split 1 0xa270 4 7 (-183085206186910) box27031_6_gram399 box27031_6_gram400
private theorem box27031_6_gram398_checked : box27031_6_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram397_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram398_run box27031_6_gram398_left_eq box27031_6_gram398_right_eq box27031_6_gram399_checked box27031_6_gram400_checked

private def box27031_6_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram397_right.bind (run row27031Orientation.signs 3 0x9041a270a430))).map Grid.toRows)
private def box27031_6_gram401_run0 : Option (Grid 12) := box27031_6_gram401_run0Rows.map Grid.ofRows
private theorem box27031_6_gram401_run0_eq : (box27031_6_gram397_right.bind (run row27031Orientation.signs 3 0x9041a270a430)) = box27031_6_gram401_run0 := by decide +kernel

private theorem box27031_6_gram401_run : box27031_6_gram397_right.bind (run row27031Orientation.signs 3 0x9041a270a430) = box27031_6_gram401_run0 :=
  box27031_6_gram401_run0_eq

private def box27031_6_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram401_run0 0 0 4 7 (-183085206186910) false).map Grid.toRows)
private def box27031_6_gram401_left : Option (Grid 12) := box27031_6_gram401_leftRows.map Grid.ofRows
private theorem box27031_6_gram401_left_eq : splitChild? row27031Orientation.signs box27031_6_gram401_run0 0 0 4 7 (-183085206186910) false = box27031_6_gram401_left := by decide +kernel

private def box27031_6_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram401_run0 0 0 4 7 (-183085206186910) true).map Grid.toRows)
private def box27031_6_gram401_right : Option (Grid 12) := box27031_6_gram401_rightRows.map Grid.ofRows
private theorem box27031_6_gram401_right_eq : splitChild? row27031Orientation.signs box27031_6_gram401_run0 0 0 4 7 (-183085206186910) true = box27031_6_gram401_right := by decide +kernel

private def box27031_6_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram401_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_6_gram402_run0 : Option (Grid 12) := box27031_6_gram402_run0Rows.map Grid.ofRows
private theorem box27031_6_gram402_run0_eq : (box27031_6_gram401_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_6_gram402_run0 := by decide +kernel

private theorem box27031_6_gram402_run : box27031_6_gram401_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_6_gram402_run0 :=
  box27031_6_gram402_run0_eq

def box27031_6_gram402 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_6_gram402_checked : box27031_6_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram401_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram402_run (by decide +kernel)

private def box27031_6_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram401_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_6_gram403_run0 : Option (Grid 12) := box27031_6_gram403_run0Rows.map Grid.ofRows
private theorem box27031_6_gram403_run0_eq : (box27031_6_gram401_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_6_gram403_run0 := by decide +kernel

private theorem box27031_6_gram403_run : box27031_6_gram401_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_6_gram403_run0 :=
  box27031_6_gram403_run0_eq

def box27031_6_gram403 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_6_gram403_checked : box27031_6_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram401_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram403_run (by decide +kernel)

def box27031_6_gram401 : Tree 12 := .split 3 0x9041a270a430 4 7 (-183085206186910) box27031_6_gram402 box27031_6_gram403
private theorem box27031_6_gram401_checked : box27031_6_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram397_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram401_run box27031_6_gram401_left_eq box27031_6_gram401_right_eq box27031_6_gram402_checked box27031_6_gram403_checked

def box27031_6_gram397 : Tree 12 := .split 3 0x917490727140 0 10 (6481630627068) box27031_6_gram398 box27031_6_gram401
private theorem box27031_6_gram397_checked : box27031_6_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram396_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram397_run box27031_6_gram397_left_eq box27031_6_gram397_right_eq box27031_6_gram398_checked box27031_6_gram401_checked

private def box27031_6_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram396_right.bind (run row27031Orientation.signs 7 0x70a2a470a27090a7a97470a2a470))).map Grid.toRows)
private def box27031_6_gram404_run0 : Option (Grid 12) := box27031_6_gram404_run0Rows.map Grid.ofRows
private theorem box27031_6_gram404_run0_eq : (box27031_6_gram396_right.bind (run row27031Orientation.signs 7 0x70a2a470a27090a7a97470a2a470)) = box27031_6_gram404_run0 := by decide +kernel

private theorem box27031_6_gram404_run : box27031_6_gram396_right.bind (run row27031Orientation.signs 7 0x70a2a470a27090a7a97470a2a470) = box27031_6_gram404_run0 :=
  box27031_6_gram404_run0_eq

private def box27031_6_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram404_run0 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram404_left : Option (Grid 12) := box27031_6_gram404_leftRows.map Grid.ofRows
private theorem box27031_6_gram404_left_eq : splitChild? row27031Orientation.signs box27031_6_gram404_run0 0 0 0 10 (6481630627068) false = box27031_6_gram404_left := by decide +kernel

private def box27031_6_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram404_run0 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram404_right : Option (Grid 12) := box27031_6_gram404_rightRows.map Grid.ofRows
private theorem box27031_6_gram404_right_eq : splitChild? row27031Orientation.signs box27031_6_gram404_run0 0 0 0 10 (6481630627068) true = box27031_6_gram404_right := by decide +kernel

private def box27031_6_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram404_left.bind (run row27031Orientation.signs 10 0xa940a42042979072924090a4a97442a0a270a430))).map Grid.toRows)
private def box27031_6_gram405_run0 : Option (Grid 12) := box27031_6_gram405_run0Rows.map Grid.ofRows
private theorem box27031_6_gram405_run0_eq : (box27031_6_gram404_left.bind (run row27031Orientation.signs 10 0xa940a42042979072924090a4a97442a0a270a430)) = box27031_6_gram405_run0 := by decide +kernel

private theorem box27031_6_gram405_run : box27031_6_gram404_left.bind (run row27031Orientation.signs 10 0xa940a42042979072924090a4a97442a0a270a430) = box27031_6_gram405_run0 :=
  box27031_6_gram405_run0_eq

def box27031_6_gram405 : Tree 12 := .close 10 0xa940a42042979072924090a4a97442a0a270a430
private theorem box27031_6_gram405_checked : box27031_6_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram404_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram405_run (by decide +kernel)

private def box27031_6_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram404_right.bind (run row27031Orientation.signs 7 0x907292a790a4a974a470a270a430))).map Grid.toRows)
private def box27031_6_gram406_run0 : Option (Grid 12) := box27031_6_gram406_run0Rows.map Grid.ofRows
private theorem box27031_6_gram406_run0_eq : (box27031_6_gram404_right.bind (run row27031Orientation.signs 7 0x907292a790a4a974a470a270a430)) = box27031_6_gram406_run0 := by decide +kernel

private theorem box27031_6_gram406_run : box27031_6_gram404_right.bind (run row27031Orientation.signs 7 0x907292a790a4a974a470a270a430) = box27031_6_gram406_run0 :=
  box27031_6_gram406_run0_eq

def box27031_6_gram406 : Tree 12 := .close 7 0x907292a790a4a974a470a270a430
private theorem box27031_6_gram406_checked : box27031_6_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram404_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram406_run (by decide +kernel)

def box27031_6_gram404 : Tree 12 := .split 7 0x70a2a470a27090a7a97470a2a470 0 10 (6481630627068) box27031_6_gram405 box27031_6_gram406
private theorem box27031_6_gram404_checked : box27031_6_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram396_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram404_run box27031_6_gram404_left_eq box27031_6_gram404_right_eq box27031_6_gram405_checked box27031_6_gram406_checked

def box27031_6_gram396 : Tree 12 := .split 3 0x42a7a4977194 0 7 (120568026758399) box27031_6_gram397 box27031_6_gram404
private theorem box27031_6_gram396_checked : box27031_6_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram395_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram396_run box27031_6_gram396_left_eq box27031_6_gram396_right_eq box27031_6_gram397_checked box27031_6_gram404_checked

private theorem box27031_6_gram407_run : box27031_6_gram395_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram395_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram395_right

private def box27031_6_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram395_right 0 0 0 7 (120568026758399) false).map Grid.toRows)
private def box27031_6_gram407_left : Option (Grid 12) := box27031_6_gram407_leftRows.map Grid.ofRows
private theorem box27031_6_gram407_left_eq : splitChild? row27031Orientation.signs box27031_6_gram395_right 0 0 0 7 (120568026758399) false = box27031_6_gram407_left := by decide +kernel

private def box27031_6_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram395_right 0 0 0 7 (120568026758399) true).map Grid.toRows)
private def box27031_6_gram407_right : Option (Grid 12) := box27031_6_gram407_rightRows.map Grid.ofRows
private theorem box27031_6_gram407_right_eq : splitChild? row27031Orientation.signs box27031_6_gram395_right 0 0 0 7 (120568026758399) true = box27031_6_gram407_right := by decide +kernel

private def box27031_6_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram407_left.bind (run row27031Orientation.signs 6 0x917471407130907273a07340))).map Grid.toRows)
private def box27031_6_gram408_run0 : Option (Grid 12) := box27031_6_gram408_run0Rows.map Grid.ofRows
private theorem box27031_6_gram408_run0_eq : (box27031_6_gram407_left.bind (run row27031Orientation.signs 6 0x917471407130907273a07340)) = box27031_6_gram408_run0 := by decide +kernel

private theorem box27031_6_gram408_run : box27031_6_gram407_left.bind (run row27031Orientation.signs 6 0x917471407130907273a07340) = box27031_6_gram408_run0 :=
  box27031_6_gram408_run0_eq

private def box27031_6_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram408_run0 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram408_left : Option (Grid 12) := box27031_6_gram408_leftRows.map Grid.ofRows
private theorem box27031_6_gram408_left_eq : splitChild? row27031Orientation.signs box27031_6_gram408_run0 0 0 0 10 (6481630627068) false = box27031_6_gram408_left := by decide +kernel

private def box27031_6_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram408_run0 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram408_right : Option (Grid 12) := box27031_6_gram408_rightRows.map Grid.ofRows
private theorem box27031_6_gram408_right_eq : splitChild? row27031Orientation.signs box27031_6_gram408_run0 0 0 0 10 (6481630627068) true = box27031_6_gram408_right := by decide +kernel

private def box27031_6_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram408_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_6_gram409_run0 : Option (Grid 12) := box27031_6_gram409_run0Rows.map Grid.ofRows
private theorem box27031_6_gram409_run0_eq : (box27031_6_gram408_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270)) = box27031_6_gram409_run0 := by decide +kernel

private theorem box27031_6_gram409_run : box27031_6_gram408_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270) = box27031_6_gram409_run0 :=
  box27031_6_gram409_run0_eq

def box27031_6_gram409 : Tree 12 := .close 9 0x7420429792a1a97121a0a14042a0a470a270
private theorem box27031_6_gram409_checked : box27031_6_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram408_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram409_run (by decide +kernel)

private def box27031_6_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram408_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_6_gram410_run0 : Option (Grid 12) := box27031_6_gram410_run0Rows.map Grid.ofRows
private theorem box27031_6_gram410_run0_eq : (box27031_6_gram408_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_6_gram410_run0 := by decide +kernel

private theorem box27031_6_gram410_run : box27031_6_gram408_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_6_gram410_run0 :=
  box27031_6_gram410_run0_eq

private def box27031_6_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram410_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram410_left : Option (Grid 12) := box27031_6_gram410_leftRows.map Grid.ofRows
private theorem box27031_6_gram410_left_eq : splitChild? row27031Orientation.signs box27031_6_gram410_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram410_left := by decide +kernel

private def box27031_6_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram410_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram410_right : Option (Grid 12) := box27031_6_gram410_rightRows.map Grid.ofRows
private theorem box27031_6_gram410_right_eq : splitChild? row27031Orientation.signs box27031_6_gram410_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram410_right := by decide +kernel

private def box27031_6_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram410_left.bind (run row27031Orientation.signs 7 0x907292a0a97090a4a9749071a470))).map Grid.toRows)
private def box27031_6_gram411_run0 : Option (Grid 12) := box27031_6_gram411_run0Rows.map Grid.ofRows
private theorem box27031_6_gram411_run0_eq : (box27031_6_gram410_left.bind (run row27031Orientation.signs 7 0x907292a0a97090a4a9749071a470)) = box27031_6_gram411_run0 := by decide +kernel

private theorem box27031_6_gram411_run : box27031_6_gram410_left.bind (run row27031Orientation.signs 7 0x907292a0a97090a4a9749071a470) = box27031_6_gram411_run0 :=
  box27031_6_gram411_run0_eq

def box27031_6_gram411 : Tree 12 := .close 7 0x907292a0a97090a4a9749071a470
private theorem box27031_6_gram411_checked : box27031_6_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram410_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram411_run (by decide +kernel)

private def box27031_6_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram410_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a9749071a470))).map Grid.toRows)
private def box27031_6_gram412_run0 : Option (Grid 12) := box27031_6_gram412_run0Rows.map Grid.ofRows
private theorem box27031_6_gram412_run0_eq : (box27031_6_gram410_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a9749071a470)) = box27031_6_gram412_run0 := by decide +kernel

private theorem box27031_6_gram412_run : box27031_6_gram410_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a9749071a470) = box27031_6_gram412_run0 :=
  box27031_6_gram412_run0_eq

def box27031_6_gram412 : Tree 12 := .close 7 0x9074907292a790a4a9749071a470
private theorem box27031_6_gram412_checked : box27031_6_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram410_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram412_run (by decide +kernel)

def box27031_6_gram410 : Tree 12 := .split 1 0xa270 4 7 (-136507749586644) box27031_6_gram411 box27031_6_gram412
private theorem box27031_6_gram410_checked : box27031_6_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram408_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram410_run box27031_6_gram410_left_eq box27031_6_gram410_right_eq box27031_6_gram411_checked box27031_6_gram412_checked

def box27031_6_gram408 : Tree 12 := .split 6 0x917471407130907273a07340 0 10 (6481630627068) box27031_6_gram409 box27031_6_gram410
private theorem box27031_6_gram408_checked : box27031_6_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram407_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram408_run box27031_6_gram408_left_eq box27031_6_gram408_right_eq box27031_6_gram409_checked box27031_6_gram410_checked

private def box27031_6_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram407_right.bind (run row27031Orientation.signs 5 0x42303270734070a273a0))).map Grid.toRows)
private def box27031_6_gram413_run0 : Option (Grid 12) := box27031_6_gram413_run0Rows.map Grid.ofRows
private theorem box27031_6_gram413_run0_eq : (box27031_6_gram407_right.bind (run row27031Orientation.signs 5 0x42303270734070a273a0)) = box27031_6_gram413_run0 := by decide +kernel

private theorem box27031_6_gram413_run : box27031_6_gram407_right.bind (run row27031Orientation.signs 5 0x42303270734070a273a0) = box27031_6_gram413_run0 :=
  box27031_6_gram413_run0_eq

private def box27031_6_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram413_run0 0 0 0 10 (6481630627068) false).map Grid.toRows)
private def box27031_6_gram413_left : Option (Grid 12) := box27031_6_gram413_leftRows.map Grid.ofRows
private theorem box27031_6_gram413_left_eq : splitChild? row27031Orientation.signs box27031_6_gram413_run0 0 0 0 10 (6481630627068) false = box27031_6_gram413_left := by decide +kernel

private def box27031_6_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram413_run0 0 0 0 10 (6481630627068) true).map Grid.toRows)
private def box27031_6_gram413_right : Option (Grid 12) := box27031_6_gram413_rightRows.map Grid.ofRows
private theorem box27031_6_gram413_right_eq : splitChild? row27031Orientation.signs box27031_6_gram413_run0 0 0 0 10 (6481630627068) true = box27031_6_gram413_right := by decide +kernel

private def box27031_6_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram413_left.bind (run row27031Orientation.signs 5 0xa270713070a2a270a430))).map Grid.toRows)
private def box27031_6_gram414_run0 : Option (Grid 12) := box27031_6_gram414_run0Rows.map Grid.ofRows
private theorem box27031_6_gram414_run0_eq : (box27031_6_gram413_left.bind (run row27031Orientation.signs 5 0xa270713070a2a270a430)) = box27031_6_gram414_run0 := by decide +kernel

private theorem box27031_6_gram414_run : box27031_6_gram413_left.bind (run row27031Orientation.signs 5 0xa270713070a2a270a430) = box27031_6_gram414_run0 :=
  box27031_6_gram414_run0_eq

private def box27031_6_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram414_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram414_left : Option (Grid 12) := box27031_6_gram414_leftRows.map Grid.ofRows
private theorem box27031_6_gram414_left_eq : splitChild? row27031Orientation.signs box27031_6_gram414_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram414_left := by decide +kernel

private def box27031_6_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram414_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram414_right : Option (Grid 12) := box27031_6_gram414_rightRows.map Grid.ofRows
private theorem box27031_6_gram414_right_eq : splitChild? row27031Orientation.signs box27031_6_gram414_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram414_right := by decide +kernel

private def box27031_6_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram414_left.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470))).map Grid.toRows)
private def box27031_6_gram415_run0 : Option (Grid 12) := box27031_6_gram415_run0Rows.map Grid.ofRows
private theorem box27031_6_gram415_run0_eq : (box27031_6_gram414_left.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470)) = box27031_6_gram415_run0 := by decide +kernel

private theorem box27031_6_gram415_run : box27031_6_gram414_left.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470) = box27031_6_gram415_run0 :=
  box27031_6_gram415_run0_eq

def box27031_6_gram415 : Tree 12 := .close 5 0x429792a7a97442a0a470
private theorem box27031_6_gram415_checked : box27031_6_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram414_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram415_run (by decide +kernel)

private def box27031_6_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram414_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_6_gram416_run0 : Option (Grid 12) := box27031_6_gram416_run0Rows.map Grid.ofRows
private theorem box27031_6_gram416_run0_eq : (box27031_6_gram414_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_6_gram416_run0 := by decide +kernel

private theorem box27031_6_gram416_run : box27031_6_gram414_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_6_gram416_run0 :=
  box27031_6_gram416_run0_eq

def box27031_6_gram416 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_6_gram416_checked : box27031_6_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram414_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram416_run (by decide +kernel)

def box27031_6_gram414 : Tree 12 := .split 5 0xa270713070a2a270a430 4 7 (-136507749586644) box27031_6_gram415 box27031_6_gram416
private theorem box27031_6_gram414_checked : box27031_6_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram413_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram414_run box27031_6_gram414_left_eq box27031_6_gram414_right_eq box27031_6_gram415_checked box27031_6_gram416_checked

private def box27031_6_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram413_right.bind (run row27031Orientation.signs 13 0x7420429770a242a0a27092a770a2a270a97470a2a470a270a430))).map Grid.toRows)
private def box27031_6_gram417_run0 : Option (Grid 12) := box27031_6_gram417_run0Rows.map Grid.ofRows
private theorem box27031_6_gram417_run0_eq : (box27031_6_gram413_right.bind (run row27031Orientation.signs 13 0x7420429770a242a0a27092a770a2a270a97470a2a470a270a430)) = box27031_6_gram417_run0 := by decide +kernel

private theorem box27031_6_gram417_run : box27031_6_gram413_right.bind (run row27031Orientation.signs 13 0x7420429770a242a0a27092a770a2a270a97470a2a470a270a430) = box27031_6_gram417_run0 :=
  box27031_6_gram417_run0_eq

def box27031_6_gram417 : Tree 12 := .close 13 0x7420429770a242a0a27092a770a2a270a97470a2a470a270a430
private theorem box27031_6_gram417_checked : box27031_6_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram413_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram417_run (by decide +kernel)

def box27031_6_gram413 : Tree 12 := .split 5 0x42303270734070a273a0 0 10 (6481630627068) box27031_6_gram414 box27031_6_gram417
private theorem box27031_6_gram413_checked : box27031_6_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram407_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram413_run box27031_6_gram413_left_eq box27031_6_gram413_right_eq box27031_6_gram414_checked box27031_6_gram417_checked

def box27031_6_gram407 : Tree 12 := .split 0 0x0 0 7 (120568026758399) box27031_6_gram408 box27031_6_gram413
private theorem box27031_6_gram407_checked : box27031_6_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram395_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram407_run box27031_6_gram407_left_eq box27031_6_gram407_right_eq box27031_6_gram408_checked box27031_6_gram413_checked

def box27031_6_gram395 : Tree 12 := .split 1 0xa430 4 7 (-159796477886777) box27031_6_gram396 box27031_6_gram407
private theorem box27031_6_gram395_checked : box27031_6_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram394_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram395_run box27031_6_gram395_left_eq box27031_6_gram395_right_eq box27031_6_gram396_checked box27031_6_gram407_checked

private def box27031_6_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram394_right.bind (run row27031Orientation.signs 11 0x7130a12070a2a2707340213070a273a032a0a430a230))).map Grid.toRows)
private def box27031_6_gram418_run0 : Option (Grid 12) := box27031_6_gram418_run0Rows.map Grid.ofRows
private theorem box27031_6_gram418_run0_eq : (box27031_6_gram394_right.bind (run row27031Orientation.signs 11 0x7130a12070a2a2707340213070a273a032a0a430a230)) = box27031_6_gram418_run0 := by decide +kernel

private theorem box27031_6_gram418_run : box27031_6_gram394_right.bind (run row27031Orientation.signs 11 0x7130a12070a2a2707340213070a273a032a0a430a230) = box27031_6_gram418_run0 :=
  box27031_6_gram418_run0_eq

private def box27031_6_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram418_run0 0 0 4 7 (-159796477886777) false).map Grid.toRows)
private def box27031_6_gram418_left : Option (Grid 12) := box27031_6_gram418_leftRows.map Grid.ofRows
private theorem box27031_6_gram418_left_eq : splitChild? row27031Orientation.signs box27031_6_gram418_run0 0 0 4 7 (-159796477886777) false = box27031_6_gram418_left := by decide +kernel

private def box27031_6_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram418_run0 0 0 4 7 (-159796477886777) true).map Grid.toRows)
private def box27031_6_gram418_right : Option (Grid 12) := box27031_6_gram418_rightRows.map Grid.ofRows
private theorem box27031_6_gram418_right_eq : splitChild? row27031Orientation.signs box27031_6_gram418_run0 0 0 4 7 (-159796477886777) true = box27031_6_gram418_right := by decide +kernel

private def box27031_6_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram418_left.bind (run row27031Orientation.signs 25 0xa39793a4935495a393a0a9407340541095a450a470a29072541092a790a450a4a27354a1a340a14090a7a974a47032707340))).map Grid.toRows)
private def box27031_6_gram419_run0 : Option (Grid 12) := box27031_6_gram419_run0Rows.map Grid.ofRows
private theorem box27031_6_gram419_run0_eq : (box27031_6_gram418_left.bind (run row27031Orientation.signs 25 0xa39793a4935495a393a0a9407340541095a450a470a29072541092a790a450a4a27354a1a340a14090a7a974a47032707340)) = box27031_6_gram419_run0 := by decide +kernel

private theorem box27031_6_gram419_run : box27031_6_gram418_left.bind (run row27031Orientation.signs 25 0xa39793a4935495a393a0a9407340541095a450a470a29072541092a790a450a4a27354a1a340a14090a7a974a47032707340) = box27031_6_gram419_run0 :=
  box27031_6_gram419_run0_eq

def box27031_6_gram419 : Tree 12 := .close 25 0xa39793a4935495a393a0a9407340541095a450a470a29072541092a790a450a4a27354a1a340a14090a7a974a47032707340
private theorem box27031_6_gram419_checked : box27031_6_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram418_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram419_run (by decide +kernel)

private def box27031_6_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram418_right.bind (run row27031Orientation.signs 2 0x90419174))).map Grid.toRows)
private def box27031_6_gram420_run0 : Option (Grid 12) := box27031_6_gram420_run0Rows.map Grid.ofRows
private theorem box27031_6_gram420_run0_eq : (box27031_6_gram418_right.bind (run row27031Orientation.signs 2 0x90419174)) = box27031_6_gram420_run0 := by decide +kernel

private theorem box27031_6_gram420_run : box27031_6_gram418_right.bind (run row27031Orientation.signs 2 0x90419174) = box27031_6_gram420_run0 :=
  box27031_6_gram420_run0_eq

private def box27031_6_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram420_run0 0 0 0 10 (53782867319093) false).map Grid.toRows)
private def box27031_6_gram420_left : Option (Grid 12) := box27031_6_gram420_leftRows.map Grid.ofRows
private theorem box27031_6_gram420_left_eq : splitChild? row27031Orientation.signs box27031_6_gram420_run0 0 0 0 10 (53782867319093) false = box27031_6_gram420_left := by decide +kernel

private def box27031_6_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram420_run0 0 0 0 10 (53782867319093) true).map Grid.toRows)
private def box27031_6_gram420_right : Option (Grid 12) := box27031_6_gram420_rightRows.map Grid.ofRows
private theorem box27031_6_gram420_right_eq : splitChild? row27031Orientation.signs box27031_6_gram420_run0 0 0 0 10 (53782867319093) true = box27031_6_gram420_right := by decide +kernel

private def box27031_6_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram420_left.bind (run row27031Orientation.signs 10 0x9341a470a270917470a2a270714070a2a270a430))).map Grid.toRows)
private def box27031_6_gram421_run0 : Option (Grid 12) := box27031_6_gram421_run0Rows.map Grid.ofRows
private theorem box27031_6_gram421_run0_eq : (box27031_6_gram420_left.bind (run row27031Orientation.signs 10 0x9341a470a270917470a2a270714070a2a270a430)) = box27031_6_gram421_run0 := by decide +kernel

private theorem box27031_6_gram421_run : box27031_6_gram420_left.bind (run row27031Orientation.signs 10 0x9341a470a270917470a2a270714070a2a270a430) = box27031_6_gram421_run0 :=
  box27031_6_gram421_run0_eq

private def box27031_6_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram421_run0 0 0 4 7 (-136507749586644) false).map Grid.toRows)
private def box27031_6_gram421_left : Option (Grid 12) := box27031_6_gram421_leftRows.map Grid.ofRows
private theorem box27031_6_gram421_left_eq : splitChild? row27031Orientation.signs box27031_6_gram421_run0 0 0 4 7 (-136507749586644) false = box27031_6_gram421_left := by decide +kernel

private def box27031_6_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram421_run0 0 0 4 7 (-136507749586644) true).map Grid.toRows)
private def box27031_6_gram421_right : Option (Grid 12) := box27031_6_gram421_rightRows.map Grid.ofRows
private theorem box27031_6_gram421_right_eq : splitChild? row27031Orientation.signs box27031_6_gram421_run0 0 0 4 7 (-136507749586644) true = box27031_6_gram421_right := by decide +kernel

private def box27031_6_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram421_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_6_gram422_run0 : Option (Grid 12) := box27031_6_gram422_run0Rows.map Grid.ofRows
private theorem box27031_6_gram422_run0_eq : (box27031_6_gram421_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_6_gram422_run0 := by decide +kernel

private theorem box27031_6_gram422_run : box27031_6_gram421_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_6_gram422_run0 :=
  box27031_6_gram422_run0_eq

def box27031_6_gram422 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_6_gram422_checked : box27031_6_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram421_left = true :=
  Tree.checkToFrom_close_eq box27031_6_gram422_run (by decide +kernel)

private def box27031_6_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram421_right.bind (run row27031Orientation.signs 7 0x90749072903192a790a7a9749174))).map Grid.toRows)
private def box27031_6_gram423_run0 : Option (Grid 12) := box27031_6_gram423_run0Rows.map Grid.ofRows
private theorem box27031_6_gram423_run0_eq : (box27031_6_gram421_right.bind (run row27031Orientation.signs 7 0x90749072903192a790a7a9749174)) = box27031_6_gram423_run0 := by decide +kernel

private theorem box27031_6_gram423_run : box27031_6_gram421_right.bind (run row27031Orientation.signs 7 0x90749072903192a790a7a9749174) = box27031_6_gram423_run0 :=
  box27031_6_gram423_run0_eq

def box27031_6_gram423 : Tree 12 := .close 7 0x90749072903192a790a7a9749174
private theorem box27031_6_gram423_checked : box27031_6_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram421_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram423_run (by decide +kernel)

def box27031_6_gram421 : Tree 12 := .split 10 0x9341a470a270917470a2a270714070a2a270a430 4 7 (-136507749586644) box27031_6_gram422 box27031_6_gram423
private theorem box27031_6_gram421_checked : box27031_6_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram420_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram421_run box27031_6_gram421_left_eq box27031_6_gram421_right_eq box27031_6_gram422_checked box27031_6_gram423_checked

private def box27031_6_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram420_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430))).map Grid.toRows)
private def box27031_6_gram424_run0 : Option (Grid 12) := box27031_6_gram424_run0Rows.map Grid.ofRows
private theorem box27031_6_gram424_run0_eq : (box27031_6_gram420_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430)) = box27031_6_gram424_run0 := by decide +kernel

private theorem box27031_6_gram424_run : box27031_6_gram420_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430) = box27031_6_gram424_run0 :=
  box27031_6_gram424_run0_eq

def box27031_6_gram424 : Tree 12 := .close 10 0x7094907470a2907292a790a4a974a470a270a430
private theorem box27031_6_gram424_checked : box27031_6_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_6_gram424_run (by decide +kernel)

def box27031_6_gram420 : Tree 12 := .split 2 0x90419174 0 10 (53782867319093) box27031_6_gram421 box27031_6_gram424
private theorem box27031_6_gram420_checked : box27031_6_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram418_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram420_run box27031_6_gram420_left_eq box27031_6_gram420_right_eq box27031_6_gram421_checked box27031_6_gram424_checked

def box27031_6_gram418 : Tree 12 := .split 11 0x7130a12070a2a2707340213070a273a032a0a430a230 4 7 (-159796477886777) box27031_6_gram419 box27031_6_gram420
private theorem box27031_6_gram418_checked : box27031_6_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram394_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram418_run box27031_6_gram418_left_eq box27031_6_gram418_right_eq box27031_6_gram419_checked box27031_6_gram420_checked

def box27031_6_gram394 : Tree 12 := .split 0 0x0 0 10 (30132248973081) box27031_6_gram395 box27031_6_gram418
private theorem box27031_6_gram394_checked : box27031_6_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram358_right = true :=
  Tree.checkToFrom_split_eq box27031_6_gram394_run box27031_6_gram394_left_eq box27031_6_gram394_right_eq box27031_6_gram395_checked box27031_6_gram418_checked

def box27031_6_gram358 : Tree 12 := .split 1 0xa497 0 7 (87513890605758) box27031_6_gram359 box27031_6_gram394
theorem box27031_6_gram358_checked : box27031_6_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_6_gram357_left = true :=
  Tree.checkToFrom_split_eq box27031_6_gram358_run box27031_6_gram358_left_eq box27031_6_gram358_right_eq box27031_6_gram359_checked box27031_6_gram394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
