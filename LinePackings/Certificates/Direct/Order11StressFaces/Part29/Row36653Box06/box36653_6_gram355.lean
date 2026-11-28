module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_6_gram355_run : box36653_6_gram354_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram354_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram354_left

private def box36653_6_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram354_left 0 0 0 8 (146347924167765) false).map Grid.toRows)
private def box36653_6_gram355_left : Option (Grid 11) := box36653_6_gram355_leftRows.map Grid.ofRows
private theorem box36653_6_gram355_left_eq : splitChild? row36653Orientation.signs box36653_6_gram354_left 0 0 0 8 (146347924167765) false = box36653_6_gram355_left := by decide +kernel

private def box36653_6_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram354_left 0 0 0 8 (146347924167765) true).map Grid.toRows)
private def box36653_6_gram355_right : Option (Grid 11) := box36653_6_gram355_rightRows.map Grid.ofRows
private theorem box36653_6_gram355_right_eq : splitChild? row36653Orientation.signs box36653_6_gram354_left 0 0 0 8 (146347924167765) true = box36653_6_gram355_right := by decide +kernel

private theorem box36653_6_gram356_run : box36653_6_gram355_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram355_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram355_left

private def box36653_6_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram355_left 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram356_left : Option (Grid 11) := box36653_6_gram356_leftRows.map Grid.ofRows
private theorem box36653_6_gram356_left_eq : splitChild? row36653Orientation.signs box36653_6_gram355_left 0 0 5 8 (-44590193718658) false = box36653_6_gram356_left := by decide +kernel

private def box36653_6_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram355_left 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram356_right : Option (Grid 11) := box36653_6_gram356_rightRows.map Grid.ofRows
private theorem box36653_6_gram356_right_eq : splitChild? row36653Orientation.signs box36653_6_gram355_left 0 0 5 8 (-44590193718658) true = box36653_6_gram356_right := by decide +kernel

private def box36653_6_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram356_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_6_gram357_run0 : Option (Grid 11) := box36653_6_gram357_run0Rows.map Grid.ofRows
private theorem box36653_6_gram357_run0_eq : (box36653_6_gram356_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_6_gram357_run0 := by decide +kernel

private theorem box36653_6_gram357_run : box36653_6_gram356_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_6_gram357_run0 :=
  box36653_6_gram357_run0_eq

private def box36653_6_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram357_run0 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram357_left : Option (Grid 11) := box36653_6_gram357_leftRows.map Grid.ofRows
private theorem box36653_6_gram357_left_eq : splitChild? row36653Orientation.signs box36653_6_gram357_run0 0 0 0 5 (120908491555488) false = box36653_6_gram357_left := by decide +kernel

private def box36653_6_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram357_run0 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram357_right : Option (Grid 11) := box36653_6_gram357_rightRows.map Grid.ofRows
private theorem box36653_6_gram357_right_eq : splitChild? row36653Orientation.signs box36653_6_gram357_run0 0 0 0 5 (120908491555488) true = box36653_6_gram357_right := by decide +kernel

private theorem box36653_6_gram358_run : box36653_6_gram357_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram357_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram357_left

private def box36653_6_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram357_left 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram358_left : Option (Grid 11) := box36653_6_gram358_leftRows.map Grid.ofRows
private theorem box36653_6_gram358_left_eq : splitChild? row36653Orientation.signs box36653_6_gram357_left 0 0 0 8 (120908491555488) false = box36653_6_gram358_left := by decide +kernel

private def box36653_6_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram357_left 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram358_right : Option (Grid 11) := box36653_6_gram358_rightRows.map Grid.ofRows
private theorem box36653_6_gram358_right_eq : splitChild? row36653Orientation.signs box36653_6_gram357_left 0 0 0 8 (120908491555488) true = box36653_6_gram358_right := by decide +kernel

private def box36653_6_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram358_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_6_gram359_run0 : Option (Grid 11) := box36653_6_gram359_run0Rows.map Grid.ofRows
private theorem box36653_6_gram359_run0_eq : (box36653_6_gram358_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_6_gram359_run0 := by decide +kernel

private theorem box36653_6_gram359_run : box36653_6_gram358_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_6_gram359_run0 :=
  box36653_6_gram359_run0_eq

private def box36653_6_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram359_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram359_left : Option (Grid 11) := box36653_6_gram359_leftRows.map Grid.ofRows
private theorem box36653_6_gram359_left_eq : splitChild? row36653Orientation.signs box36653_6_gram359_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram359_left := by decide +kernel

private def box36653_6_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram359_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram359_right : Option (Grid 11) := box36653_6_gram359_rightRows.map Grid.ofRows
private theorem box36653_6_gram359_right_eq : splitChild? row36653Orientation.signs box36653_6_gram359_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram359_right := by decide +kernel

private def box36653_6_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram359_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_6_gram360_run0 : Option (Grid 11) := box36653_6_gram360_run0Rows.map Grid.ofRows
private theorem box36653_6_gram360_run0_eq : (box36653_6_gram359_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_6_gram360_run0 := by decide +kernel

private theorem box36653_6_gram360_run : box36653_6_gram359_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_6_gram360_run0 :=
  box36653_6_gram360_run0_eq

def box36653_6_gram360 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_6_gram360_checked : box36653_6_gram360.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram359_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram360_run (by decide +kernel)

private def box36653_6_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram359_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_6_gram361_run0 : Option (Grid 11) := box36653_6_gram361_run0Rows.map Grid.ofRows
private theorem box36653_6_gram361_run0_eq : (box36653_6_gram359_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_6_gram361_run0 := by decide +kernel

private theorem box36653_6_gram361_run : box36653_6_gram359_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_6_gram361_run0 :=
  box36653_6_gram361_run0_eq

def box36653_6_gram361 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_6_gram361_checked : box36653_6_gram361.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram359_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram361_run (by decide +kernel)

def box36653_6_gram359 : Tree 11 := .split 3 0x531031808150 5 8 (-70029626330935) box36653_6_gram360 box36653_6_gram361
private theorem box36653_6_gram359_checked : box36653_6_gram359.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram358_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram359_run box36653_6_gram359_left_eq box36653_6_gram359_right_eq box36653_6_gram360_checked box36653_6_gram361_checked

private def box36653_6_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram358_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_6_gram362_run0 : Option (Grid 11) := box36653_6_gram362_run0Rows.map Grid.ofRows
private theorem box36653_6_gram362_run0_eq : (box36653_6_gram358_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_6_gram362_run0 := by decide +kernel

private theorem box36653_6_gram362_run : box36653_6_gram358_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_6_gram362_run0 :=
  box36653_6_gram362_run0_eq

private def box36653_6_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram362_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram362_left : Option (Grid 11) := box36653_6_gram362_leftRows.map Grid.ofRows
private theorem box36653_6_gram362_left_eq : splitChild? row36653Orientation.signs box36653_6_gram362_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram362_left := by decide +kernel

private def box36653_6_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram362_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram362_right : Option (Grid 11) := box36653_6_gram362_rightRows.map Grid.ofRows
private theorem box36653_6_gram362_right_eq : splitChild? row36653Orientation.signs box36653_6_gram362_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram362_right := by decide +kernel

private def box36653_6_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram362_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3855083538053a8a38550835380))).map Grid.toRows)
private def box36653_6_gram363_run0 : Option (Grid 11) := box36653_6_gram363_run0Rows.map Grid.ofRows
private theorem box36653_6_gram363_run0_eq : (box36653_6_gram362_left.bind (run row36653Orientation.signs 8 0x8350853053a8a3855083538053a8a38550835380)) = box36653_6_gram363_run0 := by decide +kernel

private def box36653_6_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram363_run0.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_6_gram363_run8 : Option (Grid 11) := box36653_6_gram363_run8Rows.map Grid.ofRows
private theorem box36653_6_gram363_run8_eq : (box36653_6_gram363_run0.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_6_gram363_run8 := by decide +kernel

private theorem box36653_6_gram363_run : box36653_6_gram362_left.bind (run row36653Orientation.signs 10 0x8350853053a8a3855083538053a8a38550835380) = box36653_6_gram363_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a3855083538053a8a38550835380 box36653_6_gram363_run0_eq (box36653_6_gram363_run8_eq)

def box36653_6_gram363 : Tree 11 := .close 10 0x8350853053a8a3855083538053a8a38550835380
private theorem box36653_6_gram363_checked : box36653_6_gram363.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram362_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram363_run (by decide +kernel)

private def box36653_6_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram362_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_6_gram364_run0 : Option (Grid 11) := box36653_6_gram364_run0Rows.map Grid.ofRows
private theorem box36653_6_gram364_run0_eq : (box36653_6_gram362_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_6_gram364_run0 := by decide +kernel

private theorem box36653_6_gram364_run : box36653_6_gram362_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_6_gram364_run0 :=
  box36653_6_gram364_run0_eq

def box36653_6_gram364 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_6_gram364_checked : box36653_6_gram364.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram362_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram364_run (by decide +kernel)

def box36653_6_gram362 : Tree 11 := .split 2 0x53103180 5 8 (-70029626330935) box36653_6_gram363 box36653_6_gram364
private theorem box36653_6_gram362_checked : box36653_6_gram362.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram358_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram362_run box36653_6_gram362_left_eq box36653_6_gram362_right_eq box36653_6_gram363_checked box36653_6_gram364_checked

def box36653_6_gram358 : Tree 11 := .split 0 0x0 0 8 (120908491555488) box36653_6_gram359 box36653_6_gram362
private theorem box36653_6_gram358_checked : box36653_6_gram358.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram357_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram358_run box36653_6_gram358_left_eq box36653_6_gram358_right_eq box36653_6_gram359_checked box36653_6_gram362_checked

private def box36653_6_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram357_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_6_gram365_run0 : Option (Grid 11) := box36653_6_gram365_run0Rows.map Grid.ofRows
private theorem box36653_6_gram365_run0_eq : (box36653_6_gram357_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_6_gram365_run0 := by decide +kernel

private theorem box36653_6_gram365_run : box36653_6_gram357_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_6_gram365_run0 :=
  box36653_6_gram365_run0_eq

private def box36653_6_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram365_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram365_left : Option (Grid 11) := box36653_6_gram365_leftRows.map Grid.ofRows
private theorem box36653_6_gram365_left_eq : splitChild? row36653Orientation.signs box36653_6_gram365_run0 0 0 0 8 (120908491555488) false = box36653_6_gram365_left := by decide +kernel

private def box36653_6_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram365_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram365_right : Option (Grid 11) := box36653_6_gram365_rightRows.map Grid.ofRows
private theorem box36653_6_gram365_right_eq : splitChild? row36653Orientation.signs box36653_6_gram365_run0 0 0 0 8 (120908491555488) true = box36653_6_gram365_right := by decide +kernel

private def box36653_6_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram365_left.bind (run row36653Orientation.signs 6 0x5310a384a083438031808150))).map Grid.toRows)
private def box36653_6_gram366_run0 : Option (Grid 11) := box36653_6_gram366_run0Rows.map Grid.ofRows
private theorem box36653_6_gram366_run0_eq : (box36653_6_gram365_left.bind (run row36653Orientation.signs 6 0x5310a384a083438031808150)) = box36653_6_gram366_run0 := by decide +kernel

private theorem box36653_6_gram366_run : box36653_6_gram365_left.bind (run row36653Orientation.signs 6 0x5310a384a083438031808150) = box36653_6_gram366_run0 :=
  box36653_6_gram366_run0_eq

private def box36653_6_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram366_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram366_left : Option (Grid 11) := box36653_6_gram366_leftRows.map Grid.ofRows
private theorem box36653_6_gram366_left_eq : splitChild? row36653Orientation.signs box36653_6_gram366_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram366_left := by decide +kernel

private def box36653_6_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram366_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram366_right : Option (Grid 11) := box36653_6_gram366_rightRows.map Grid.ofRows
private theorem box36653_6_gram366_right_eq : splitChild? row36653Orientation.signs box36653_6_gram366_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram366_right := by decide +kernel

private def box36653_6_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram366_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_6_gram367_run0 : Option (Grid 11) := box36653_6_gram367_run0Rows.map Grid.ofRows
private theorem box36653_6_gram367_run0_eq : (box36653_6_gram366_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_6_gram367_run0 := by decide +kernel

private theorem box36653_6_gram367_run : box36653_6_gram366_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_6_gram367_run0 :=
  box36653_6_gram367_run0_eq

private def box36653_6_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram367_run0 0 0 0 5 (133628207861626) false).map Grid.toRows)
private def box36653_6_gram367_left : Option (Grid 11) := box36653_6_gram367_leftRows.map Grid.ofRows
private theorem box36653_6_gram367_left_eq : splitChild? row36653Orientation.signs box36653_6_gram367_run0 0 0 0 5 (133628207861626) false = box36653_6_gram367_left := by decide +kernel

private def box36653_6_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram367_run0 0 0 0 5 (133628207861626) true).map Grid.toRows)
private def box36653_6_gram367_right : Option (Grid 11) := box36653_6_gram367_rightRows.map Grid.ofRows
private theorem box36653_6_gram367_right_eq : splitChild? row36653Orientation.signs box36653_6_gram367_run0 0 0 0 5 (133628207861626) true = box36653_6_gram367_right := by decide +kernel

private def box36653_6_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram367_left.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_6_gram368_run0 : Option (Grid 11) := box36653_6_gram368_run0Rows.map Grid.ofRows
private theorem box36653_6_gram368_run0_eq : (box36653_6_gram367_left.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_6_gram368_run0 := by decide +kernel

private theorem box36653_6_gram368_run : box36653_6_gram367_left.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_6_gram368_run0 :=
  box36653_6_gram368_run0_eq

def box36653_6_gram368 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_6_gram368_checked : box36653_6_gram368.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram367_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram368_run (by decide +kernel)

private def box36653_6_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram367_right.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150))).map Grid.toRows)
private def box36653_6_gram369_run0 : Option (Grid 11) := box36653_6_gram369_run0Rows.map Grid.ofRows
private theorem box36653_6_gram369_run0_eq : (box36653_6_gram367_right.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150)) = box36653_6_gram369_run0 := by decide +kernel

private theorem box36653_6_gram369_run : box36653_6_gram367_right.bind (run row36653Orientation.signs 6 0xa083a340a085a05240818150) = box36653_6_gram369_run0 :=
  box36653_6_gram369_run0_eq

def box36653_6_gram369 : Tree 11 := .close 6 0xa083a340a085a05240818150
private theorem box36653_6_gram369_checked : box36653_6_gram369.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram367_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram369_run (by decide +kernel)

def box36653_6_gram367 : Tree 11 := .split 2 0xa2858250 0 5 (133628207861626) box36653_6_gram368 box36653_6_gram369
private theorem box36653_6_gram367_checked : box36653_6_gram367.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram366_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram367_run box36653_6_gram367_left_eq box36653_6_gram367_right_eq box36653_6_gram368_checked box36653_6_gram369_checked

private def box36653_6_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram366_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380))).map Grid.toRows)
private def box36653_6_gram370_run0 : Option (Grid 11) := box36653_6_gram370_run0Rows.map Grid.ofRows
private theorem box36653_6_gram370_run0_eq : (box36653_6_gram366_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380)) = box36653_6_gram370_run0 := by decide +kernel

private theorem box36653_6_gram370_run : box36653_6_gram366_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380) = box36653_6_gram370_run0 :=
  box36653_6_gram370_run0_eq

def box36653_6_gram370 : Tree 11 := .close 7 0x853053a8a3844380405154805380
private theorem box36653_6_gram370_checked : box36653_6_gram370.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram366_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram370_run (by decide +kernel)

def box36653_6_gram366 : Tree 11 := .split 6 0x5310a384a083438031808150 5 8 (-70029626330935) box36653_6_gram367 box36653_6_gram370
private theorem box36653_6_gram366_checked : box36653_6_gram366.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram365_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram366_run box36653_6_gram366_left_eq box36653_6_gram366_right_eq box36653_6_gram367_checked box36653_6_gram370_checked

private def box36653_6_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram365_right.bind (run row36653Orientation.signs 5 0xa3844380531040833180))).map Grid.toRows)
private def box36653_6_gram371_run0 : Option (Grid 11) := box36653_6_gram371_run0Rows.map Grid.ofRows
private theorem box36653_6_gram371_run0_eq : (box36653_6_gram365_right.bind (run row36653Orientation.signs 5 0xa3844380531040833180)) = box36653_6_gram371_run0 := by decide +kernel

private theorem box36653_6_gram371_run : box36653_6_gram365_right.bind (run row36653Orientation.signs 5 0xa3844380531040833180) = box36653_6_gram371_run0 :=
  box36653_6_gram371_run0_eq

private def box36653_6_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram371_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram371_left : Option (Grid 11) := box36653_6_gram371_leftRows.map Grid.ofRows
private theorem box36653_6_gram371_left_eq : splitChild? row36653Orientation.signs box36653_6_gram371_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram371_left := by decide +kernel

private def box36653_6_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram371_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram371_right : Option (Grid 11) := box36653_6_gram371_rightRows.map Grid.ofRows
private theorem box36653_6_gram371_right_eq : splitChild? row36653Orientation.signs box36653_6_gram371_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram371_right := by decide +kernel

private def box36653_6_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram371_left.bind (run row36653Orientation.signs 4 0x321053a831808150))).map Grid.toRows)
private def box36653_6_gram372_run0 : Option (Grid 11) := box36653_6_gram372_run0Rows.map Grid.ofRows
private theorem box36653_6_gram372_run0_eq : (box36653_6_gram371_left.bind (run row36653Orientation.signs 4 0x321053a831808150)) = box36653_6_gram372_run0 := by decide +kernel

private theorem box36653_6_gram372_run : box36653_6_gram371_left.bind (run row36653Orientation.signs 4 0x321053a831808150) = box36653_6_gram372_run0 :=
  box36653_6_gram372_run0_eq

private def box36653_6_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram372_run0 0 0 0 5 (133628207861626) false).map Grid.toRows)
private def box36653_6_gram372_left : Option (Grid 11) := box36653_6_gram372_leftRows.map Grid.ofRows
private theorem box36653_6_gram372_left_eq : splitChild? row36653Orientation.signs box36653_6_gram372_run0 0 0 0 5 (133628207861626) false = box36653_6_gram372_left := by decide +kernel

private def box36653_6_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram372_run0 0 0 0 5 (133628207861626) true).map Grid.toRows)
private def box36653_6_gram372_right : Option (Grid 11) := box36653_6_gram372_rightRows.map Grid.ofRows
private theorem box36653_6_gram372_right_eq : splitChild? row36653Orientation.signs box36653_6_gram372_run0 0 0 0 5 (133628207861626) true = box36653_6_gram372_right := by decide +kernel

private def box36653_6_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram372_left.bind (run row36653Orientation.signs 3 0x805353805320))).map Grid.toRows)
private def box36653_6_gram373_run0 : Option (Grid 11) := box36653_6_gram373_run0Rows.map Grid.ofRows
private theorem box36653_6_gram373_run0_eq : (box36653_6_gram372_left.bind (run row36653Orientation.signs 3 0x805353805320)) = box36653_6_gram373_run0 := by decide +kernel

private theorem box36653_6_gram373_run : box36653_6_gram372_left.bind (run row36653Orientation.signs 3 0x805353805320) = box36653_6_gram373_run0 :=
  box36653_6_gram373_run0_eq

def box36653_6_gram373 : Tree 11 := .close 3 0x805353805320
private theorem box36653_6_gram373_checked : box36653_6_gram373.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram372_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram373_run (by decide +kernel)

private def box36653_6_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram372_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380532054103210405131808150))).map Grid.toRows)
private def box36653_6_gram374_run0 : Option (Grid 11) := box36653_6_gram374_run0Rows.map Grid.ofRows
private theorem box36653_6_gram374_run0_eq : (box36653_6_gram372_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380532054103210405131808150)) = box36653_6_gram374_run0 := by decide +kernel

private def box36653_6_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram374_run0.bind (run row36653Orientation.signs 3 0x853053a8a354))).map Grid.toRows)
private def box36653_6_gram374_run8 : Option (Grid 11) := box36653_6_gram374_run8Rows.map Grid.ofRows
private theorem box36653_6_gram374_run8_eq : (box36653_6_gram374_run0.bind (run row36653Orientation.signs 3 0x853053a8a354)) = box36653_6_gram374_run8 := by decide +kernel

private theorem box36653_6_gram374_run : box36653_6_gram372_right.bind (run row36653Orientation.signs 11 0x853053a8a35454315380532054103210405131808150) = box36653_6_gram374_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a35454315380532054103210405131808150 box36653_6_gram374_run0_eq (box36653_6_gram374_run8_eq)

def box36653_6_gram374 : Tree 11 := .close 11 0x853053a8a35454315380532054103210405131808150
private theorem box36653_6_gram374_checked : box36653_6_gram374.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram372_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram374_run (by decide +kernel)

def box36653_6_gram372 : Tree 11 := .split 4 0x321053a831808150 0 5 (133628207861626) box36653_6_gram373 box36653_6_gram374
private theorem box36653_6_gram372_checked : box36653_6_gram372.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram371_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram372_run box36653_6_gram372_left_eq box36653_6_gram372_right_eq box36653_6_gram373_checked box36653_6_gram374_checked

private def box36653_6_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram371_right.bind (run row36653Orientation.signs 6 0x508380535380853053a85380))).map Grid.toRows)
private def box36653_6_gram375_run0 : Option (Grid 11) := box36653_6_gram375_run0Rows.map Grid.ofRows
private theorem box36653_6_gram375_run0_eq : (box36653_6_gram371_right.bind (run row36653Orientation.signs 6 0x508380535380853053a85380)) = box36653_6_gram375_run0 := by decide +kernel

private theorem box36653_6_gram375_run : box36653_6_gram371_right.bind (run row36653Orientation.signs 6 0x508380535380853053a85380) = box36653_6_gram375_run0 :=
  box36653_6_gram375_run0_eq

def box36653_6_gram375 : Tree 11 := .close 6 0x508380535380853053a85380
private theorem box36653_6_gram375_checked : box36653_6_gram375.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram371_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram375_run (by decide +kernel)

def box36653_6_gram371 : Tree 11 := .split 5 0xa3844380531040833180 5 8 (-70029626330935) box36653_6_gram372 box36653_6_gram375
private theorem box36653_6_gram371_checked : box36653_6_gram371.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram365_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram371_run box36653_6_gram371_left_eq box36653_6_gram371_right_eq box36653_6_gram372_checked box36653_6_gram375_checked

def box36653_6_gram365 : Tree 11 := .split 2 0x40512150 0 8 (120908491555488) box36653_6_gram366 box36653_6_gram371
private theorem box36653_6_gram365_checked : box36653_6_gram365.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram357_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram365_run box36653_6_gram365_left_eq box36653_6_gram365_right_eq box36653_6_gram366_checked box36653_6_gram371_checked

def box36653_6_gram357 : Tree 11 := .split 1 0x53a8 0 5 (120908491555488) box36653_6_gram358 box36653_6_gram365
private theorem box36653_6_gram357_checked : box36653_6_gram357.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram356_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram357_run box36653_6_gram357_left_eq box36653_6_gram357_right_eq box36653_6_gram358_checked box36653_6_gram365_checked

private theorem box36653_6_gram376_run : box36653_6_gram356_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram356_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram356_right

private def box36653_6_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram356_right 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram376_left : Option (Grid 11) := box36653_6_gram376_leftRows.map Grid.ofRows
private theorem box36653_6_gram376_left_eq : splitChild? row36653Orientation.signs box36653_6_gram356_right 0 0 0 5 (120908491555488) false = box36653_6_gram376_left := by decide +kernel

private def box36653_6_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram356_right 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram376_right : Option (Grid 11) := box36653_6_gram376_rightRows.map Grid.ofRows
private theorem box36653_6_gram376_right_eq : splitChild? row36653Orientation.signs box36653_6_gram356_right 0 0 0 5 (120908491555488) true = box36653_6_gram376_right := by decide +kernel

private def box36653_6_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram376_left.bind (run row36653Orientation.signs 8 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210a185a384a083438081508140a384a052405154804380a2854051548082502150))).map Grid.toRows)
private def box36653_6_gram377_run0 : Option (Grid 11) := box36653_6_gram377_run0Rows.map Grid.ofRows
private theorem box36653_6_gram377_run0_eq : (box36653_6_gram376_left.bind (run row36653Orientation.signs 8 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210a185a384a083438081508140a384a052405154804380a2854051548082502150)) = box36653_6_gram377_run0 := by decide +kernel

private def box36653_6_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram377_run0.bind (run row36653Orientation.signs 8 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210a185a384a083438081508140a384a052))).map Grid.toRows)
private def box36653_6_gram377_run8 : Option (Grid 11) := box36653_6_gram377_run8Rows.map Grid.ofRows
private theorem box36653_6_gram377_run8_eq : (box36653_6_gram377_run0.bind (run row36653Orientation.signs 8 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210a185a384a083438081508140a384a052)) = box36653_6_gram377_run8 := by decide +kernel

private def box36653_6_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram377_run8.bind (run row36653Orientation.signs 8 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210))).map Grid.toRows)
private def box36653_6_gram377_run16 : Option (Grid 11) := box36653_6_gram377_run16Rows.map Grid.ofRows
private theorem box36653_6_gram377_run16_eq : (box36653_6_gram377_run8.bind (run row36653Orientation.signs 8 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210)) = box36653_6_gram377_run16 := by decide +kernel

private def box36653_6_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram377_run16.bind (run row36653Orientation.signs 8 0x4362425154a04380324042864251405164a054a04380a083a052))).map Grid.toRows)
private def box36653_6_gram377_run24 : Option (Grid 11) := box36653_6_gram377_run24Rows.map Grid.ofRows
private theorem box36653_6_gram377_run24_eq : (box36653_6_gram377_run16.bind (run row36653Orientation.signs 8 0x4362425154a04380324042864251405164a054a04380a083a052)) = box36653_6_gram377_run24 := by decide +kernel

private def box36653_6_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram377_run24.bind (run row36653Orientation.signs 5 0x4362425154a043803240))).map Grid.toRows)
private def box36653_6_gram377_run32 : Option (Grid 11) := box36653_6_gram377_run32Rows.map Grid.ofRows
private theorem box36653_6_gram377_run32_eq : (box36653_6_gram377_run24.bind (run row36653Orientation.signs 5 0x4362425154a043803240)) = box36653_6_gram377_run32 := by decide +kernel

private theorem box36653_6_gram377_run : box36653_6_gram376_left.bind (run row36653Orientation.signs 37 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210a185a384a083438081508140a384a052405154804380a2854051548082502150) = box36653_6_gram377_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210a185a384a083438081508140a384a052405154804380a2854051548082502150 box36653_6_gram377_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210a185a384a083438081508140a384a052 box36653_6_gram377_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210 box36653_6_gram377_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x4362425154a04380324042864251405164a054a04380a083a052 box36653_6_gram377_run24_eq (box36653_6_gram377_run32_eq))))

def box36653_6_gram377 : Tree 11 := .close 37 0x4362425154a04380324042864251405164a054a04380a083a052405154a0a340a285a08354a1a3408210a185a384a083438081508140a384a052405154804380a2854051548082502150
private theorem box36653_6_gram377_checked : box36653_6_gram377.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram376_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram377_run (by decide +kernel)

private def box36653_6_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram376_right.bind (run row36653Orientation.signs 5 0xa052a285405182502150))).map Grid.toRows)
private def box36653_6_gram378_run0 : Option (Grid 11) := box36653_6_gram378_run0Rows.map Grid.ofRows
private theorem box36653_6_gram378_run0_eq : (box36653_6_gram376_right.bind (run row36653Orientation.signs 5 0xa052a285405182502150)) = box36653_6_gram378_run0 := by decide +kernel

private theorem box36653_6_gram378_run : box36653_6_gram376_right.bind (run row36653Orientation.signs 5 0xa052a285405182502150) = box36653_6_gram378_run0 :=
  box36653_6_gram378_run0_eq

private def box36653_6_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram378_run0 0 0 0 8 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram378_left : Option (Grid 11) := box36653_6_gram378_leftRows.map Grid.ofRows
private theorem box36653_6_gram378_left_eq : splitChild? row36653Orientation.signs box36653_6_gram378_run0 0 0 0 8 (120908491555488) false = box36653_6_gram378_left := by decide +kernel

private def box36653_6_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram378_run0 0 0 0 8 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram378_right : Option (Grid 11) := box36653_6_gram378_rightRows.map Grid.ofRows
private theorem box36653_6_gram378_right_eq : splitChild? row36653Orientation.signs box36653_6_gram378_run0 0 0 0 8 (120908491555488) true = box36653_6_gram378_right := by decide +kernel

private def box36653_6_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram378_left.bind (run row36653Orientation.signs 8 0x4320326442634251405154a0324042866483a0834380a340a08354a14251405154804380a18082508150))).map Grid.toRows)
private def box36653_6_gram379_run0 : Option (Grid 11) := box36653_6_gram379_run0Rows.map Grid.ofRows
private theorem box36653_6_gram379_run0_eq : (box36653_6_gram378_left.bind (run row36653Orientation.signs 8 0x4320326442634251405154a0324042866483a0834380a340a08354a14251405154804380a18082508150)) = box36653_6_gram379_run0 := by decide +kernel

private def box36653_6_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram379_run0.bind (run row36653Orientation.signs 8 0x4320326442634251405154a0324042866483a0834380a340a083))).map Grid.toRows)
private def box36653_6_gram379_run8 : Option (Grid 11) := box36653_6_gram379_run8Rows.map Grid.ofRows
private theorem box36653_6_gram379_run8_eq : (box36653_6_gram379_run0.bind (run row36653Orientation.signs 8 0x4320326442634251405154a0324042866483a0834380a340a083)) = box36653_6_gram379_run8 := by decide +kernel

private def box36653_6_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram379_run8.bind (run row36653Orientation.signs 5 0x43203264426342514051))).map Grid.toRows)
private def box36653_6_gram379_run16 : Option (Grid 11) := box36653_6_gram379_run16Rows.map Grid.ofRows
private theorem box36653_6_gram379_run16_eq : (box36653_6_gram379_run8.bind (run row36653Orientation.signs 5 0x43203264426342514051)) = box36653_6_gram379_run16 := by decide +kernel

private theorem box36653_6_gram379_run : box36653_6_gram378_left.bind (run row36653Orientation.signs 21 0x4320326442634251405154a0324042866483a0834380a340a08354a14251405154804380a18082508150) = box36653_6_gram379_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x4320326442634251405154a0324042866483a0834380a340a08354a14251405154804380a18082508150 box36653_6_gram379_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x4320326442634251405154a0324042866483a0834380a340a083 box36653_6_gram379_run8_eq (box36653_6_gram379_run16_eq))

def box36653_6_gram379 : Tree 11 := .close 21 0x4320326442634251405154a0324042866483a0834380a340a08354a14251405154804380a18082508150
private theorem box36653_6_gram379_checked : box36653_6_gram379.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram378_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram379_run (by decide +kernel)

private def box36653_6_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram378_right.bind (run row36653Orientation.signs 8 0x6321324031406120421061436043405154a04380428661846483a083405154804380a340a384a083408340814380318082508150))).map Grid.toRows)
private def box36653_6_gram380_run0 : Option (Grid 11) := box36653_6_gram380_run0Rows.map Grid.ofRows
private theorem box36653_6_gram380_run0_eq : (box36653_6_gram378_right.bind (run row36653Orientation.signs 8 0x6321324031406120421061436043405154a04380428661846483a083405154804380a340a384a083408340814380318082508150)) = box36653_6_gram380_run0 := by decide +kernel

private def box36653_6_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram380_run0.bind (run row36653Orientation.signs 8 0x6321324031406120421061436043405154a04380428661846483a083405154804380a340))).map Grid.toRows)
private def box36653_6_gram380_run8 : Option (Grid 11) := box36653_6_gram380_run8Rows.map Grid.ofRows
private theorem box36653_6_gram380_run8_eq : (box36653_6_gram380_run0.bind (run row36653Orientation.signs 8 0x6321324031406120421061436043405154a04380428661846483a083405154804380a340)) = box36653_6_gram380_run8 := by decide +kernel

private def box36653_6_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram380_run8.bind (run row36653Orientation.signs 8 0x6321324031406120421061436043405154a04380))).map Grid.toRows)
private def box36653_6_gram380_run16 : Option (Grid 11) := box36653_6_gram380_run16Rows.map Grid.ofRows
private theorem box36653_6_gram380_run16_eq : (box36653_6_gram380_run8.bind (run row36653Orientation.signs 8 0x6321324031406120421061436043405154a04380)) = box36653_6_gram380_run16 := by decide +kernel

private def box36653_6_gram380_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram380_run16.bind (run row36653Orientation.signs 2 0x63213240))).map Grid.toRows)
private def box36653_6_gram380_run24 : Option (Grid 11) := box36653_6_gram380_run24Rows.map Grid.ofRows
private theorem box36653_6_gram380_run24_eq : (box36653_6_gram380_run16.bind (run row36653Orientation.signs 2 0x63213240)) = box36653_6_gram380_run24 := by decide +kernel

private theorem box36653_6_gram380_run : box36653_6_gram378_right.bind (run row36653Orientation.signs 26 0x6321324031406120421061436043405154a04380428661846483a083405154804380a340a384a083408340814380318082508150) = box36653_6_gram380_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x6321324031406120421061436043405154a04380428661846483a083405154804380a340a384a083408340814380318082508150 box36653_6_gram380_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x6321324031406120421061436043405154a04380428661846483a083405154804380a340 box36653_6_gram380_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x6321324031406120421061436043405154a04380 box36653_6_gram380_run16_eq (box36653_6_gram380_run24_eq)))

def box36653_6_gram380 : Tree 11 := .close 26 0x6321324031406120421061436043405154a04380428661846483a083405154804380a340a384a083408340814380318082508150
private theorem box36653_6_gram380_checked : box36653_6_gram380.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram378_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram380_run (by decide +kernel)

def box36653_6_gram378 : Tree 11 := .split 5 0xa052a285405182502150 0 8 (120908491555488) box36653_6_gram379 box36653_6_gram380
private theorem box36653_6_gram378_checked : box36653_6_gram378.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram376_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram378_run box36653_6_gram378_left_eq box36653_6_gram378_right_eq box36653_6_gram379_checked box36653_6_gram380_checked

def box36653_6_gram376 : Tree 11 := .split 0 0x0 0 5 (120908491555488) box36653_6_gram377 box36653_6_gram378
private theorem box36653_6_gram376_checked : box36653_6_gram376.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram356_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram376_run box36653_6_gram376_left_eq box36653_6_gram376_right_eq box36653_6_gram377_checked box36653_6_gram378_checked

def box36653_6_gram356 : Tree 11 := .split 0 0x0 5 8 (-44590193718658) box36653_6_gram357 box36653_6_gram376
private theorem box36653_6_gram356_checked : box36653_6_gram356.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram355_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram356_run box36653_6_gram356_left_eq box36653_6_gram356_right_eq box36653_6_gram357_checked box36653_6_gram376_checked

private def box36653_6_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram355_right.bind (run row36653Orientation.signs 2 0x40838130))).map Grid.toRows)
private def box36653_6_gram381_run0 : Option (Grid 11) := box36653_6_gram381_run0Rows.map Grid.ofRows
private theorem box36653_6_gram381_run0_eq : (box36653_6_gram355_right.bind (run row36653Orientation.signs 2 0x40838130)) = box36653_6_gram381_run0 := by decide +kernel

private theorem box36653_6_gram381_run : box36653_6_gram355_right.bind (run row36653Orientation.signs 2 0x40838130) = box36653_6_gram381_run0 :=
  box36653_6_gram381_run0_eq

private def box36653_6_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram381_run0 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram381_left : Option (Grid 11) := box36653_6_gram381_leftRows.map Grid.ofRows
private theorem box36653_6_gram381_left_eq : splitChild? row36653Orientation.signs box36653_6_gram381_run0 0 0 5 8 (-44590193718658) false = box36653_6_gram381_left := by decide +kernel

private def box36653_6_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram381_run0 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram381_right : Option (Grid 11) := box36653_6_gram381_rightRows.map Grid.ofRows
private theorem box36653_6_gram381_right_eq : splitChild? row36653Orientation.signs box36653_6_gram381_run0 0 0 5 8 (-44590193718658) true = box36653_6_gram381_right := by decide +kernel

private theorem box36653_6_gram382_run : box36653_6_gram381_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram381_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram381_left

private def box36653_6_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram381_left 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram382_left : Option (Grid 11) := box36653_6_gram382_leftRows.map Grid.ofRows
private theorem box36653_6_gram382_left_eq : splitChild? row36653Orientation.signs box36653_6_gram381_left 0 0 0 5 (120908491555488) false = box36653_6_gram382_left := by decide +kernel

private def box36653_6_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram381_left 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram382_right : Option (Grid 11) := box36653_6_gram382_rightRows.map Grid.ofRows
private theorem box36653_6_gram382_right_eq : splitChild? row36653Orientation.signs box36653_6_gram381_left 0 0 0 5 (120908491555488) true = box36653_6_gram382_right := by decide +kernel

private def box36653_6_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram382_left.bind (run row36653Orientation.signs 3 0x815282102150))).map Grid.toRows)
private def box36653_6_gram383_run0 : Option (Grid 11) := box36653_6_gram383_run0Rows.map Grid.ofRows
private theorem box36653_6_gram383_run0_eq : (box36653_6_gram382_left.bind (run row36653Orientation.signs 3 0x815282102150)) = box36653_6_gram383_run0 := by decide +kernel

private theorem box36653_6_gram383_run : box36653_6_gram382_left.bind (run row36653Orientation.signs 3 0x815282102150) = box36653_6_gram383_run0 :=
  box36653_6_gram383_run0_eq

private def box36653_6_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram383_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram383_left : Option (Grid 11) := box36653_6_gram383_leftRows.map Grid.ofRows
private theorem box36653_6_gram383_left_eq : splitChild? row36653Orientation.signs box36653_6_gram383_run0 0 0 0 8 (171787356780042) false = box36653_6_gram383_left := by decide +kernel

private def box36653_6_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram383_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram383_right : Option (Grid 11) := box36653_6_gram383_rightRows.map Grid.ofRows
private theorem box36653_6_gram383_right_eq : splitChild? row36653Orientation.signs box36653_6_gram383_run0 0 0 0 8 (171787356780042) true = box36653_6_gram383_right := by decide +kernel

private def box36653_6_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram383_left.bind (run row36653Orientation.signs 4 0xa384531043803180))).map Grid.toRows)
private def box36653_6_gram384_run0 : Option (Grid 11) := box36653_6_gram384_run0Rows.map Grid.ofRows
private theorem box36653_6_gram384_run0_eq : (box36653_6_gram383_left.bind (run row36653Orientation.signs 4 0xa384531043803180)) = box36653_6_gram384_run0 := by decide +kernel

private theorem box36653_6_gram384_run : box36653_6_gram383_left.bind (run row36653Orientation.signs 4 0xa384531043803180) = box36653_6_gram384_run0 :=
  box36653_6_gram384_run0_eq

private def box36653_6_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram384_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram384_left : Option (Grid 11) := box36653_6_gram384_leftRows.map Grid.ofRows
private theorem box36653_6_gram384_left_eq : splitChild? row36653Orientation.signs box36653_6_gram384_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram384_left := by decide +kernel

private def box36653_6_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram384_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram384_right : Option (Grid 11) := box36653_6_gram384_rightRows.map Grid.ofRows
private theorem box36653_6_gram384_right_eq : splitChild? row36653Orientation.signs box36653_6_gram384_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram384_right := by decide +kernel

private def box36653_6_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram384_left.bind (run row36653Orientation.signs 8 0x83a5a385a354543153803150531053a831808150))).map Grid.toRows)
private def box36653_6_gram385_run0 : Option (Grid 11) := box36653_6_gram385_run0Rows.map Grid.ofRows
private theorem box36653_6_gram385_run0_eq : (box36653_6_gram384_left.bind (run row36653Orientation.signs 8 0x83a5a385a354543153803150531053a831808150)) = box36653_6_gram385_run0 := by decide +kernel

private def box36653_6_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram385_run0.bind (run row36653Orientation.signs 2 0x83a5a385))).map Grid.toRows)
private def box36653_6_gram385_run8 : Option (Grid 11) := box36653_6_gram385_run8Rows.map Grid.ofRows
private theorem box36653_6_gram385_run8_eq : (box36653_6_gram385_run0.bind (run row36653Orientation.signs 2 0x83a5a385)) = box36653_6_gram385_run8 := by decide +kernel

private theorem box36653_6_gram385_run : box36653_6_gram384_left.bind (run row36653Orientation.signs 10 0x83a5a385a354543153803150531053a831808150) = box36653_6_gram385_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x83a5a385a354543153803150531053a831808150 box36653_6_gram385_run0_eq (box36653_6_gram385_run8_eq)

def box36653_6_gram385 : Tree 11 := .close 10 0x83a5a385a354543153803150531053a831808150
private theorem box36653_6_gram385_checked : box36653_6_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram384_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram385_run (by decide +kernel)

private def box36653_6_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram384_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_6_gram386_run0 : Option (Grid 11) := box36653_6_gram386_run0Rows.map Grid.ofRows
private theorem box36653_6_gram386_run0_eq : (box36653_6_gram384_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_6_gram386_run0 := by decide +kernel

private theorem box36653_6_gram386_run : box36653_6_gram384_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_6_gram386_run0 :=
  box36653_6_gram386_run0_eq

def box36653_6_gram386 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_6_gram386_checked : box36653_6_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram384_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram386_run (by decide +kernel)

def box36653_6_gram384 : Tree 11 := .split 4 0xa384531043803180 5 8 (-70029626330935) box36653_6_gram385 box36653_6_gram386
private theorem box36653_6_gram384_checked : box36653_6_gram384.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram383_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram384_run box36653_6_gram384_left_eq box36653_6_gram384_right_eq box36653_6_gram385_checked box36653_6_gram386_checked

private def box36653_6_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram383_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a3424380536054105310421053a84286a285a38460834083438031808210))).map Grid.toRows)
private def box36653_6_gram387_run0 : Option (Grid 11) := box36653_6_gram387_run0Rows.map Grid.ofRows
private theorem box36653_6_gram387_run0_eq : (box36653_6_gram383_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a3424380536054105310421053a84286a285a38460834083438031808210)) = box36653_6_gram387_run0 := by decide +kernel

private def box36653_6_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram387_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a3424380536054105310421053a8))).map Grid.toRows)
private def box36653_6_gram387_run8 : Option (Grid 11) := box36653_6_gram387_run8Rows.map Grid.ofRows
private theorem box36653_6_gram387_run8_eq : (box36653_6_gram387_run0.bind (run row36653Orientation.signs 8 0x5032325053a832a8a354a3424380536054105310421053a8)) = box36653_6_gram387_run8 := by decide +kernel

private def box36653_6_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram387_run8.bind (run row36653Orientation.signs 4 0x5032325053a832a8))).map Grid.toRows)
private def box36653_6_gram387_run16 : Option (Grid 11) := box36653_6_gram387_run16Rows.map Grid.ofRows
private theorem box36653_6_gram387_run16_eq : (box36653_6_gram387_run8.bind (run row36653Orientation.signs 4 0x5032325053a832a8)) = box36653_6_gram387_run16 := by decide +kernel

private theorem box36653_6_gram387_run : box36653_6_gram383_right.bind (run row36653Orientation.signs 20 0x5032325053a832a8a354a3424380536054105310421053a84286a285a38460834083438031808210) = box36653_6_gram387_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x5032325053a832a8a354a3424380536054105310421053a84286a285a38460834083438031808210 box36653_6_gram387_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x5032325053a832a8a354a3424380536054105310421053a8 box36653_6_gram387_run8_eq (box36653_6_gram387_run16_eq))

def box36653_6_gram387 : Tree 11 := .close 20 0x5032325053a832a8a354a3424380536054105310421053a84286a285a38460834083438031808210
private theorem box36653_6_gram387_checked : box36653_6_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram383_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram387_run (by decide +kernel)

def box36653_6_gram383 : Tree 11 := .split 3 0x815282102150 0 8 (171787356780042) box36653_6_gram384 box36653_6_gram387
private theorem box36653_6_gram383_checked : box36653_6_gram383.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram382_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram383_run box36653_6_gram383_left_eq box36653_6_gram383_right_eq box36653_6_gram384_checked box36653_6_gram387_checked

private def box36653_6_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram382_right.bind (run row36653Orientation.signs 3 0x405121505320))).map Grid.toRows)
private def box36653_6_gram388_run0 : Option (Grid 11) := box36653_6_gram388_run0Rows.map Grid.ofRows
private theorem box36653_6_gram388_run0_eq : (box36653_6_gram382_right.bind (run row36653Orientation.signs 3 0x405121505320)) = box36653_6_gram388_run0 := by decide +kernel

private theorem box36653_6_gram388_run : box36653_6_gram382_right.bind (run row36653Orientation.signs 3 0x405121505320) = box36653_6_gram388_run0 :=
  box36653_6_gram388_run0_eq

private def box36653_6_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram388_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram388_left : Option (Grid 11) := box36653_6_gram388_leftRows.map Grid.ofRows
private theorem box36653_6_gram388_left_eq : splitChild? row36653Orientation.signs box36653_6_gram388_run0 0 0 0 8 (171787356780042) false = box36653_6_gram388_left := by decide +kernel

private def box36653_6_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram388_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram388_right : Option (Grid 11) := box36653_6_gram388_rightRows.map Grid.ofRows
private theorem box36653_6_gram388_right_eq : splitChild? row36653Orientation.signs box36653_6_gram388_run0 0 0 0 8 (171787356780042) true = box36653_6_gram388_right := by decide +kernel

private def box36653_6_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram388_left.bind (run row36653Orientation.signs 8 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054a083645360525431315053a8a354654343805340541053a8a384408343803180))).map Grid.toRows)
private def box36653_6_gram389_run0 : Option (Grid 11) := box36653_6_gram389_run0Rows.map Grid.ofRows
private theorem box36653_6_gram389_run0_eq : (box36653_6_gram388_left.bind (run row36653Orientation.signs 8 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054a083645360525431315053a8a354654343805340541053a8a384408343803180)) = box36653_6_gram389_run0 := by decide +kernel

private def box36653_6_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram389_run0.bind (run row36653Orientation.signs 8 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054a083645360525431315053a8a3546543))).map Grid.toRows)
private def box36653_6_gram389_run8 : Option (Grid 11) := box36653_6_gram389_run8Rows.map Grid.ofRows
private theorem box36653_6_gram389_run8_eq : (box36653_6_gram389_run0.bind (run row36653Orientation.signs 8 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054a083645360525431315053a8a3546543)) = box36653_6_gram389_run8 := by decide +kernel

private def box36653_6_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram389_run8.bind (run row36653Orientation.signs 8 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054))).map Grid.toRows)
private def box36653_6_gram389_run16 : Option (Grid 11) := box36653_6_gram389_run16Rows.map Grid.ofRows
private theorem box36653_6_gram389_run16_eq : (box36653_6_gram389_run8.bind (run row36653Orientation.signs 8 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054)) = box36653_6_gram389_run16 := by decide +kernel

private def box36653_6_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram389_run16.bind (run row36653Orientation.signs 8 0xa650a640652065104086a0834063614361526052a380))).map Grid.toRows)
private def box36653_6_gram389_run24 : Option (Grid 11) := box36653_6_gram389_run24Rows.map Grid.ofRows
private theorem box36653_6_gram389_run24_eq : (box36653_6_gram389_run16.bind (run row36653Orientation.signs 8 0xa650a640652065104086a0834063614361526052a380)) = box36653_6_gram389_run24 := by decide +kernel

private def box36653_6_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram389_run24.bind (run row36653Orientation.signs 3 0xa650a6406520))).map Grid.toRows)
private def box36653_6_gram389_run32 : Option (Grid 11) := box36653_6_gram389_run32Rows.map Grid.ofRows
private theorem box36653_6_gram389_run32_eq : (box36653_6_gram389_run24.bind (run row36653Orientation.signs 3 0xa650a6406520)) = box36653_6_gram389_run32 := by decide +kernel

private theorem box36653_6_gram389_run : box36653_6_gram388_left.bind (run row36653Orientation.signs 35 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054a083645360525431315053a8a354654343805340541053a8a384408343803180) = box36653_6_gram389_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054a083645360525431315053a8a354654343805340541053a8a384408343803180 box36653_6_gram389_run0_eq (run_from_eq row36653Orientation.signs 8 19 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054a083645360525431315053a8a3546543 box36653_6_gram389_run8_eq (run_from_eq row36653Orientation.signs 8 11 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054 box36653_6_gram389_run16_eq (run_from_eq row36653Orientation.signs 8 3 0xa650a640652065104086a0834063614361526052a380 box36653_6_gram389_run24_eq (box36653_6_gram389_run32_eq))))

def box36653_6_gram389 : Tree 11 := .close 35 0xa650a640652065104086a0834063614361526052a380435031506530652053a840a5a354a054a083645360525431315053a8a354654343805340541053a8a384408343803180
private theorem box36653_6_gram389_checked : box36653_6_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram388_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram389_run (by decide +kernel)

private def box36653_6_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram388_right.bind (run row36653Orientation.signs 8 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a86184a3543260534064306120541053a8a285a384408360526580438081208210))).map Grid.toRows)
private def box36653_6_gram390_run0 : Option (Grid 11) := box36653_6_gram390_run0Rows.map Grid.ofRows
private theorem box36653_6_gram390_run0_eq : (box36653_6_gram388_right.bind (run row36653Orientation.signs 8 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a86184a3543260534064306120541053a8a285a384408360526580438081208210)) = box36653_6_gram390_run0 := by decide +kernel

private def box36653_6_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram390_run0.bind (run row36653Orientation.signs 8 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a86184a3543260534064306120541053a8))).map Grid.toRows)
private def box36653_6_gram390_run8 : Option (Grid 11) := box36653_6_gram390_run8Rows.map Grid.ofRows
private theorem box36653_6_gram390_run8_eq : (box36653_6_gram390_run0.bind (run row36653Orientation.signs 8 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a86184a3543260534064306120541053a8)) = box36653_6_gram390_run8 := by decide +kernel

private def box36653_6_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram390_run8.bind (run row36653Orientation.signs 8 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a8))).map Grid.toRows)
private def box36653_6_gram390_run16 : Option (Grid 11) := box36653_6_gram390_run16Rows.map Grid.ofRows
private theorem box36653_6_gram390_run16_eq : (box36653_6_gram390_run8.bind (run row36653Orientation.signs 8 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a8)) = box36653_6_gram390_run16 := by decide +kernel

private def box36653_6_gram390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram390_run16.bind (run row36653Orientation.signs 8 0x64313160635065206120438553a42153614360526431))).map Grid.toRows)
private def box36653_6_gram390_run24 : Option (Grid 11) := box36653_6_gram390_run24Rows.map Grid.ofRows
private theorem box36653_6_gram390_run24_eq : (box36653_6_gram390_run16.bind (run row36653Orientation.signs 8 0x64313160635065206120438553a42153614360526431)) = box36653_6_gram390_run24 := by decide +kernel

private def box36653_6_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram390_run24.bind (run row36653Orientation.signs 3 0x643131606350))).map Grid.toRows)
private def box36653_6_gram390_run32 : Option (Grid 11) := box36653_6_gram390_run32Rows.map Grid.ofRows
private theorem box36653_6_gram390_run32_eq : (box36653_6_gram390_run24.bind (run row36653Orientation.signs 3 0x643131606350)) = box36653_6_gram390_run32 := by decide +kernel

private theorem box36653_6_gram390_run : box36653_6_gram388_right.bind (run row36653Orientation.signs 35 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a86184a3543260534064306120541053a8a285a384408360526580438081208210) = box36653_6_gram390_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a86184a3543260534064306120541053a8a285a384408360526580438081208210 box36653_6_gram390_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a86184a3543260534064306120541053a8 box36653_6_gram390_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a8 box36653_6_gram390_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x64313160635065206120438553a42153614360526431 box36653_6_gram390_run24_eq (box36653_6_gram390_run32_eq))))

def box36653_6_gram390 : Tree 11 := .close 35 0x64313160635065206120438553a4215361436052643154314380315065305320312053a832a86184a3543260534064306120541053a8a285a384408360526580438081208210
private theorem box36653_6_gram390_checked : box36653_6_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram388_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram390_run (by decide +kernel)

def box36653_6_gram388 : Tree 11 := .split 3 0x405121505320 0 8 (171787356780042) box36653_6_gram389 box36653_6_gram390
private theorem box36653_6_gram388_checked : box36653_6_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram382_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram388_run box36653_6_gram388_left_eq box36653_6_gram388_right_eq box36653_6_gram389_checked box36653_6_gram390_checked

def box36653_6_gram382 : Tree 11 := .split 0 0x0 0 5 (120908491555488) box36653_6_gram383 box36653_6_gram388
private theorem box36653_6_gram382_checked : box36653_6_gram382.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram381_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram382_run box36653_6_gram382_left_eq box36653_6_gram382_right_eq box36653_6_gram383_checked box36653_6_gram388_checked

private def box36653_6_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram381_right.bind (run row36653Orientation.signs 4 0x4083438053a8a285))).map Grid.toRows)
private def box36653_6_gram391_run0 : Option (Grid 11) := box36653_6_gram391_run0Rows.map Grid.ofRows
private theorem box36653_6_gram391_run0_eq : (box36653_6_gram381_right.bind (run row36653Orientation.signs 4 0x4083438053a8a285)) = box36653_6_gram391_run0 := by decide +kernel

private theorem box36653_6_gram391_run : box36653_6_gram381_right.bind (run row36653Orientation.signs 4 0x4083438053a8a285) = box36653_6_gram391_run0 :=
  box36653_6_gram391_run0_eq

private def box36653_6_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram391_run0 0 0 0 5 (120908491555488) false).map Grid.toRows)
private def box36653_6_gram391_left : Option (Grid 11) := box36653_6_gram391_leftRows.map Grid.ofRows
private theorem box36653_6_gram391_left_eq : splitChild? row36653Orientation.signs box36653_6_gram391_run0 0 0 0 5 (120908491555488) false = box36653_6_gram391_left := by decide +kernel

private def box36653_6_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram391_run0 0 0 0 5 (120908491555488) true).map Grid.toRows)
private def box36653_6_gram391_right : Option (Grid 11) := box36653_6_gram391_rightRows.map Grid.ofRows
private theorem box36653_6_gram391_right_eq : splitChild? row36653Orientation.signs box36653_6_gram391_run0 0 0 0 5 (120908491555488) true = box36653_6_gram391_right := by decide +kernel

private def box36653_6_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram391_left.bind (run row36653Orientation.signs 6 0x531031808152a05282502150))).map Grid.toRows)
private def box36653_6_gram392_run0 : Option (Grid 11) := box36653_6_gram392_run0Rows.map Grid.ofRows
private theorem box36653_6_gram392_run0_eq : (box36653_6_gram391_left.bind (run row36653Orientation.signs 6 0x531031808152a05282502150)) = box36653_6_gram392_run0 := by decide +kernel

private theorem box36653_6_gram392_run : box36653_6_gram391_left.bind (run row36653Orientation.signs 6 0x531031808152a05282502150) = box36653_6_gram392_run0 :=
  box36653_6_gram392_run0_eq

private def box36653_6_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram392_run0 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram392_left : Option (Grid 11) := box36653_6_gram392_leftRows.map Grid.ofRows
private theorem box36653_6_gram392_left_eq : splitChild? row36653Orientation.signs box36653_6_gram392_run0 0 0 0 8 (171787356780042) false = box36653_6_gram392_left := by decide +kernel

private def box36653_6_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram392_run0 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram392_right : Option (Grid 11) := box36653_6_gram392_rightRows.map Grid.ofRows
private theorem box36653_6_gram392_right_eq : splitChild? row36653Orientation.signs box36653_6_gram392_run0 0 0 0 8 (171787356780042) true = box36653_6_gram392_right := by decide +kernel

private def box36653_6_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram392_left.bind (run row36653Orientation.signs 8 0xa054a043405154804380a3405410a0834083405154804380))).map Grid.toRows)
private def box36653_6_gram393_run0 : Option (Grid 11) := box36653_6_gram393_run0Rows.map Grid.ofRows
private theorem box36653_6_gram393_run0_eq : (box36653_6_gram392_left.bind (run row36653Orientation.signs 8 0xa054a043405154804380a3405410a0834083405154804380)) = box36653_6_gram393_run0 := by decide +kernel

private def box36653_6_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram393_run0.bind (run row36653Orientation.signs 4 0xa054a04340515480))).map Grid.toRows)
private def box36653_6_gram393_run8 : Option (Grid 11) := box36653_6_gram393_run8Rows.map Grid.ofRows
private theorem box36653_6_gram393_run8_eq : (box36653_6_gram393_run0.bind (run row36653Orientation.signs 4 0xa054a04340515480)) = box36653_6_gram393_run8 := by decide +kernel

private theorem box36653_6_gram393_run : box36653_6_gram392_left.bind (run row36653Orientation.signs 12 0xa054a043405154804380a3405410a0834083405154804380) = box36653_6_gram393_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a043405154804380a3405410a0834083405154804380 box36653_6_gram393_run0_eq (box36653_6_gram393_run8_eq)

def box36653_6_gram393 : Tree 11 := .close 12 0xa054a043405154804380a3405410a0834083405154804380
private theorem box36653_6_gram393_checked : box36653_6_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram392_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram393_run (by decide +kernel)

private def box36653_6_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram392_right.bind (run row36653Orientation.signs 8 0x853053a4a35454104385408343805410a38540835380))).map Grid.toRows)
private def box36653_6_gram394_run0 : Option (Grid 11) := box36653_6_gram394_run0Rows.map Grid.ofRows
private theorem box36653_6_gram394_run0_eq : (box36653_6_gram392_right.bind (run row36653Orientation.signs 8 0x853053a4a35454104385408343805410a38540835380)) = box36653_6_gram394_run0 := by decide +kernel

private def box36653_6_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram394_run0.bind (run row36653Orientation.signs 3 0x853053a4a354))).map Grid.toRows)
private def box36653_6_gram394_run8 : Option (Grid 11) := box36653_6_gram394_run8Rows.map Grid.ofRows
private theorem box36653_6_gram394_run8_eq : (box36653_6_gram394_run0.bind (run row36653Orientation.signs 3 0x853053a4a354)) = box36653_6_gram394_run8 := by decide +kernel

private theorem box36653_6_gram394_run : box36653_6_gram392_right.bind (run row36653Orientation.signs 11 0x853053a4a35454104385408343805410a38540835380) = box36653_6_gram394_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a4a35454104385408343805410a38540835380 box36653_6_gram394_run0_eq (box36653_6_gram394_run8_eq)

def box36653_6_gram394 : Tree 11 := .close 11 0x853053a4a35454104385408343805410a38540835380
private theorem box36653_6_gram394_checked : box36653_6_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram392_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram394_run (by decide +kernel)

def box36653_6_gram392 : Tree 11 := .split 6 0x531031808152a05282502150 0 8 (171787356780042) box36653_6_gram393 box36653_6_gram394
private theorem box36653_6_gram392_checked : box36653_6_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram391_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram392_run box36653_6_gram392_left_eq box36653_6_gram392_right_eq box36653_6_gram393_checked box36653_6_gram394_checked

private def box36653_6_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram391_right.bind (run row36653Orientation.signs 8 0x438540835410438540835340541043854083534043855340541053104380318040512150))).map Grid.toRows)
private def box36653_6_gram395_run0 : Option (Grid 11) := box36653_6_gram395_run0Rows.map Grid.ofRows
private theorem box36653_6_gram395_run0_eq : (box36653_6_gram391_right.bind (run row36653Orientation.signs 8 0x438540835410438540835340541043854083534043855340541053104380318040512150)) = box36653_6_gram395_run0 := by decide +kernel

private def box36653_6_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram395_run0.bind (run row36653Orientation.signs 8 0x4385408354104385408353405410438540835340))).map Grid.toRows)
private def box36653_6_gram395_run8 : Option (Grid 11) := box36653_6_gram395_run8Rows.map Grid.ofRows
private theorem box36653_6_gram395_run8_eq : (box36653_6_gram395_run0.bind (run row36653Orientation.signs 8 0x4385408354104385408353405410438540835340)) = box36653_6_gram395_run8 := by decide +kernel

private def box36653_6_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram395_run8.bind (run row36653Orientation.signs 2 0x43854083))).map Grid.toRows)
private def box36653_6_gram395_run16 : Option (Grid 11) := box36653_6_gram395_run16Rows.map Grid.ofRows
private theorem box36653_6_gram395_run16_eq : (box36653_6_gram395_run8.bind (run row36653Orientation.signs 2 0x43854083)) = box36653_6_gram395_run16 := by decide +kernel

private theorem box36653_6_gram395_run : box36653_6_gram391_right.bind (run row36653Orientation.signs 18 0x438540835410438540835340541043854083534043855340541053104380318040512150) = box36653_6_gram395_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x438540835410438540835340541043854083534043855340541053104380318040512150 box36653_6_gram395_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x4385408354104385408353405410438540835340 box36653_6_gram395_run8_eq (box36653_6_gram395_run16_eq))

private def box36653_6_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram395_run16 0 0 0 8 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram395_left : Option (Grid 11) := box36653_6_gram395_leftRows.map Grid.ofRows
private theorem box36653_6_gram395_left_eq : splitChild? row36653Orientation.signs box36653_6_gram395_run16 0 0 0 8 (171787356780042) false = box36653_6_gram395_left := by decide +kernel

private def box36653_6_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram395_run16 0 0 0 8 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram395_right : Option (Grid 11) := box36653_6_gram395_rightRows.map Grid.ofRows
private theorem box36653_6_gram395_right_eq : splitChild? row36653Orientation.signs box36653_6_gram395_run16 0 0 0 8 (171787356780042) true = box36653_6_gram395_right := by decide +kernel

private def box36653_6_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram395_left.bind (run row36653Orientation.signs 8 0xa085a05454a3a0835083805353808530408553a4a354541043854085a384408353805410))).map Grid.toRows)
private def box36653_6_gram396_run0 : Option (Grid 11) := box36653_6_gram396_run0Rows.map Grid.ofRows
private theorem box36653_6_gram396_run0_eq : (box36653_6_gram395_left.bind (run row36653Orientation.signs 8 0xa085a05454a3a0835083805353808530408553a4a354541043854085a384408353805410)) = box36653_6_gram396_run0 := by decide +kernel

private def box36653_6_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram396_run0.bind (run row36653Orientation.signs 8 0xa085a05454a3a0835083805353808530408553a4))).map Grid.toRows)
private def box36653_6_gram396_run8 : Option (Grid 11) := box36653_6_gram396_run8Rows.map Grid.ofRows
private theorem box36653_6_gram396_run8_eq : (box36653_6_gram396_run0.bind (run row36653Orientation.signs 8 0xa085a05454a3a0835083805353808530408553a4)) = box36653_6_gram396_run8 := by decide +kernel

private def box36653_6_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram396_run8.bind (run row36653Orientation.signs 2 0xa085a054))).map Grid.toRows)
private def box36653_6_gram396_run16 : Option (Grid 11) := box36653_6_gram396_run16Rows.map Grid.ofRows
private theorem box36653_6_gram396_run16_eq : (box36653_6_gram396_run8.bind (run row36653Orientation.signs 2 0xa085a054)) = box36653_6_gram396_run16 := by decide +kernel

private theorem box36653_6_gram396_run : box36653_6_gram395_left.bind (run row36653Orientation.signs 18 0xa085a05454a3a0835083805353808530408553a4a354541043854085a384408353805410) = box36653_6_gram396_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa085a05454a3a0835083805353808530408553a4a354541043854085a384408353805410 box36653_6_gram396_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa085a05454a3a0835083805353808530408553a4 box36653_6_gram396_run8_eq (box36653_6_gram396_run16_eq))

def box36653_6_gram396 : Tree 11 := .close 18 0xa085a05454a3a0835083805353808530408553a4a354541043854085a384408353805410
private theorem box36653_6_gram396_checked : box36653_6_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram395_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram396_run (by decide +kernel)

private def box36653_6_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram395_right.bind (run row36653Orientation.signs 8 0x1084815454634063814360525431315085306530438553a4a35465433180815054104385608340836582815253808210))).map Grid.toRows)
private def box36653_6_gram397_run0 : Option (Grid 11) := box36653_6_gram397_run0Rows.map Grid.ofRows
private theorem box36653_6_gram397_run0_eq : (box36653_6_gram395_right.bind (run row36653Orientation.signs 8 0x1084815454634063814360525431315085306530438553a4a35465433180815054104385608340836582815253808210)) = box36653_6_gram397_run0 := by decide +kernel

private def box36653_6_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram397_run0.bind (run row36653Orientation.signs 8 0x1084815454634063814360525431315085306530438553a4a354654331808150))).map Grid.toRows)
private def box36653_6_gram397_run8 : Option (Grid 11) := box36653_6_gram397_run8Rows.map Grid.ofRows
private theorem box36653_6_gram397_run8_eq : (box36653_6_gram397_run0.bind (run row36653Orientation.signs 8 0x1084815454634063814360525431315085306530438553a4a354654331808150)) = box36653_6_gram397_run8 := by decide +kernel

private def box36653_6_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram397_run8.bind (run row36653Orientation.signs 8 0x10848154546340638143605254313150))).map Grid.toRows)
private def box36653_6_gram397_run16 : Option (Grid 11) := box36653_6_gram397_run16Rows.map Grid.ofRows
private theorem box36653_6_gram397_run16_eq : (box36653_6_gram397_run8.bind (run row36653Orientation.signs 8 0x10848154546340638143605254313150)) = box36653_6_gram397_run16 := by decide +kernel

private theorem box36653_6_gram397_run : box36653_6_gram395_right.bind (run row36653Orientation.signs 24 0x1084815454634063814360525431315085306530438553a4a35465433180815054104385608340836582815253808210) = box36653_6_gram397_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x1084815454634063814360525431315085306530438553a4a35465433180815054104385608340836582815253808210 box36653_6_gram397_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x1084815454634063814360525431315085306530438553a4a354654331808150 box36653_6_gram397_run8_eq (box36653_6_gram397_run16_eq))

def box36653_6_gram397 : Tree 11 := .close 24 0x1084815454634063814360525431315085306530438553a4a35465433180815054104385608340836582815253808210
private theorem box36653_6_gram397_checked : box36653_6_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram395_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram397_run (by decide +kernel)

def box36653_6_gram395 : Tree 11 := .split 18 0x438540835410438540835340541043854083534043855340541053104380318040512150 0 8 (171787356780042) box36653_6_gram396 box36653_6_gram397
private theorem box36653_6_gram395_checked : box36653_6_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram391_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram395_run box36653_6_gram395_left_eq box36653_6_gram395_right_eq box36653_6_gram396_checked box36653_6_gram397_checked

def box36653_6_gram391 : Tree 11 := .split 4 0x4083438053a8a285 0 5 (120908491555488) box36653_6_gram392 box36653_6_gram395
private theorem box36653_6_gram391_checked : box36653_6_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram381_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram391_run box36653_6_gram391_left_eq box36653_6_gram391_right_eq box36653_6_gram392_checked box36653_6_gram395_checked

def box36653_6_gram381 : Tree 11 := .split 2 0x40838130 5 8 (-44590193718658) box36653_6_gram382 box36653_6_gram391
private theorem box36653_6_gram381_checked : box36653_6_gram381.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram355_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram381_run box36653_6_gram381_left_eq box36653_6_gram381_right_eq box36653_6_gram382_checked box36653_6_gram391_checked

def box36653_6_gram355 : Tree 11 := .split 0 0x0 0 8 (146347924167765) box36653_6_gram356 box36653_6_gram381
theorem box36653_6_gram355_checked : box36653_6_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram354_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram355_run box36653_6_gram355_left_eq box36653_6_gram355_right_eq box36653_6_gram356_checked box36653_6_gram381_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
