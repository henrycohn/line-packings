module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box11.Bounds

/-! # Gram checks for row 27031 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_11_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram357_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_11_gram358_run0 : Option (Grid 12) := box27031_11_gram358_run0Rows.map Grid.ofRows
private theorem box27031_11_gram358_run0_eq : (box27031_11_gram357_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_11_gram358_run0 := by decide +kernel

private theorem box27031_11_gram358_run : box27031_11_gram357_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_11_gram358_run0 :=
  box27031_11_gram358_run0_eq

private def box27031_11_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram358_run0 0 0 0 7 (91416101816583) false).map Grid.toRows)
private def box27031_11_gram358_left : Option (Grid 12) := box27031_11_gram358_leftRows.map Grid.ofRows
private theorem box27031_11_gram358_left_eq : splitChild? row27031Orientation.signs box27031_11_gram358_run0 0 0 0 7 (91416101816583) false = box27031_11_gram358_left := by decide +kernel

private def box27031_11_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram358_run0 0 0 0 7 (91416101816583) true).map Grid.toRows)
private def box27031_11_gram358_right : Option (Grid 12) := box27031_11_gram358_rightRows.map Grid.ofRows
private theorem box27031_11_gram358_right_eq : splitChild? row27031Orientation.signs box27031_11_gram358_run0 0 0 0 7 (91416101816583) true = box27031_11_gram358_right := by decide +kernel

private def box27031_11_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram358_left.bind (run row27031Orientation.signs 3 0x907242707340))).map Grid.toRows)
private def box27031_11_gram359_run0 : Option (Grid 12) := box27031_11_gram359_run0Rows.map Grid.ofRows
private theorem box27031_11_gram359_run0_eq : (box27031_11_gram358_left.bind (run row27031Orientation.signs 3 0x907242707340)) = box27031_11_gram359_run0 := by decide +kernel

private theorem box27031_11_gram359_run : box27031_11_gram358_left.bind (run row27031Orientation.signs 3 0x907242707340) = box27031_11_gram359_run0 :=
  box27031_11_gram359_run0_eq

private def box27031_11_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram359_run0 0 0 0 10 (25701491096078) false).map Grid.toRows)
private def box27031_11_gram359_left : Option (Grid 12) := box27031_11_gram359_leftRows.map Grid.ofRows
private theorem box27031_11_gram359_left_eq : splitChild? row27031Orientation.signs box27031_11_gram359_run0 0 0 0 10 (25701491096078) false = box27031_11_gram359_left := by decide +kernel

private def box27031_11_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram359_run0 0 0 0 10 (25701491096078) true).map Grid.toRows)
private def box27031_11_gram359_right : Option (Grid 12) := box27031_11_gram359_rightRows.map Grid.ofRows
private theorem box27031_11_gram359_right_eq : splitChild? row27031Orientation.signs box27031_11_gram359_run0 0 0 0 10 (25701491096078) true = box27031_11_gram359_right := by decide +kernel

private def box27031_11_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram359_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_11_gram360_run0 : Option (Grid 12) := box27031_11_gram360_run0Rows.map Grid.ofRows
private theorem box27031_11_gram360_run0_eq : (box27031_11_gram359_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_11_gram360_run0 := by decide +kernel

private theorem box27031_11_gram360_run : box27031_11_gram359_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_11_gram360_run0 :=
  box27031_11_gram360_run0_eq

private def box27031_11_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram360_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram360_left : Option (Grid 12) := box27031_11_gram360_leftRows.map Grid.ofRows
private theorem box27031_11_gram360_left_eq : splitChild? row27031Orientation.signs box27031_11_gram360_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram360_left := by decide +kernel

private def box27031_11_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram360_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram360_right : Option (Grid 12) := box27031_11_gram360_rightRows.map Grid.ofRows
private theorem box27031_11_gram360_right_eq : splitChild? row27031Orientation.signs box27031_11_gram360_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram360_right := by decide +kernel

private def box27031_11_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram360_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_11_gram361_run0 : Option (Grid 12) := box27031_11_gram361_run0Rows.map Grid.ofRows
private theorem box27031_11_gram361_run0_eq : (box27031_11_gram360_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_11_gram361_run0 := by decide +kernel

private theorem box27031_11_gram361_run : box27031_11_gram360_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_11_gram361_run0 :=
  box27031_11_gram361_run0_eq

private def box27031_11_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram361_run0 0 0 0 7 (58456036110840) false).map Grid.toRows)
private def box27031_11_gram361_left : Option (Grid 12) := box27031_11_gram361_leftRows.map Grid.ofRows
private theorem box27031_11_gram361_left_eq : splitChild? row27031Orientation.signs box27031_11_gram361_run0 0 0 0 7 (58456036110840) false = box27031_11_gram361_left := by decide +kernel

private def box27031_11_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram361_run0 0 0 0 7 (58456036110840) true).map Grid.toRows)
private def box27031_11_gram361_right : Option (Grid 12) := box27031_11_gram361_rightRows.map Grid.ofRows
private theorem box27031_11_gram361_right_eq : splitChild? row27031Orientation.signs box27031_11_gram361_run0 0 0 0 7 (58456036110840) true = box27031_11_gram361_right := by decide +kernel

private def box27031_11_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram361_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340))).map Grid.toRows)
private def box27031_11_gram362_run0 : Option (Grid 12) := box27031_11_gram362_run0Rows.map Grid.ofRows
private theorem box27031_11_gram362_run0_eq : (box27031_11_gram361_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340)) = box27031_11_gram362_run0 := by decide +kernel

private theorem box27031_11_gram362_run : box27031_11_gram361_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340) = box27031_11_gram362_run0 :=
  box27031_11_gram362_run0_eq

private def box27031_11_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram362_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram362_left : Option (Grid 12) := box27031_11_gram362_leftRows.map Grid.ofRows
private theorem box27031_11_gram362_left_eq : splitChild? row27031Orientation.signs box27031_11_gram362_run0 0 0 0 10 (2309230584299) false = box27031_11_gram362_left := by decide +kernel

private def box27031_11_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram362_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram362_right : Option (Grid 12) := box27031_11_gram362_rightRows.map Grid.ofRows
private theorem box27031_11_gram362_right_eq : splitChild? row27031Orientation.signs box27031_11_gram362_run0 0 0 0 10 (2309230584299) true = box27031_11_gram362_right := by decide +kernel

private def box27031_11_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram362_left.bind (run row27031Orientation.signs 5 0xa09790a4a974a470a940))).map Grid.toRows)
private def box27031_11_gram363_run0 : Option (Grid 12) := box27031_11_gram363_run0Rows.map Grid.ofRows
private theorem box27031_11_gram363_run0_eq : (box27031_11_gram362_left.bind (run row27031Orientation.signs 5 0xa09790a4a974a470a940)) = box27031_11_gram363_run0 := by decide +kernel

private theorem box27031_11_gram363_run : box27031_11_gram362_left.bind (run row27031Orientation.signs 5 0xa09790a4a974a470a940) = box27031_11_gram363_run0 :=
  box27031_11_gram363_run0_eq

def box27031_11_gram363 : Tree 12 := .close 5 0xa09790a4a974a470a940
private theorem box27031_11_gram363_checked : box27031_11_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram362_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram363_run (by decide +kernel)

private def box27031_11_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram362_right.bind (run row27031Orientation.signs 2 0xa497a940))).map Grid.toRows)
private def box27031_11_gram364_run0 : Option (Grid 12) := box27031_11_gram364_run0Rows.map Grid.ofRows
private theorem box27031_11_gram364_run0_eq : (box27031_11_gram362_right.bind (run row27031Orientation.signs 2 0xa497a940)) = box27031_11_gram364_run0 := by decide +kernel

private theorem box27031_11_gram364_run : box27031_11_gram362_right.bind (run row27031Orientation.signs 2 0xa497a940) = box27031_11_gram364_run0 :=
  box27031_11_gram364_run0_eq

def box27031_11_gram364 : Tree 12 := .close 2 0xa497a940
private theorem box27031_11_gram364_checked : box27031_11_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram362_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram364_run (by decide +kernel)

def box27031_11_gram362 : Tree 12 := .split 6 0x90419174713090a7a4707340 0 10 (2309230584299) box27031_11_gram363 box27031_11_gram364
private theorem box27031_11_gram362_checked : box27031_11_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram361_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram362_run box27031_11_gram362_left_eq box27031_11_gram362_right_eq box27031_11_gram363_checked box27031_11_gram364_checked

private def box27031_11_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram361_right.bind (run row27031Orientation.signs 5 0x904191747130734073a0))).map Grid.toRows)
private def box27031_11_gram365_run0 : Option (Grid 12) := box27031_11_gram365_run0Rows.map Grid.ofRows
private theorem box27031_11_gram365_run0_eq : (box27031_11_gram361_right.bind (run row27031Orientation.signs 5 0x904191747130734073a0)) = box27031_11_gram365_run0 := by decide +kernel

private theorem box27031_11_gram365_run : box27031_11_gram361_right.bind (run row27031Orientation.signs 5 0x904191747130734073a0) = box27031_11_gram365_run0 :=
  box27031_11_gram365_run0_eq

private def box27031_11_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram365_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram365_left : Option (Grid 12) := box27031_11_gram365_leftRows.map Grid.ofRows
private theorem box27031_11_gram365_left_eq : splitChild? row27031Orientation.signs box27031_11_gram365_run0 0 0 0 10 (2309230584299) false = box27031_11_gram365_left := by decide +kernel

private def box27031_11_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram365_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram365_right : Option (Grid 12) := box27031_11_gram365_rightRows.map Grid.ofRows
private theorem box27031_11_gram365_right_eq : splitChild? row27031Orientation.signs box27031_11_gram365_run0 0 0 0 10 (2309230584299) true = box27031_11_gram365_right := by decide +kernel

private def box27031_11_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram365_left.bind (run row27031Orientation.signs 3 0xa470a270a130))).map Grid.toRows)
private def box27031_11_gram366_run0 : Option (Grid 12) := box27031_11_gram366_run0Rows.map Grid.ofRows
private theorem box27031_11_gram366_run0_eq : (box27031_11_gram365_left.bind (run row27031Orientation.signs 3 0xa470a270a130)) = box27031_11_gram366_run0 := by decide +kernel

private theorem box27031_11_gram366_run : box27031_11_gram365_left.bind (run row27031Orientation.signs 3 0xa470a270a130) = box27031_11_gram366_run0 :=
  box27031_11_gram366_run0_eq

private def box27031_11_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram366_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram366_left : Option (Grid 12) := box27031_11_gram366_leftRows.map Grid.ofRows
private theorem box27031_11_gram366_left_eq : splitChild? row27031Orientation.signs box27031_11_gram366_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram366_left := by decide +kernel

private def box27031_11_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram366_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram366_right : Option (Grid 12) := box27031_11_gram366_rightRows.map Grid.ofRows
private theorem box27031_11_gram366_right_eq : splitChild? row27031Orientation.signs box27031_11_gram366_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram366_right := by decide +kernel

private def box27031_11_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram366_left.bind (run row27031Orientation.signs 14 0xa420429792a4a97492a3a971934142a032a0a340a140a49791747140))).map Grid.toRows)
private def box27031_11_gram367_run0 : Option (Grid 12) := box27031_11_gram367_run0Rows.map Grid.ofRows
private theorem box27031_11_gram367_run0_eq : (box27031_11_gram366_left.bind (run row27031Orientation.signs 14 0xa420429792a4a97492a3a971934142a032a0a340a140a49791747140)) = box27031_11_gram367_run0 := by decide +kernel

private theorem box27031_11_gram367_run : box27031_11_gram366_left.bind (run row27031Orientation.signs 14 0xa420429792a4a97492a3a971934142a032a0a340a140a49791747140) = box27031_11_gram367_run0 :=
  box27031_11_gram367_run0_eq

def box27031_11_gram367 : Tree 12 := .close 14 0xa420429792a4a97492a3a971934142a032a0a340a140a49791747140
private theorem box27031_11_gram367_checked : box27031_11_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram366_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram367_run (by decide +kernel)

private def box27031_11_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram366_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_11_gram368_run0 : Option (Grid 12) := box27031_11_gram368_run0Rows.map Grid.ofRows
private theorem box27031_11_gram368_run0_eq : (box27031_11_gram366_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_11_gram368_run0 := by decide +kernel

private theorem box27031_11_gram368_run : box27031_11_gram366_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_11_gram368_run0 :=
  box27031_11_gram368_run0_eq

def box27031_11_gram368 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_11_gram368_checked : box27031_11_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram366_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram368_run (by decide +kernel)

def box27031_11_gram366 : Tree 12 := .split 3 0xa470a270a130 4 7 (-185380471069631) box27031_11_gram367 box27031_11_gram368
private theorem box27031_11_gram366_checked : box27031_11_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram365_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram366_run box27031_11_gram366_left_eq box27031_11_gram366_right_eq box27031_11_gram367_checked box27031_11_gram368_checked

private def box27031_11_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram365_right.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_11_gram369_run0 : Option (Grid 12) := box27031_11_gram369_run0Rows.map Grid.ofRows
private theorem box27031_11_gram369_run0_eq : (box27031_11_gram365_right.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_11_gram369_run0 := by decide +kernel

private theorem box27031_11_gram369_run : box27031_11_gram365_right.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_11_gram369_run0 :=
  box27031_11_gram369_run0_eq

private def box27031_11_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram369_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram369_left : Option (Grid 12) := box27031_11_gram369_leftRows.map Grid.ofRows
private theorem box27031_11_gram369_left_eq : splitChild? row27031Orientation.signs box27031_11_gram369_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram369_left := by decide +kernel

private def box27031_11_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram369_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram369_right : Option (Grid 12) := box27031_11_gram369_rightRows.map Grid.ofRows
private theorem box27031_11_gram369_right_eq : splitChild? row27031Orientation.signs box27031_11_gram369_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram369_right := by decide +kernel

private def box27031_11_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram369_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_11_gram370_run0 : Option (Grid 12) := box27031_11_gram370_run0Rows.map Grid.ofRows
private theorem box27031_11_gram370_run0_eq : (box27031_11_gram369_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_11_gram370_run0 := by decide +kernel

private theorem box27031_11_gram370_run : box27031_11_gram369_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_11_gram370_run0 :=
  box27031_11_gram370_run0_eq

def box27031_11_gram370 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_11_gram370_checked : box27031_11_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram369_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram370_run (by decide +kernel)

private def box27031_11_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram369_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_11_gram371_run0 : Option (Grid 12) := box27031_11_gram371_run0Rows.map Grid.ofRows
private theorem box27031_11_gram371_run0_eq : (box27031_11_gram369_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_11_gram371_run0 := by decide +kernel

private theorem box27031_11_gram371_run : box27031_11_gram369_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_11_gram371_run0 :=
  box27031_11_gram371_run0_eq

def box27031_11_gram371 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_11_gram371_checked : box27031_11_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram369_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram371_run (by decide +kernel)

def box27031_11_gram369 : Tree 12 := .split 2 0xa270a430 4 7 (-185380471069631) box27031_11_gram370 box27031_11_gram371
private theorem box27031_11_gram369_checked : box27031_11_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram365_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram369_run box27031_11_gram369_left_eq box27031_11_gram369_right_eq box27031_11_gram370_checked box27031_11_gram371_checked

def box27031_11_gram365 : Tree 12 := .split 5 0x904191747130734073a0 0 10 (2309230584299) box27031_11_gram366 box27031_11_gram369
private theorem box27031_11_gram365_checked : box27031_11_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram361_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram365_run box27031_11_gram365_left_eq box27031_11_gram365_right_eq box27031_11_gram366_checked box27031_11_gram369_checked

def box27031_11_gram361 : Tree 12 := .split 1 0xa497 0 7 (58456036110840) box27031_11_gram362 box27031_11_gram365
private theorem box27031_11_gram361_checked : box27031_11_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram360_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram361_run box27031_11_gram361_left_eq box27031_11_gram361_right_eq box27031_11_gram362_checked box27031_11_gram365_checked

private theorem box27031_11_gram372_run : box27031_11_gram360_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram360_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram360_right

private def box27031_11_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram360_right 0 0 0 7 (58456036110840) false).map Grid.toRows)
private def box27031_11_gram372_left : Option (Grid 12) := box27031_11_gram372_leftRows.map Grid.ofRows
private theorem box27031_11_gram372_left_eq : splitChild? row27031Orientation.signs box27031_11_gram360_right 0 0 0 7 (58456036110840) false = box27031_11_gram372_left := by decide +kernel

private def box27031_11_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram360_right 0 0 0 7 (58456036110840) true).map Grid.toRows)
private def box27031_11_gram372_right : Option (Grid 12) := box27031_11_gram372_rightRows.map Grid.ofRows
private theorem box27031_11_gram372_right_eq : splitChild? row27031Orientation.signs box27031_11_gram360_right 0 0 0 7 (58456036110840) true = box27031_11_gram372_right := by decide +kernel

private def box27031_11_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram372_left.bind (run row27031Orientation.signs 18 0x70a47094749090a7a49790a4a974a470a94074a99041a47074a990a79174a47071407130))).map Grid.toRows)
private def box27031_11_gram373_run0 : Option (Grid 12) := box27031_11_gram373_run0Rows.map Grid.ofRows
private theorem box27031_11_gram373_run0_eq : (box27031_11_gram372_left.bind (run row27031Orientation.signs 18 0x70a47094749090a7a49790a4a974a470a94074a99041a47074a990a79174a47071407130)) = box27031_11_gram373_run0 := by decide +kernel

private theorem box27031_11_gram373_run : box27031_11_gram372_left.bind (run row27031Orientation.signs 18 0x70a47094749090a7a49790a4a974a470a94074a99041a47074a990a79174a47071407130) = box27031_11_gram373_run0 :=
  box27031_11_gram373_run0_eq

def box27031_11_gram373 : Tree 12 := .close 18 0x70a47094749090a7a49790a4a974a470a94074a99041a47074a990a79174a47071407130
private theorem box27031_11_gram373_checked : box27031_11_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram372_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram373_run (by decide +kernel)

private def box27031_11_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram372_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0))).map Grid.toRows)
private def box27031_11_gram374_run0 : Option (Grid 12) := box27031_11_gram374_run0Rows.map Grid.ofRows
private theorem box27031_11_gram374_run0_eq : (box27031_11_gram372_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0)) = box27031_11_gram374_run0 := by decide +kernel

private theorem box27031_11_gram374_run : box27031_11_gram372_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0) = box27031_11_gram374_run0 :=
  box27031_11_gram374_run0_eq

private def box27031_11_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram374_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram374_left : Option (Grid 12) := box27031_11_gram374_leftRows.map Grid.ofRows
private theorem box27031_11_gram374_left_eq : splitChild? row27031Orientation.signs box27031_11_gram374_run0 0 0 0 10 (2309230584299) false = box27031_11_gram374_left := by decide +kernel

private def box27031_11_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram374_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram374_right : Option (Grid 12) := box27031_11_gram374_rightRows.map Grid.ofRows
private theorem box27031_11_gram374_right_eq : splitChild? row27031Orientation.signs box27031_11_gram374_run0 0 0 0 10 (2309230584299) true = box27031_11_gram374_right := by decide +kernel

private def box27031_11_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram374_left.bind (run row27031Orientation.signs 17 0x209492749074907292a1a971714021407420429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_11_gram375_run0 : Option (Grid 12) := box27031_11_gram375_run0Rows.map Grid.ofRows
private theorem box27031_11_gram375_run0_eq : (box27031_11_gram374_left.bind (run row27031Orientation.signs 17 0x209492749074907292a1a971714021407420429792a1a97121a0a14042a0a470a270)) = box27031_11_gram375_run0 := by decide +kernel

private theorem box27031_11_gram375_run : box27031_11_gram374_left.bind (run row27031Orientation.signs 17 0x209492749074907292a1a971714021407420429792a1a97121a0a14042a0a470a270) = box27031_11_gram375_run0 :=
  box27031_11_gram375_run0_eq

def box27031_11_gram375 : Tree 12 := .close 17 0x209492749074907292a1a971714021407420429792a1a97121a0a14042a0a470a270
private theorem box27031_11_gram375_checked : box27031_11_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram374_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram375_run (by decide +kernel)

private def box27031_11_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram374_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram376_run0 : Option (Grid 12) := box27031_11_gram376_run0Rows.map Grid.ofRows
private theorem box27031_11_gram376_run0_eq : (box27031_11_gram374_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram376_run0 := by decide +kernel

private theorem box27031_11_gram376_run : box27031_11_gram374_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram376_run0 :=
  box27031_11_gram376_run0_eq

private def box27031_11_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram376_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram376_left : Option (Grid 12) := box27031_11_gram376_leftRows.map Grid.ofRows
private theorem box27031_11_gram376_left_eq : splitChild? row27031Orientation.signs box27031_11_gram376_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram376_left := by decide +kernel

private def box27031_11_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram376_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram376_right : Option (Grid 12) := box27031_11_gram376_rightRows.map Grid.ofRows
private theorem box27031_11_gram376_right_eq : splitChild? row27031Orientation.signs box27031_11_gram376_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram376_right := by decide +kernel

private def box27031_11_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram376_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_11_gram377_run0 : Option (Grid 12) := box27031_11_gram377_run0Rows.map Grid.ofRows
private theorem box27031_11_gram377_run0_eq : (box27031_11_gram376_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_11_gram377_run0 := by decide +kernel

private theorem box27031_11_gram377_run : box27031_11_gram376_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_11_gram377_run0 :=
  box27031_11_gram377_run0_eq

def box27031_11_gram377 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_11_gram377_checked : box27031_11_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram376_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram377_run (by decide +kernel)

private def box27031_11_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram376_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_11_gram378_run0 : Option (Grid 12) := box27031_11_gram378_run0Rows.map Grid.ofRows
private theorem box27031_11_gram378_run0_eq : (box27031_11_gram376_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470)) = box27031_11_gram378_run0 := by decide +kernel

private theorem box27031_11_gram378_run : box27031_11_gram376_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470) = box27031_11_gram378_run0 :=
  box27031_11_gram378_run0_eq

def box27031_11_gram378 : Tree 12 := .close 6 0x907292a0a97090a4a974a470
private theorem box27031_11_gram378_checked : box27031_11_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram376_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram378_run (by decide +kernel)

def box27031_11_gram376 : Tree 12 := .split 1 0xa270 4 7 (-139699185165479) box27031_11_gram377 box27031_11_gram378
private theorem box27031_11_gram376_checked : box27031_11_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram374_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram376_run box27031_11_gram376_left_eq box27031_11_gram376_right_eq box27031_11_gram377_checked box27031_11_gram378_checked

def box27031_11_gram374 : Tree 12 := .split 5 0x904191747140713073a0 0 10 (2309230584299) box27031_11_gram375 box27031_11_gram376
private theorem box27031_11_gram374_checked : box27031_11_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram372_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram374_run box27031_11_gram374_left_eq box27031_11_gram374_right_eq box27031_11_gram375_checked box27031_11_gram376_checked

def box27031_11_gram372 : Tree 12 := .split 0 0x0 0 7 (58456036110840) box27031_11_gram373 box27031_11_gram374
private theorem box27031_11_gram372_checked : box27031_11_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram360_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram372_run box27031_11_gram372_left_eq box27031_11_gram372_right_eq box27031_11_gram373_checked box27031_11_gram374_checked

def box27031_11_gram360 : Tree 12 := .split 2 0x73a0a430 4 7 (-162539828117555) box27031_11_gram361 box27031_11_gram372
private theorem box27031_11_gram360_checked : box27031_11_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram359_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram360_run box27031_11_gram360_left_eq box27031_11_gram360_right_eq box27031_11_gram361_checked box27031_11_gram372_checked

private def box27031_11_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram359_right.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_11_gram379_run0 : Option (Grid 12) := box27031_11_gram379_run0Rows.map Grid.ofRows
private theorem box27031_11_gram379_run0_eq : (box27031_11_gram359_right.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_11_gram379_run0 := by decide +kernel

private theorem box27031_11_gram379_run : box27031_11_gram359_right.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_11_gram379_run0 :=
  box27031_11_gram379_run0_eq

private def box27031_11_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram379_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram379_left : Option (Grid 12) := box27031_11_gram379_leftRows.map Grid.ofRows
private theorem box27031_11_gram379_left_eq : splitChild? row27031Orientation.signs box27031_11_gram379_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram379_left := by decide +kernel

private def box27031_11_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram379_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram379_right : Option (Grid 12) := box27031_11_gram379_rightRows.map Grid.ofRows
private theorem box27031_11_gram379_right_eq : splitChild? row27031Orientation.signs box27031_11_gram379_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram379_right := by decide +kernel

private def box27031_11_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram379_left.bind (run row27031Orientation.signs 3 0x54a1a140a497))).map Grid.toRows)
private def box27031_11_gram380_run0 : Option (Grid 12) := box27031_11_gram380_run0Rows.map Grid.ofRows
private theorem box27031_11_gram380_run0_eq : (box27031_11_gram379_left.bind (run row27031Orientation.signs 3 0x54a1a140a497)) = box27031_11_gram380_run0 := by decide +kernel

private theorem box27031_11_gram380_run : box27031_11_gram379_left.bind (run row27031Orientation.signs 3 0x54a1a140a497) = box27031_11_gram380_run0 :=
  box27031_11_gram380_run0_eq

private def box27031_11_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram380_run0 0 0 0 7 (58456036110840) false).map Grid.toRows)
private def box27031_11_gram380_left : Option (Grid 12) := box27031_11_gram380_leftRows.map Grid.ofRows
private theorem box27031_11_gram380_left_eq : splitChild? row27031Orientation.signs box27031_11_gram380_run0 0 0 0 7 (58456036110840) false = box27031_11_gram380_left := by decide +kernel

private def box27031_11_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram380_run0 0 0 0 7 (58456036110840) true).map Grid.toRows)
private def box27031_11_gram380_right : Option (Grid 12) := box27031_11_gram380_rightRows.map Grid.ofRows
private theorem box27031_11_gram380_right_eq : splitChild? row27031Orientation.signs box27031_11_gram380_run0 0 0 0 7 (58456036110840) true = box27031_11_gram380_right := by decide +kernel

private def box27031_11_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram380_left.bind (run row27031Orientation.signs 10 0x541050a4541050a49041541050a4917490727130))).map Grid.toRows)
private def box27031_11_gram381_run0 : Option (Grid 12) := box27031_11_gram381_run0Rows.map Grid.ofRows
private theorem box27031_11_gram381_run0_eq : (box27031_11_gram380_left.bind (run row27031Orientation.signs 10 0x541050a4541050a49041541050a4917490727130)) = box27031_11_gram381_run0 := by decide +kernel

private theorem box27031_11_gram381_run : box27031_11_gram380_left.bind (run row27031Orientation.signs 10 0x541050a4541050a49041541050a4917490727130) = box27031_11_gram381_run0 :=
  box27031_11_gram381_run0_eq

private def box27031_11_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram381_run0 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram381_left : Option (Grid 12) := box27031_11_gram381_leftRows.map Grid.ofRows
private theorem box27031_11_gram381_left_eq : splitChild? row27031Orientation.signs box27031_11_gram381_run0 0 0 0 10 (49093751607856) false = box27031_11_gram381_left := by decide +kernel

private def box27031_11_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram381_run0 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram381_right : Option (Grid 12) := box27031_11_gram381_rightRows.map Grid.ofRows
private theorem box27031_11_gram381_right_eq : splitChild? row27031Orientation.signs box27031_11_gram381_run0 0 0 0 10 (49093751607856) true = box27031_11_gram381_right := by decide +kernel

private def box27031_11_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram381_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_11_gram382_run0 : Option (Grid 12) := box27031_11_gram382_run0Rows.map Grid.ofRows
private theorem box27031_11_gram382_run0_eq : (box27031_11_gram381_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_11_gram382_run0 := by decide +kernel

private theorem box27031_11_gram382_run : box27031_11_gram381_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_11_gram382_run0 :=
  box27031_11_gram382_run0_eq

private def box27031_11_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram382_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram382_left : Option (Grid 12) := box27031_11_gram382_leftRows.map Grid.ofRows
private theorem box27031_11_gram382_left_eq : splitChild? row27031Orientation.signs box27031_11_gram382_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram382_left := by decide +kernel

private def box27031_11_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram382_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram382_right : Option (Grid 12) := box27031_11_gram382_rightRows.map Grid.ofRows
private theorem box27031_11_gram382_right_eq : splitChild? row27031Orientation.signs box27031_11_gram382_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram382_right := by decide +kernel

private def box27031_11_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram382_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974))).map Grid.toRows)
private def box27031_11_gram383_run0 : Option (Grid 12) := box27031_11_gram383_run0Rows.map Grid.ofRows
private theorem box27031_11_gram383_run0_eq : (box27031_11_gram382_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974)) = box27031_11_gram383_run0 := by decide +kernel

private theorem box27031_11_gram383_run : box27031_11_gram382_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974) = box27031_11_gram383_run0 :=
  box27031_11_gram383_run0_eq

def box27031_11_gram383 : Tree 12 := .close 5 0xa970a940a49790a4a974
private theorem box27031_11_gram383_checked : box27031_11_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram382_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram383_run (by decide +kernel)

private def box27031_11_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram382_right.bind (run row27031Orientation.signs 4 0xa970a94090a4a974))).map Grid.toRows)
private def box27031_11_gram384_run0 : Option (Grid 12) := box27031_11_gram384_run0Rows.map Grid.ofRows
private theorem box27031_11_gram384_run0_eq : (box27031_11_gram382_right.bind (run row27031Orientation.signs 4 0xa970a94090a4a974)) = box27031_11_gram384_run0 := by decide +kernel

private theorem box27031_11_gram384_run : box27031_11_gram382_right.bind (run row27031Orientation.signs 4 0xa970a94090a4a974) = box27031_11_gram384_run0 :=
  box27031_11_gram384_run0_eq

def box27031_11_gram384 : Tree 12 := .close 4 0xa970a94090a4a974
private theorem box27031_11_gram384_checked : box27031_11_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram382_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram384_run (by decide +kernel)

def box27031_11_gram382 : Tree 12 := .split 1 0xa430 4 7 (-185380471069631) box27031_11_gram383 box27031_11_gram384
private theorem box27031_11_gram382_checked : box27031_11_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram381_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram382_run box27031_11_gram382_left_eq box27031_11_gram382_right_eq box27031_11_gram383_checked box27031_11_gram384_checked

private def box27031_11_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram381_right.bind (run row27031Orientation.signs 6 0x40a550a4a05454a0a450a430))).map Grid.toRows)
private def box27031_11_gram385_run0 : Option (Grid 12) := box27031_11_gram385_run0Rows.map Grid.ofRows
private theorem box27031_11_gram385_run0_eq : (box27031_11_gram381_right.bind (run row27031Orientation.signs 6 0x40a550a4a05454a0a450a430)) = box27031_11_gram385_run0 := by decide +kernel

private theorem box27031_11_gram385_run : box27031_11_gram381_right.bind (run row27031Orientation.signs 6 0x40a550a4a05454a0a450a430) = box27031_11_gram385_run0 :=
  box27031_11_gram385_run0_eq

def box27031_11_gram385 : Tree 12 := .close 6 0x40a550a4a05454a0a450a430
private theorem box27031_11_gram385_checked : box27031_11_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram381_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram385_run (by decide +kernel)

def box27031_11_gram381 : Tree 12 := .split 10 0x541050a4541050a49041541050a4917490727130 0 10 (49093751607856) box27031_11_gram382 box27031_11_gram385
private theorem box27031_11_gram381_checked : box27031_11_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram380_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram381_run box27031_11_gram381_left_eq box27031_11_gram381_right_eq box27031_11_gram382_checked box27031_11_gram385_checked

private def box27031_11_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram380_right.bind (run row27031Orientation.signs 10 0x541050a4541050a45410904150a4917471307340))).map Grid.toRows)
private def box27031_11_gram386_run0 : Option (Grid 12) := box27031_11_gram386_run0Rows.map Grid.ofRows
private theorem box27031_11_gram386_run0_eq : (box27031_11_gram380_right.bind (run row27031Orientation.signs 10 0x541050a4541050a45410904150a4917471307340)) = box27031_11_gram386_run0 := by decide +kernel

private theorem box27031_11_gram386_run : box27031_11_gram380_right.bind (run row27031Orientation.signs 10 0x541050a4541050a45410904150a4917471307340) = box27031_11_gram386_run0 :=
  box27031_11_gram386_run0_eq

private def box27031_11_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram386_run0 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram386_left : Option (Grid 12) := box27031_11_gram386_leftRows.map Grid.ofRows
private theorem box27031_11_gram386_left_eq : splitChild? row27031Orientation.signs box27031_11_gram386_run0 0 0 0 10 (49093751607856) false = box27031_11_gram386_left := by decide +kernel

private def box27031_11_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram386_run0 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram386_right : Option (Grid 12) := box27031_11_gram386_rightRows.map Grid.ofRows
private theorem box27031_11_gram386_right_eq : splitChild? row27031Orientation.signs box27031_11_gram386_run0 0 0 0 10 (49093751607856) true = box27031_11_gram386_right := by decide +kernel

private def box27031_11_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram386_left.bind (run row27031Orientation.signs 7 0x42312130327042a032a0a270a430))).map Grid.toRows)
private def box27031_11_gram387_run0 : Option (Grid 12) := box27031_11_gram387_run0Rows.map Grid.ofRows
private theorem box27031_11_gram387_run0_eq : (box27031_11_gram386_left.bind (run row27031Orientation.signs 7 0x42312130327042a032a0a270a430)) = box27031_11_gram387_run0 := by decide +kernel

private theorem box27031_11_gram387_run : box27031_11_gram386_left.bind (run row27031Orientation.signs 7 0x42312130327042a032a0a270a430) = box27031_11_gram387_run0 :=
  box27031_11_gram387_run0_eq

private def box27031_11_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram387_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram387_left : Option (Grid 12) := box27031_11_gram387_leftRows.map Grid.ofRows
private theorem box27031_11_gram387_left_eq : splitChild? row27031Orientation.signs box27031_11_gram387_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram387_left := by decide +kernel

private def box27031_11_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram387_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram387_right : Option (Grid 12) := box27031_11_gram387_rightRows.map Grid.ofRows
private theorem box27031_11_gram387_right_eq : splitChild? row27031Orientation.signs box27031_11_gram387_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram387_right := by decide +kernel

private def box27031_11_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram387_left.bind (run row27031Orientation.signs 5 0xa420429792a4a974a470))).map Grid.toRows)
private def box27031_11_gram388_run0 : Option (Grid 12) := box27031_11_gram388_run0Rows.map Grid.ofRows
private theorem box27031_11_gram388_run0_eq : (box27031_11_gram387_left.bind (run row27031Orientation.signs 5 0xa420429792a4a974a470)) = box27031_11_gram388_run0 := by decide +kernel

private theorem box27031_11_gram388_run : box27031_11_gram387_left.bind (run row27031Orientation.signs 5 0xa420429792a4a974a470) = box27031_11_gram388_run0 :=
  box27031_11_gram388_run0_eq

def box27031_11_gram388 : Tree 12 := .close 5 0xa420429792a4a974a470
private theorem box27031_11_gram388_checked : box27031_11_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram387_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram388_run (by decide +kernel)

private def box27031_11_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram387_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974))).map Grid.toRows)
private def box27031_11_gram389_run0 : Option (Grid 12) := box27031_11_gram389_run0Rows.map Grid.ofRows
private theorem box27031_11_gram389_run0_eq : (box27031_11_gram387_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974)) = box27031_11_gram389_run0 := by decide +kernel

private theorem box27031_11_gram389_run : box27031_11_gram387_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974) = box27031_11_gram389_run0 :=
  box27031_11_gram389_run0_eq

def box27031_11_gram389 : Tree 12 := .close 4 0x907292a790a4a974
private theorem box27031_11_gram389_checked : box27031_11_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram387_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram389_run (by decide +kernel)

def box27031_11_gram387 : Tree 12 := .split 7 0x42312130327042a032a0a270a430 4 7 (-185380471069631) box27031_11_gram388 box27031_11_gram389
private theorem box27031_11_gram387_checked : box27031_11_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram386_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram387_run box27031_11_gram387_left_eq box27031_11_gram387_right_eq box27031_11_gram388_checked box27031_11_gram389_checked

private def box27031_11_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram386_right.bind (run row27031Orientation.signs 6 0x40a550a4a05454a0a450a430))).map Grid.toRows)
private def box27031_11_gram390_run0 : Option (Grid 12) := box27031_11_gram390_run0Rows.map Grid.ofRows
private theorem box27031_11_gram390_run0_eq : (box27031_11_gram386_right.bind (run row27031Orientation.signs 6 0x40a550a4a05454a0a450a430)) = box27031_11_gram390_run0 := by decide +kernel

private theorem box27031_11_gram390_run : box27031_11_gram386_right.bind (run row27031Orientation.signs 6 0x40a550a4a05454a0a450a430) = box27031_11_gram390_run0 :=
  box27031_11_gram390_run0_eq

def box27031_11_gram390 : Tree 12 := .close 6 0x40a550a4a05454a0a450a430
private theorem box27031_11_gram390_checked : box27031_11_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram386_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram390_run (by decide +kernel)

def box27031_11_gram386 : Tree 12 := .split 10 0x541050a4541050a45410904150a4917471307340 0 10 (49093751607856) box27031_11_gram387 box27031_11_gram390
private theorem box27031_11_gram386_checked : box27031_11_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram380_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram386_run box27031_11_gram386_left_eq box27031_11_gram386_right_eq box27031_11_gram387_checked box27031_11_gram390_checked

def box27031_11_gram380 : Tree 12 := .split 3 0x54a1a140a497 0 7 (58456036110840) box27031_11_gram381 box27031_11_gram386
private theorem box27031_11_gram380_checked : box27031_11_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram379_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram380_run box27031_11_gram380_left_eq box27031_11_gram380_right_eq box27031_11_gram381_checked box27031_11_gram386_checked

private theorem box27031_11_gram391_run : box27031_11_gram379_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram379_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram379_right

private def box27031_11_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram379_right 0 0 0 7 (58456036110840) false).map Grid.toRows)
private def box27031_11_gram391_left : Option (Grid 12) := box27031_11_gram391_leftRows.map Grid.ofRows
private theorem box27031_11_gram391_left_eq : splitChild? row27031Orientation.signs box27031_11_gram379_right 0 0 0 7 (58456036110840) false = box27031_11_gram391_left := by decide +kernel

private def box27031_11_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram379_right 0 0 0 7 (58456036110840) true).map Grid.toRows)
private def box27031_11_gram391_right : Option (Grid 12) := box27031_11_gram391_rightRows.map Grid.ofRows
private theorem box27031_11_gram391_right_eq : splitChild? row27031Orientation.signs box27031_11_gram379_right 0 0 0 7 (58456036110840) true = box27031_11_gram391_right := by decide +kernel

private def box27031_11_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram391_left.bind (run row27031Orientation.signs 13 0x42313210213032102130917450739072a4703270734071407130))).map Grid.toRows)
private def box27031_11_gram392_run0 : Option (Grid 12) := box27031_11_gram392_run0Rows.map Grid.ofRows
private theorem box27031_11_gram392_run0_eq : (box27031_11_gram391_left.bind (run row27031Orientation.signs 13 0x42313210213032102130917450739072a4703270734071407130)) = box27031_11_gram392_run0 := by decide +kernel

private theorem box27031_11_gram392_run : box27031_11_gram391_left.bind (run row27031Orientation.signs 13 0x42313210213032102130917450739072a4703270734071407130) = box27031_11_gram392_run0 :=
  box27031_11_gram392_run0_eq

private def box27031_11_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram392_run0 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram392_left : Option (Grid 12) := box27031_11_gram392_leftRows.map Grid.ofRows
private theorem box27031_11_gram392_left_eq : splitChild? row27031Orientation.signs box27031_11_gram392_run0 0 0 0 10 (49093751607856) false = box27031_11_gram392_left := by decide +kernel

private def box27031_11_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram392_run0 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram392_right : Option (Grid 12) := box27031_11_gram392_rightRows.map Grid.ofRows
private theorem box27031_11_gram392_right_eq : splitChild? row27031Orientation.signs box27031_11_gram392_run0 0 0 0 10 (49093751607856) true = box27031_11_gram392_right := by decide +kernel

private def box27031_11_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram392_left.bind (run row27031Orientation.signs 32 0x4297423192a07490a9709270214032104297907492314231903121404297935490439231541050a493549541541095a750a47540541050a4541050a4541050a4541050a49341541091a450a454a1a140a470a270))).map Grid.toRows)
private def box27031_11_gram393_run0 : Option (Grid 12) := box27031_11_gram393_run0Rows.map Grid.ofRows
private theorem box27031_11_gram393_run0_eq : (box27031_11_gram392_left.bind (run row27031Orientation.signs 32 0x4297423192a07490a9709270214032104297907492314231903121404297935490439231541050a493549541541095a750a47540541050a4541050a4541050a4541050a49341541091a450a454a1a140a470a270)) = box27031_11_gram393_run0 := by decide +kernel

private def box27031_11_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram393_run0.bind (run row27031Orientation.signs 10 0x4297423192a07490a97092702140321042979074))).map Grid.toRows)
private def box27031_11_gram393_run32 : Option (Grid 12) := box27031_11_gram393_run32Rows.map Grid.ofRows
private theorem box27031_11_gram393_run32_eq : (box27031_11_gram393_run0.bind (run row27031Orientation.signs 10 0x4297423192a07490a97092702140321042979074)) = box27031_11_gram393_run32 := by decide +kernel

private theorem box27031_11_gram393_run : box27031_11_gram392_left.bind (run row27031Orientation.signs 42 0x4297423192a07490a9709270214032104297907492314231903121404297935490439231541050a493549541541095a750a47540541050a4541050a4541050a4541050a49341541091a450a454a1a140a470a270) = box27031_11_gram393_run32 :=
  run_from_eq row27031Orientation.signs 32 10 0x4297423192a07490a9709270214032104297907492314231903121404297935490439231541050a493549541541095a750a47540541050a4541050a4541050a4541050a49341541091a450a454a1a140a470a270 box27031_11_gram393_run0_eq (box27031_11_gram393_run32_eq)

def box27031_11_gram393 : Tree 12 := .close 42 0x4297423192a07490a9709270214032104297907492314231903121404297935490439231541050a493549541541095a750a47540541050a4541050a4541050a4541050a49341541091a450a454a1a140a470a270
private theorem box27031_11_gram393_checked : box27031_11_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram392_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram393_run (by decide +kernel)

private def box27031_11_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram392_right.bind (run row27031Orientation.signs 8 0xa051504154a050a454a1a45154a0a140))).map Grid.toRows)
private def box27031_11_gram394_run0 : Option (Grid 12) := box27031_11_gram394_run0Rows.map Grid.ofRows
private theorem box27031_11_gram394_run0_eq : (box27031_11_gram392_right.bind (run row27031Orientation.signs 8 0xa051504154a050a454a1a45154a0a140)) = box27031_11_gram394_run0 := by decide +kernel

private theorem box27031_11_gram394_run : box27031_11_gram392_right.bind (run row27031Orientation.signs 8 0xa051504154a050a454a1a45154a0a140) = box27031_11_gram394_run0 :=
  box27031_11_gram394_run0_eq

def box27031_11_gram394 : Tree 12 := .close 8 0xa051504154a050a454a1a45154a0a140
private theorem box27031_11_gram394_checked : box27031_11_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram392_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram394_run (by decide +kernel)

def box27031_11_gram392 : Tree 12 := .split 13 0x42313210213032102130917450739072a4703270734071407130 0 10 (49093751607856) box27031_11_gram393 box27031_11_gram394
private theorem box27031_11_gram392_checked : box27031_11_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram391_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram392_run box27031_11_gram392_left_eq box27031_11_gram392_right_eq box27031_11_gram393_checked box27031_11_gram394_checked

private def box27031_11_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram391_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_11_gram395_run0 : Option (Grid 12) := box27031_11_gram395_run0Rows.map Grid.ofRows
private theorem box27031_11_gram395_run0_eq : (box27031_11_gram391_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_11_gram395_run0 := by decide +kernel

private theorem box27031_11_gram395_run : box27031_11_gram391_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_11_gram395_run0 :=
  box27031_11_gram395_run0_eq

private def box27031_11_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram395_run0 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram395_left : Option (Grid 12) := box27031_11_gram395_leftRows.map Grid.ofRows
private theorem box27031_11_gram395_left_eq : splitChild? row27031Orientation.signs box27031_11_gram395_run0 0 0 0 10 (49093751607856) false = box27031_11_gram395_left := by decide +kernel

private def box27031_11_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram395_run0 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram395_right : Option (Grid 12) := box27031_11_gram395_rightRows.map Grid.ofRows
private theorem box27031_11_gram395_right_eq : splitChild? row27031Orientation.signs box27031_11_gram395_run0 0 0 0 10 (49093751607856) true = box27031_11_gram395_right := by decide +kernel

private def box27031_11_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram395_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram396_run0 : Option (Grid 12) := box27031_11_gram396_run0Rows.map Grid.ofRows
private theorem box27031_11_gram396_run0_eq : (box27031_11_gram395_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram396_run0 := by decide +kernel

private theorem box27031_11_gram396_run : box27031_11_gram395_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram396_run0 :=
  box27031_11_gram396_run0_eq

private def box27031_11_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram396_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram396_left : Option (Grid 12) := box27031_11_gram396_leftRows.map Grid.ofRows
private theorem box27031_11_gram396_left_eq : splitChild? row27031Orientation.signs box27031_11_gram396_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram396_left := by decide +kernel

private def box27031_11_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram396_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram396_right : Option (Grid 12) := box27031_11_gram396_rightRows.map Grid.ofRows
private theorem box27031_11_gram396_right_eq : splitChild? row27031Orientation.signs box27031_11_gram396_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram396_right := by decide +kernel

private def box27031_11_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram396_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_11_gram397_run0 : Option (Grid 12) := box27031_11_gram397_run0Rows.map Grid.ofRows
private theorem box27031_11_gram397_run0_eq : (box27031_11_gram396_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_11_gram397_run0 := by decide +kernel

private theorem box27031_11_gram397_run : box27031_11_gram396_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_11_gram397_run0 :=
  box27031_11_gram397_run0_eq

def box27031_11_gram397 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_11_gram397_checked : box27031_11_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram396_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram397_run (by decide +kernel)

private def box27031_11_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram396_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_11_gram398_run0 : Option (Grid 12) := box27031_11_gram398_run0Rows.map Grid.ofRows
private theorem box27031_11_gram398_run0_eq : (box27031_11_gram396_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_11_gram398_run0 := by decide +kernel

private theorem box27031_11_gram398_run : box27031_11_gram396_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_11_gram398_run0 :=
  box27031_11_gram398_run0_eq

def box27031_11_gram398 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_11_gram398_checked : box27031_11_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram396_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram398_run (by decide +kernel)

def box27031_11_gram396 : Tree 12 := .split 1 0xa270 4 7 (-139699185165479) box27031_11_gram397 box27031_11_gram398
private theorem box27031_11_gram396_checked : box27031_11_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram395_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram396_run box27031_11_gram396_left_eq box27031_11_gram396_right_eq box27031_11_gram397_checked box27031_11_gram398_checked

private def box27031_11_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram395_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram399_run0 : Option (Grid 12) := box27031_11_gram399_run0Rows.map Grid.ofRows
private theorem box27031_11_gram399_run0_eq : (box27031_11_gram395_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram399_run0 := by decide +kernel

private theorem box27031_11_gram399_run : box27031_11_gram395_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram399_run0 :=
  box27031_11_gram399_run0_eq

private def box27031_11_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram399_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram399_left : Option (Grid 12) := box27031_11_gram399_leftRows.map Grid.ofRows
private theorem box27031_11_gram399_left_eq : splitChild? row27031Orientation.signs box27031_11_gram399_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram399_left := by decide +kernel

private def box27031_11_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram399_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram399_right : Option (Grid 12) := box27031_11_gram399_rightRows.map Grid.ofRows
private theorem box27031_11_gram399_right_eq : splitChild? row27031Orientation.signs box27031_11_gram399_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram399_right := by decide +kernel

private def box27031_11_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram399_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_11_gram400_run0 : Option (Grid 12) := box27031_11_gram400_run0Rows.map Grid.ofRows
private theorem box27031_11_gram400_run0_eq : (box27031_11_gram399_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_11_gram400_run0 := by decide +kernel

private theorem box27031_11_gram400_run : box27031_11_gram399_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_11_gram400_run0 :=
  box27031_11_gram400_run0_eq

def box27031_11_gram400 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_11_gram400_checked : box27031_11_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram399_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram400_run (by decide +kernel)

private def box27031_11_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram399_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_11_gram401_run0 : Option (Grid 12) := box27031_11_gram401_run0Rows.map Grid.ofRows
private theorem box27031_11_gram401_run0_eq : (box27031_11_gram399_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_11_gram401_run0 := by decide +kernel

private theorem box27031_11_gram401_run : box27031_11_gram399_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_11_gram401_run0 :=
  box27031_11_gram401_run0_eq

def box27031_11_gram401 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_11_gram401_checked : box27031_11_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram399_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram401_run (by decide +kernel)

def box27031_11_gram399 : Tree 12 := .split 1 0xa270 4 7 (-139699185165479) box27031_11_gram400 box27031_11_gram401
private theorem box27031_11_gram399_checked : box27031_11_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram395_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram399_run box27031_11_gram399_left_eq box27031_11_gram399_right_eq box27031_11_gram400_checked box27031_11_gram401_checked

def box27031_11_gram395 : Tree 12 := .split 4 0x9041917471407130 0 10 (49093751607856) box27031_11_gram396 box27031_11_gram399
private theorem box27031_11_gram395_checked : box27031_11_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram391_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram395_run box27031_11_gram395_left_eq box27031_11_gram395_right_eq box27031_11_gram396_checked box27031_11_gram399_checked

def box27031_11_gram391 : Tree 12 := .split 0 0x0 0 7 (58456036110840) box27031_11_gram392 box27031_11_gram395
private theorem box27031_11_gram391_checked : box27031_11_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram379_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram391_run box27031_11_gram391_left_eq box27031_11_gram391_right_eq box27031_11_gram392_checked box27031_11_gram395_checked

def box27031_11_gram379 : Tree 12 := .split 2 0x73a0a430 4 7 (-162539828117555) box27031_11_gram380 box27031_11_gram391
private theorem box27031_11_gram379_checked : box27031_11_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram359_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram379_run box27031_11_gram379_left_eq box27031_11_gram379_right_eq box27031_11_gram380_checked box27031_11_gram391_checked

def box27031_11_gram359 : Tree 12 := .split 3 0x907242707340 0 10 (25701491096078) box27031_11_gram360 box27031_11_gram379
private theorem box27031_11_gram359_checked : box27031_11_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram358_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram359_run box27031_11_gram359_left_eq box27031_11_gram359_right_eq box27031_11_gram360_checked box27031_11_gram379_checked

private theorem box27031_11_gram402_run : box27031_11_gram358_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram358_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram358_right

private def box27031_11_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram358_right 0 0 0 10 (25701491096078) false).map Grid.toRows)
private def box27031_11_gram402_left : Option (Grid 12) := box27031_11_gram402_leftRows.map Grid.ofRows
private theorem box27031_11_gram402_left_eq : splitChild? row27031Orientation.signs box27031_11_gram358_right 0 0 0 10 (25701491096078) false = box27031_11_gram402_left := by decide +kernel

private def box27031_11_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram358_right 0 0 0 10 (25701491096078) true).map Grid.toRows)
private def box27031_11_gram402_right : Option (Grid 12) := box27031_11_gram402_rightRows.map Grid.ofRows
private theorem box27031_11_gram402_right_eq : splitChild? row27031Orientation.signs box27031_11_gram358_right 0 0 0 10 (25701491096078) true = box27031_11_gram402_right := by decide +kernel

private def box27031_11_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram402_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_11_gram403_run0 : Option (Grid 12) := box27031_11_gram403_run0Rows.map Grid.ofRows
private theorem box27031_11_gram403_run0_eq : (box27031_11_gram402_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_11_gram403_run0 := by decide +kernel

private theorem box27031_11_gram403_run : box27031_11_gram402_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_11_gram403_run0 :=
  box27031_11_gram403_run0_eq

private def box27031_11_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram403_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram403_left : Option (Grid 12) := box27031_11_gram403_leftRows.map Grid.ofRows
private theorem box27031_11_gram403_left_eq : splitChild? row27031Orientation.signs box27031_11_gram403_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram403_left := by decide +kernel

private def box27031_11_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram403_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram403_right : Option (Grid 12) := box27031_11_gram403_rightRows.map Grid.ofRows
private theorem box27031_11_gram403_right_eq : splitChild? row27031Orientation.signs box27031_11_gram403_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram403_right := by decide +kernel

private def box27031_11_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram403_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140))).map Grid.toRows)
private def box27031_11_gram404_run0 : Option (Grid 12) := box27031_11_gram404_run0Rows.map Grid.ofRows
private theorem box27031_11_gram404_run0_eq : (box27031_11_gram403_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140)) = box27031_11_gram404_run0 := by decide +kernel

private theorem box27031_11_gram404_run : box27031_11_gram403_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140) = box27031_11_gram404_run0 :=
  box27031_11_gram404_run0_eq

private def box27031_11_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram404_run0 0 0 0 7 (123788471683457) false).map Grid.toRows)
private def box27031_11_gram404_left : Option (Grid 12) := box27031_11_gram404_leftRows.map Grid.ofRows
private theorem box27031_11_gram404_left_eq : splitChild? row27031Orientation.signs box27031_11_gram404_run0 0 0 0 7 (123788471683457) false = box27031_11_gram404_left := by decide +kernel

private def box27031_11_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram404_run0 0 0 0 7 (123788471683457) true).map Grid.toRows)
private def box27031_11_gram404_right : Option (Grid 12) := box27031_11_gram404_rightRows.map Grid.ofRows
private theorem box27031_11_gram404_right_eq : splitChild? row27031Orientation.signs box27031_11_gram404_run0 0 0 0 7 (123788471683457) true = box27031_11_gram404_right := by decide +kernel

private def box27031_11_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram404_left.bind (run row27031Orientation.signs 3 0x904191747140))).map Grid.toRows)
private def box27031_11_gram405_run0 : Option (Grid 12) := box27031_11_gram405_run0Rows.map Grid.ofRows
private theorem box27031_11_gram405_run0_eq : (box27031_11_gram404_left.bind (run row27031Orientation.signs 3 0x904191747140)) = box27031_11_gram405_run0 := by decide +kernel

private theorem box27031_11_gram405_run : box27031_11_gram404_left.bind (run row27031Orientation.signs 3 0x904191747140) = box27031_11_gram405_run0 :=
  box27031_11_gram405_run0_eq

private def box27031_11_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram405_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram405_left : Option (Grid 12) := box27031_11_gram405_leftRows.map Grid.ofRows
private theorem box27031_11_gram405_left_eq : splitChild? row27031Orientation.signs box27031_11_gram405_run0 0 0 0 10 (2309230584299) false = box27031_11_gram405_left := by decide +kernel

private def box27031_11_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram405_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram405_right : Option (Grid 12) := box27031_11_gram405_rightRows.map Grid.ofRows
private theorem box27031_11_gram405_right_eq : splitChild? row27031Orientation.signs box27031_11_gram405_run0 0 0 0 10 (2309230584299) true = box27031_11_gram405_right := by decide +kernel

private def box27031_11_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram405_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_11_gram406_run0 : Option (Grid 12) := box27031_11_gram406_run0Rows.map Grid.ofRows
private theorem box27031_11_gram406_run0_eq : (box27031_11_gram405_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_11_gram406_run0 := by decide +kernel

private theorem box27031_11_gram406_run : box27031_11_gram405_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_11_gram406_run0 :=
  box27031_11_gram406_run0_eq

private def box27031_11_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram406_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram406_left : Option (Grid 12) := box27031_11_gram406_leftRows.map Grid.ofRows
private theorem box27031_11_gram406_left_eq : splitChild? row27031Orientation.signs box27031_11_gram406_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram406_left := by decide +kernel

private def box27031_11_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram406_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram406_right : Option (Grid 12) := box27031_11_gram406_rightRows.map Grid.ofRows
private theorem box27031_11_gram406_right_eq : splitChild? row27031Orientation.signs box27031_11_gram406_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram406_right := by decide +kernel

private def box27031_11_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram406_left.bind (run row27031Orientation.signs 6 0x9072924090a4a97442a0a470))).map Grid.toRows)
private def box27031_11_gram407_run0 : Option (Grid 12) := box27031_11_gram407_run0Rows.map Grid.ofRows
private theorem box27031_11_gram407_run0_eq : (box27031_11_gram406_left.bind (run row27031Orientation.signs 6 0x9072924090a4a97442a0a470)) = box27031_11_gram407_run0 := by decide +kernel

private theorem box27031_11_gram407_run : box27031_11_gram406_left.bind (run row27031Orientation.signs 6 0x9072924090a4a97442a0a470) = box27031_11_gram407_run0 :=
  box27031_11_gram407_run0_eq

def box27031_11_gram407 : Tree 12 := .close 6 0x9072924090a4a97442a0a470
private theorem box27031_11_gram407_checked : box27031_11_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram406_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram407_run (by decide +kernel)

private def box27031_11_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram406_right.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140))).map Grid.toRows)
private def box27031_11_gram408_run0 : Option (Grid 12) := box27031_11_gram408_run0Rows.map Grid.ofRows
private theorem box27031_11_gram408_run0_eq : (box27031_11_gram406_right.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140)) = box27031_11_gram408_run0 := by decide +kernel

private theorem box27031_11_gram408_run : box27031_11_gram406_right.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140) = box27031_11_gram408_run0 :=
  box27031_11_gram408_run0_eq

def box27031_11_gram408 : Tree 12 := .close 9 0x90749072924090a4a974907142a0a4707140
private theorem box27031_11_gram408_checked : box27031_11_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram406_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram408_run (by decide +kernel)

def box27031_11_gram406 : Tree 12 := .split 2 0xa270a430 4 7 (-185380471069631) box27031_11_gram407 box27031_11_gram408
private theorem box27031_11_gram406_checked : box27031_11_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram405_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram406_run box27031_11_gram406_left_eq box27031_11_gram406_right_eq box27031_11_gram407_checked box27031_11_gram408_checked

private def box27031_11_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram405_right.bind (run row27031Orientation.signs 3 0xa470a270a430))).map Grid.toRows)
private def box27031_11_gram409_run0 : Option (Grid 12) := box27031_11_gram409_run0Rows.map Grid.ofRows
private theorem box27031_11_gram409_run0_eq : (box27031_11_gram405_right.bind (run row27031Orientation.signs 3 0xa470a270a430)) = box27031_11_gram409_run0 := by decide +kernel

private theorem box27031_11_gram409_run : box27031_11_gram405_right.bind (run row27031Orientation.signs 3 0xa470a270a430) = box27031_11_gram409_run0 :=
  box27031_11_gram409_run0_eq

private def box27031_11_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram409_run0 0 0 4 7 (-185380471069631) false).map Grid.toRows)
private def box27031_11_gram409_left : Option (Grid 12) := box27031_11_gram409_leftRows.map Grid.ofRows
private theorem box27031_11_gram409_left_eq : splitChild? row27031Orientation.signs box27031_11_gram409_run0 0 0 4 7 (-185380471069631) false = box27031_11_gram409_left := by decide +kernel

private def box27031_11_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram409_run0 0 0 4 7 (-185380471069631) true).map Grid.toRows)
private def box27031_11_gram409_right : Option (Grid 12) := box27031_11_gram409_rightRows.map Grid.ofRows
private theorem box27031_11_gram409_right_eq : splitChild? row27031Orientation.signs box27031_11_gram409_run0 0 0 4 7 (-185380471069631) true = box27031_11_gram409_right := by decide +kernel

private def box27031_11_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram409_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_11_gram410_run0 : Option (Grid 12) := box27031_11_gram410_run0Rows.map Grid.ofRows
private theorem box27031_11_gram410_run0_eq : (box27031_11_gram409_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_11_gram410_run0 := by decide +kernel

private theorem box27031_11_gram410_run : box27031_11_gram409_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_11_gram410_run0 :=
  box27031_11_gram410_run0_eq

def box27031_11_gram410 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_11_gram410_checked : box27031_11_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram409_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram410_run (by decide +kernel)

private def box27031_11_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram409_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974))).map Grid.toRows)
private def box27031_11_gram411_run0 : Option (Grid 12) := box27031_11_gram411_run0Rows.map Grid.ofRows
private theorem box27031_11_gram411_run0_eq : (box27031_11_gram409_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974)) = box27031_11_gram411_run0 := by decide +kernel

private theorem box27031_11_gram411_run : box27031_11_gram409_right.bind (run row27031Orientation.signs 4 0x907292a790a4a974) = box27031_11_gram411_run0 :=
  box27031_11_gram411_run0_eq

def box27031_11_gram411 : Tree 12 := .close 4 0x907292a790a4a974
private theorem box27031_11_gram411_checked : box27031_11_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram409_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram411_run (by decide +kernel)

def box27031_11_gram409 : Tree 12 := .split 3 0xa470a270a430 4 7 (-185380471069631) box27031_11_gram410 box27031_11_gram411
private theorem box27031_11_gram409_checked : box27031_11_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram405_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram409_run box27031_11_gram409_left_eq box27031_11_gram409_right_eq box27031_11_gram410_checked box27031_11_gram411_checked

def box27031_11_gram405 : Tree 12 := .split 3 0x904191747140 0 10 (2309230584299) box27031_11_gram406 box27031_11_gram409
private theorem box27031_11_gram405_checked : box27031_11_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram404_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram405_run box27031_11_gram405_left_eq box27031_11_gram405_right_eq box27031_11_gram406_checked box27031_11_gram409_checked

private def box27031_11_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram404_right.bind (run row27031Orientation.signs 6 0xa9749072a47070a290717140))).map Grid.toRows)
private def box27031_11_gram412_run0 : Option (Grid 12) := box27031_11_gram412_run0Rows.map Grid.ofRows
private theorem box27031_11_gram412_run0_eq : (box27031_11_gram404_right.bind (run row27031Orientation.signs 6 0xa9749072a47070a290717140)) = box27031_11_gram412_run0 := by decide +kernel

private theorem box27031_11_gram412_run : box27031_11_gram404_right.bind (run row27031Orientation.signs 6 0xa9749072a47070a290717140) = box27031_11_gram412_run0 :=
  box27031_11_gram412_run0_eq

private def box27031_11_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram412_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram412_left : Option (Grid 12) := box27031_11_gram412_leftRows.map Grid.ofRows
private theorem box27031_11_gram412_left_eq : splitChild? row27031Orientation.signs box27031_11_gram412_run0 0 0 0 10 (2309230584299) false = box27031_11_gram412_left := by decide +kernel

private def box27031_11_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram412_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram412_right : Option (Grid 12) := box27031_11_gram412_rightRows.map Grid.ofRows
private theorem box27031_11_gram412_right_eq : splitChild? row27031Orientation.signs box27031_11_gram412_run0 0 0 0 10 (2309230584299) true = box27031_11_gram412_right := by decide +kernel

private def box27031_11_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram412_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a470a242a0a270a430))).map Grid.toRows)
private def box27031_11_gram413_run0 : Option (Grid 12) := box27031_11_gram413_run0Rows.map Grid.ofRows
private theorem box27031_11_gram413_run0_eq : (box27031_11_gram412_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a470a242a0a270a430)) = box27031_11_gram413_run0 := by decide +kernel

private theorem box27031_11_gram413_run : box27031_11_gram412_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a470a242a0a270a430) = box27031_11_gram413_run0 :=
  box27031_11_gram413_run0_eq

def box27031_11_gram413 : Tree 12 := .close 9 0xa0949072a970924090a470a242a0a270a430
private theorem box27031_11_gram413_checked : box27031_11_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram412_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram413_run (by decide +kernel)

private def box27031_11_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram412_right.bind (run row27031Orientation.signs 8 0x209792a490a4a97442a0a470a270a430))).map Grid.toRows)
private def box27031_11_gram414_run0 : Option (Grid 12) := box27031_11_gram414_run0Rows.map Grid.ofRows
private theorem box27031_11_gram414_run0_eq : (box27031_11_gram412_right.bind (run row27031Orientation.signs 8 0x209792a490a4a97442a0a470a270a430)) = box27031_11_gram414_run0 := by decide +kernel

private theorem box27031_11_gram414_run : box27031_11_gram412_right.bind (run row27031Orientation.signs 8 0x209792a490a4a97442a0a470a270a430) = box27031_11_gram414_run0 :=
  box27031_11_gram414_run0_eq

def box27031_11_gram414 : Tree 12 := .close 8 0x209792a490a4a97442a0a470a270a430
private theorem box27031_11_gram414_checked : box27031_11_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram412_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram414_run (by decide +kernel)

def box27031_11_gram412 : Tree 12 := .split 6 0xa9749072a47070a290717140 0 10 (2309230584299) box27031_11_gram413 box27031_11_gram414
private theorem box27031_11_gram412_checked : box27031_11_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram404_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram412_run box27031_11_gram412_left_eq box27031_11_gram412_right_eq box27031_11_gram413_checked box27031_11_gram414_checked

def box27031_11_gram404 : Tree 12 := .split 5 0x917442a7a49771947140 0 7 (123788471683457) box27031_11_gram405 box27031_11_gram412
private theorem box27031_11_gram404_checked : box27031_11_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram403_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram404_run box27031_11_gram404_left_eq box27031_11_gram404_right_eq box27031_11_gram405_checked box27031_11_gram412_checked

private theorem box27031_11_gram415_run : box27031_11_gram403_right.bind (run row27031Orientation.signs 0 0x0) = box27031_11_gram403_right :=
  run_from_zero row27031Orientation.signs 0 box27031_11_gram403_right

private def box27031_11_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram403_right 0 0 0 7 (123788471683457) false).map Grid.toRows)
private def box27031_11_gram415_left : Option (Grid 12) := box27031_11_gram415_leftRows.map Grid.ofRows
private theorem box27031_11_gram415_left_eq : splitChild? row27031Orientation.signs box27031_11_gram403_right 0 0 0 7 (123788471683457) false = box27031_11_gram415_left := by decide +kernel

private def box27031_11_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram403_right 0 0 0 7 (123788471683457) true).map Grid.toRows)
private def box27031_11_gram415_right : Option (Grid 12) := box27031_11_gram415_rightRows.map Grid.ofRows
private theorem box27031_11_gram415_right_eq : splitChild? row27031Orientation.signs box27031_11_gram403_right 0 0 0 7 (123788471683457) true = box27031_11_gram415_right := by decide +kernel

private def box27031_11_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram415_left.bind (run row27031Orientation.signs 3 0x917471307340))).map Grid.toRows)
private def box27031_11_gram416_run0 : Option (Grid 12) := box27031_11_gram416_run0Rows.map Grid.ofRows
private theorem box27031_11_gram416_run0_eq : (box27031_11_gram415_left.bind (run row27031Orientation.signs 3 0x917471307340)) = box27031_11_gram416_run0 := by decide +kernel

private theorem box27031_11_gram416_run : box27031_11_gram415_left.bind (run row27031Orientation.signs 3 0x917471307340) = box27031_11_gram416_run0 :=
  box27031_11_gram416_run0_eq

private def box27031_11_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram416_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram416_left : Option (Grid 12) := box27031_11_gram416_leftRows.map Grid.ofRows
private theorem box27031_11_gram416_left_eq : splitChild? row27031Orientation.signs box27031_11_gram416_run0 0 0 0 10 (2309230584299) false = box27031_11_gram416_left := by decide +kernel

private def box27031_11_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram416_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram416_right : Option (Grid 12) := box27031_11_gram416_rightRows.map Grid.ofRows
private theorem box27031_11_gram416_right_eq : splitChild? row27031Orientation.signs box27031_11_gram416_run0 0 0 0 10 (2309230584299) true = box27031_11_gram416_right := by decide +kernel

private def box27031_11_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram416_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram417_run0 : Option (Grid 12) := box27031_11_gram417_run0Rows.map Grid.ofRows
private theorem box27031_11_gram417_run0_eq : (box27031_11_gram416_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram417_run0 := by decide +kernel

private theorem box27031_11_gram417_run : box27031_11_gram416_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram417_run0 :=
  box27031_11_gram417_run0_eq

private def box27031_11_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram417_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram417_left : Option (Grid 12) := box27031_11_gram417_leftRows.map Grid.ofRows
private theorem box27031_11_gram417_left_eq : splitChild? row27031Orientation.signs box27031_11_gram417_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram417_left := by decide +kernel

private def box27031_11_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram417_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram417_right : Option (Grid 12) := box27031_11_gram417_rightRows.map Grid.ofRows
private theorem box27031_11_gram417_right_eq : splitChild? row27031Orientation.signs box27031_11_gram417_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram417_right := by decide +kernel

private def box27031_11_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram417_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_11_gram418_run0 : Option (Grid 12) := box27031_11_gram418_run0Rows.map Grid.ofRows
private theorem box27031_11_gram418_run0_eq : (box27031_11_gram417_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_11_gram418_run0 := by decide +kernel

private theorem box27031_11_gram418_run : box27031_11_gram417_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_11_gram418_run0 :=
  box27031_11_gram418_run0_eq

def box27031_11_gram418 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_11_gram418_checked : box27031_11_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram417_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram418_run (by decide +kernel)

private def box27031_11_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram417_right.bind (run row27031Orientation.signs 8 0x907292a0a97090a4a9749071a4707140))).map Grid.toRows)
private def box27031_11_gram419_run0 : Option (Grid 12) := box27031_11_gram419_run0Rows.map Grid.ofRows
private theorem box27031_11_gram419_run0_eq : (box27031_11_gram417_right.bind (run row27031Orientation.signs 8 0x907292a0a97090a4a9749071a4707140)) = box27031_11_gram419_run0 := by decide +kernel

private theorem box27031_11_gram419_run : box27031_11_gram417_right.bind (run row27031Orientation.signs 8 0x907292a0a97090a4a9749071a4707140) = box27031_11_gram419_run0 :=
  box27031_11_gram419_run0_eq

def box27031_11_gram419 : Tree 12 := .close 8 0x907292a0a97090a4a9749071a4707140
private theorem box27031_11_gram419_checked : box27031_11_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram417_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram419_run (by decide +kernel)

def box27031_11_gram417 : Tree 12 := .split 1 0xa270 4 7 (-139699185165479) box27031_11_gram418 box27031_11_gram419
private theorem box27031_11_gram417_checked : box27031_11_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram416_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram417_run box27031_11_gram417_left_eq box27031_11_gram417_right_eq box27031_11_gram418_checked box27031_11_gram419_checked

private def box27031_11_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram416_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_11_gram420_run0 : Option (Grid 12) := box27031_11_gram420_run0Rows.map Grid.ofRows
private theorem box27031_11_gram420_run0_eq : (box27031_11_gram416_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_11_gram420_run0 := by decide +kernel

private theorem box27031_11_gram420_run : box27031_11_gram416_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_11_gram420_run0 :=
  box27031_11_gram420_run0_eq

private def box27031_11_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram420_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram420_left : Option (Grid 12) := box27031_11_gram420_leftRows.map Grid.ofRows
private theorem box27031_11_gram420_left_eq : splitChild? row27031Orientation.signs box27031_11_gram420_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram420_left := by decide +kernel

private def box27031_11_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram420_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram420_right : Option (Grid 12) := box27031_11_gram420_rightRows.map Grid.ofRows
private theorem box27031_11_gram420_right_eq : splitChild? row27031Orientation.signs box27031_11_gram420_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram420_right := by decide +kernel

private def box27031_11_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram420_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_11_gram421_run0 : Option (Grid 12) := box27031_11_gram421_run0Rows.map Grid.ofRows
private theorem box27031_11_gram421_run0_eq : (box27031_11_gram420_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_11_gram421_run0 := by decide +kernel

private theorem box27031_11_gram421_run : box27031_11_gram420_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_11_gram421_run0 :=
  box27031_11_gram421_run0_eq

def box27031_11_gram421 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_11_gram421_checked : box27031_11_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram420_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram421_run (by decide +kernel)

private def box27031_11_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram420_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_11_gram422_run0 : Option (Grid 12) := box27031_11_gram422_run0Rows.map Grid.ofRows
private theorem box27031_11_gram422_run0_eq : (box27031_11_gram420_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_11_gram422_run0 := by decide +kernel

private theorem box27031_11_gram422_run : box27031_11_gram420_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_11_gram422_run0 :=
  box27031_11_gram422_run0_eq

def box27031_11_gram422 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_11_gram422_checked : box27031_11_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram422_run (by decide +kernel)

def box27031_11_gram420 : Tree 12 := .split 1 0xa270 4 7 (-139699185165479) box27031_11_gram421 box27031_11_gram422
private theorem box27031_11_gram420_checked : box27031_11_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram416_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram420_run box27031_11_gram420_left_eq box27031_11_gram420_right_eq box27031_11_gram421_checked box27031_11_gram422_checked

def box27031_11_gram416 : Tree 12 := .split 3 0x917471307340 0 10 (2309230584299) box27031_11_gram417 box27031_11_gram420
private theorem box27031_11_gram416_checked : box27031_11_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram415_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram416_run box27031_11_gram416_left_eq box27031_11_gram416_right_eq box27031_11_gram417_checked box27031_11_gram420_checked

private def box27031_11_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram415_right.bind (run row27031Orientation.signs 1 0x70a2))).map Grid.toRows)
private def box27031_11_gram423_run0 : Option (Grid 12) := box27031_11_gram423_run0Rows.map Grid.ofRows
private theorem box27031_11_gram423_run0_eq : (box27031_11_gram415_right.bind (run row27031Orientation.signs 1 0x70a2)) = box27031_11_gram423_run0 := by decide +kernel

private theorem box27031_11_gram423_run : box27031_11_gram415_right.bind (run row27031Orientation.signs 1 0x70a2) = box27031_11_gram423_run0 :=
  box27031_11_gram423_run0_eq

private def box27031_11_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram423_run0 0 0 0 10 (2309230584299) false).map Grid.toRows)
private def box27031_11_gram423_left : Option (Grid 12) := box27031_11_gram423_leftRows.map Grid.ofRows
private theorem box27031_11_gram423_left_eq : splitChild? row27031Orientation.signs box27031_11_gram423_run0 0 0 0 10 (2309230584299) false = box27031_11_gram423_left := by decide +kernel

private def box27031_11_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram423_run0 0 0 0 10 (2309230584299) true).map Grid.toRows)
private def box27031_11_gram423_right : Option (Grid 12) := box27031_11_gram423_rightRows.map Grid.ofRows
private theorem box27031_11_gram423_right_eq : splitChild? row27031Orientation.signs box27031_11_gram423_run0 0 0 0 10 (2309230584299) true = box27031_11_gram423_right := by decide +kernel

private def box27031_11_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram423_left.bind (run row27031Orientation.signs 7 0x9072a27090a7a97470a2a470a270))).map Grid.toRows)
private def box27031_11_gram424_run0 : Option (Grid 12) := box27031_11_gram424_run0Rows.map Grid.ofRows
private theorem box27031_11_gram424_run0_eq : (box27031_11_gram423_left.bind (run row27031Orientation.signs 7 0x9072a27090a7a97470a2a470a270)) = box27031_11_gram424_run0 := by decide +kernel

private theorem box27031_11_gram424_run : box27031_11_gram423_left.bind (run row27031Orientation.signs 7 0x9072a27090a7a97470a2a470a270) = box27031_11_gram424_run0 :=
  box27031_11_gram424_run0_eq

private def box27031_11_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram424_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram424_left : Option (Grid 12) := box27031_11_gram424_leftRows.map Grid.ofRows
private theorem box27031_11_gram424_left_eq : splitChild? row27031Orientation.signs box27031_11_gram424_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram424_left := by decide +kernel

private def box27031_11_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram424_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram424_right : Option (Grid 12) := box27031_11_gram424_rightRows.map Grid.ofRows
private theorem box27031_11_gram424_right_eq : splitChild? row27031Orientation.signs box27031_11_gram424_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram424_right := by decide +kernel

private def box27031_11_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram424_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_11_gram425_run0 : Option (Grid 12) := box27031_11_gram425_run0Rows.map Grid.ofRows
private theorem box27031_11_gram425_run0_eq : (box27031_11_gram424_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470)) = box27031_11_gram425_run0 := by decide +kernel

private theorem box27031_11_gram425_run : box27031_11_gram424_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470) = box27031_11_gram425_run0 :=
  box27031_11_gram425_run0_eq

def box27031_11_gram425 : Tree 12 := .close 7 0x9074907292a092a790a4a974a470
private theorem box27031_11_gram425_checked : box27031_11_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram424_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram425_run (by decide +kernel)

private def box27031_11_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram424_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470))).map Grid.toRows)
private def box27031_11_gram426_run0 : Option (Grid 12) := box27031_11_gram426_run0Rows.map Grid.ofRows
private theorem box27031_11_gram426_run0_eq : (box27031_11_gram424_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470)) = box27031_11_gram426_run0 := by decide +kernel

private theorem box27031_11_gram426_run : box27031_11_gram424_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470) = box27031_11_gram426_run0 :=
  box27031_11_gram426_run0_eq

def box27031_11_gram426 : Tree 12 := .close 6 0x7420429792a7a97442a0a470
private theorem box27031_11_gram426_checked : box27031_11_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram424_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram426_run (by decide +kernel)

def box27031_11_gram424 : Tree 12 := .split 7 0x9072a27090a7a97470a2a470a270 4 7 (-139699185165479) box27031_11_gram425 box27031_11_gram426
private theorem box27031_11_gram424_checked : box27031_11_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram423_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram424_run box27031_11_gram424_left_eq box27031_11_gram424_right_eq box27031_11_gram425_checked box27031_11_gram426_checked

private def box27031_11_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram423_right.bind (run row27031Orientation.signs 15 0x907470a2907292a092a790a49072a27092a790a7a97470a2a470a270a430))).map Grid.toRows)
private def box27031_11_gram427_run0 : Option (Grid 12) := box27031_11_gram427_run0Rows.map Grid.ofRows
private theorem box27031_11_gram427_run0_eq : (box27031_11_gram423_right.bind (run row27031Orientation.signs 15 0x907470a2907292a092a790a49072a27092a790a7a97470a2a470a270a430)) = box27031_11_gram427_run0 := by decide +kernel

private theorem box27031_11_gram427_run : box27031_11_gram423_right.bind (run row27031Orientation.signs 15 0x907470a2907292a092a790a49072a27092a790a7a97470a2a470a270a430) = box27031_11_gram427_run0 :=
  box27031_11_gram427_run0_eq

def box27031_11_gram427 : Tree 12 := .close 15 0x907470a2907292a092a790a49072a27092a790a7a97470a2a470a270a430
private theorem box27031_11_gram427_checked : box27031_11_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram423_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram427_run (by decide +kernel)

def box27031_11_gram423 : Tree 12 := .split 1 0x70a2 0 10 (2309230584299) box27031_11_gram424 box27031_11_gram427
private theorem box27031_11_gram423_checked : box27031_11_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram415_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram423_run box27031_11_gram423_left_eq box27031_11_gram423_right_eq box27031_11_gram424_checked box27031_11_gram427_checked

def box27031_11_gram415 : Tree 12 := .split 0 0x0 0 7 (123788471683457) box27031_11_gram416 box27031_11_gram423
private theorem box27031_11_gram415_checked : box27031_11_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram403_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram415_run box27031_11_gram415_left_eq box27031_11_gram415_right_eq box27031_11_gram416_checked box27031_11_gram423_checked

def box27031_11_gram403 : Tree 12 := .split 2 0x73a0a430 4 7 (-162539828117555) box27031_11_gram404 box27031_11_gram415
private theorem box27031_11_gram403_checked : box27031_11_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram402_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram403_run box27031_11_gram403_left_eq box27031_11_gram403_right_eq box27031_11_gram404_checked box27031_11_gram415_checked

private def box27031_11_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram402_right.bind (run row27031Orientation.signs 8 0x42a790a770a273a032a0a470a430a230))).map Grid.toRows)
private def box27031_11_gram428_run0 : Option (Grid 12) := box27031_11_gram428_run0Rows.map Grid.ofRows
private theorem box27031_11_gram428_run0_eq : (box27031_11_gram402_right.bind (run row27031Orientation.signs 8 0x42a790a770a273a032a0a470a430a230)) = box27031_11_gram428_run0 := by decide +kernel

private theorem box27031_11_gram428_run : box27031_11_gram402_right.bind (run row27031Orientation.signs 8 0x42a790a770a273a032a0a470a430a230) = box27031_11_gram428_run0 :=
  box27031_11_gram428_run0_eq

private def box27031_11_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram428_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box27031_11_gram428_left : Option (Grid 12) := box27031_11_gram428_leftRows.map Grid.ofRows
private theorem box27031_11_gram428_left_eq : splitChild? row27031Orientation.signs box27031_11_gram428_run0 0 0 4 7 (-162539828117555) false = box27031_11_gram428_left := by decide +kernel

private def box27031_11_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram428_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box27031_11_gram428_right : Option (Grid 12) := box27031_11_gram428_rightRows.map Grid.ofRows
private theorem box27031_11_gram428_right_eq : splitChild? row27031Orientation.signs box27031_11_gram428_run0 0 0 4 7 (-162539828117555) true = box27031_11_gram428_right := by decide +kernel

private def box27031_11_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram428_left.bind (run row27031Orientation.signs 16 0x432132402140429792a492a3a273423193a0a340213090a4a974a47032707340))).map Grid.toRows)
private def box27031_11_gram429_run0 : Option (Grid 12) := box27031_11_gram429_run0Rows.map Grid.ofRows
private theorem box27031_11_gram429_run0_eq : (box27031_11_gram428_left.bind (run row27031Orientation.signs 16 0x432132402140429792a492a3a273423193a0a340213090a4a974a47032707340)) = box27031_11_gram429_run0 := by decide +kernel

private theorem box27031_11_gram429_run : box27031_11_gram428_left.bind (run row27031Orientation.signs 16 0x432132402140429792a492a3a273423193a0a340213090a4a974a47032707340) = box27031_11_gram429_run0 :=
  box27031_11_gram429_run0_eq

def box27031_11_gram429 : Tree 12 := .close 16 0x432132402140429792a492a3a273423193a0a340213090a4a974a47032707340
private theorem box27031_11_gram429_checked : box27031_11_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram428_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram429_run (by decide +kernel)

private def box27031_11_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram428_right.bind (run row27031Orientation.signs 2 0x32707340))).map Grid.toRows)
private def box27031_11_gram430_run0 : Option (Grid 12) := box27031_11_gram430_run0Rows.map Grid.ofRows
private theorem box27031_11_gram430_run0_eq : (box27031_11_gram428_right.bind (run row27031Orientation.signs 2 0x32707340)) = box27031_11_gram430_run0 := by decide +kernel

private theorem box27031_11_gram430_run : box27031_11_gram428_right.bind (run row27031Orientation.signs 2 0x32707340) = box27031_11_gram430_run0 :=
  box27031_11_gram430_run0_eq

private def box27031_11_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram430_run0 0 0 0 10 (49093751607856) false).map Grid.toRows)
private def box27031_11_gram430_left : Option (Grid 12) := box27031_11_gram430_leftRows.map Grid.ofRows
private theorem box27031_11_gram430_left_eq : splitChild? row27031Orientation.signs box27031_11_gram430_run0 0 0 0 10 (49093751607856) false = box27031_11_gram430_left := by decide +kernel

private def box27031_11_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram430_run0 0 0 0 10 (49093751607856) true).map Grid.toRows)
private def box27031_11_gram430_right : Option (Grid 12) := box27031_11_gram430_rightRows.map Grid.ofRows
private theorem box27031_11_gram430_right_eq : splitChild? row27031Orientation.signs box27031_11_gram430_run0 0 0 0 10 (49093751607856) true = box27031_11_gram430_right := by decide +kernel

private def box27031_11_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram430_left.bind (run row27031Orientation.signs 6 0x713090a7a97470a2a270a430))).map Grid.toRows)
private def box27031_11_gram431_run0 : Option (Grid 12) := box27031_11_gram431_run0Rows.map Grid.ofRows
private theorem box27031_11_gram431_run0_eq : (box27031_11_gram430_left.bind (run row27031Orientation.signs 6 0x713090a7a97470a2a270a430)) = box27031_11_gram431_run0 := by decide +kernel

private theorem box27031_11_gram431_run : box27031_11_gram430_left.bind (run row27031Orientation.signs 6 0x713090a7a97470a2a270a430) = box27031_11_gram431_run0 :=
  box27031_11_gram431_run0_eq

private def box27031_11_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram431_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box27031_11_gram431_left : Option (Grid 12) := box27031_11_gram431_leftRows.map Grid.ofRows
private theorem box27031_11_gram431_left_eq : splitChild? row27031Orientation.signs box27031_11_gram431_run0 0 0 4 7 (-139699185165479) false = box27031_11_gram431_left := by decide +kernel

private def box27031_11_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_11_gram431_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box27031_11_gram431_right : Option (Grid 12) := box27031_11_gram431_rightRows.map Grid.ofRows
private theorem box27031_11_gram431_right_eq : splitChild? row27031Orientation.signs box27031_11_gram431_run0 0 0 4 7 (-139699185165479) true = box27031_11_gram431_right := by decide +kernel

private def box27031_11_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram431_left.bind (run row27031Orientation.signs 11 0x9072923193a0213090a4a9749174a470327073407140))).map Grid.toRows)
private def box27031_11_gram432_run0 : Option (Grid 12) := box27031_11_gram432_run0Rows.map Grid.ofRows
private theorem box27031_11_gram432_run0_eq : (box27031_11_gram431_left.bind (run row27031Orientation.signs 11 0x9072923193a0213090a4a9749174a470327073407140)) = box27031_11_gram432_run0 := by decide +kernel

private theorem box27031_11_gram432_run : box27031_11_gram431_left.bind (run row27031Orientation.signs 11 0x9072923193a0213090a4a9749174a470327073407140) = box27031_11_gram432_run0 :=
  box27031_11_gram432_run0_eq

def box27031_11_gram432 : Tree 12 := .close 11 0x9072923193a0213090a4a9749174a470327073407140
private theorem box27031_11_gram432_checked : box27031_11_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram431_left = true :=
  Tree.checkToFrom_close_eq box27031_11_gram432_run (by decide +kernel)

private def box27031_11_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram431_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974))).map Grid.toRows)
private def box27031_11_gram433_run0 : Option (Grid 12) := box27031_11_gram433_run0Rows.map Grid.ofRows
private theorem box27031_11_gram433_run0_eq : (box27031_11_gram431_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974)) = box27031_11_gram433_run0 := by decide +kernel

private theorem box27031_11_gram433_run : box27031_11_gram431_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974) = box27031_11_gram433_run0 :=
  box27031_11_gram433_run0_eq

def box27031_11_gram433 : Tree 12 := .close 6 0x70949074907292a790a4a974
private theorem box27031_11_gram433_checked : box27031_11_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram431_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram433_run (by decide +kernel)

def box27031_11_gram431 : Tree 12 := .split 6 0x713090a7a97470a2a270a430 4 7 (-139699185165479) box27031_11_gram432 box27031_11_gram433
private theorem box27031_11_gram431_checked : box27031_11_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram430_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram431_run box27031_11_gram431_left_eq box27031_11_gram431_right_eq box27031_11_gram432_checked box27031_11_gram433_checked

private def box27031_11_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_11_gram430_right.bind (run row27031Orientation.signs 15 0x7094907470a29072a27092a790a4a974a27370a273a0a470a270a340a430))).map Grid.toRows)
private def box27031_11_gram434_run0 : Option (Grid 12) := box27031_11_gram434_run0Rows.map Grid.ofRows
private theorem box27031_11_gram434_run0_eq : (box27031_11_gram430_right.bind (run row27031Orientation.signs 15 0x7094907470a29072a27092a790a4a974a27370a273a0a470a270a340a430)) = box27031_11_gram434_run0 := by decide +kernel

private theorem box27031_11_gram434_run : box27031_11_gram430_right.bind (run row27031Orientation.signs 15 0x7094907470a29072a27092a790a4a974a27370a273a0a470a270a340a430) = box27031_11_gram434_run0 :=
  box27031_11_gram434_run0_eq

def box27031_11_gram434 : Tree 12 := .close 15 0x7094907470a29072a27092a790a4a974a27370a273a0a470a270a340a430
private theorem box27031_11_gram434_checked : box27031_11_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram430_right = true :=
  Tree.checkToFrom_close_eq box27031_11_gram434_run (by decide +kernel)

def box27031_11_gram430 : Tree 12 := .split 2 0x32707340 0 10 (49093751607856) box27031_11_gram431 box27031_11_gram434
private theorem box27031_11_gram430_checked : box27031_11_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram428_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram430_run box27031_11_gram430_left_eq box27031_11_gram430_right_eq box27031_11_gram431_checked box27031_11_gram434_checked

def box27031_11_gram428 : Tree 12 := .split 8 0x42a790a770a273a032a0a470a430a230 4 7 (-162539828117555) box27031_11_gram429 box27031_11_gram430
private theorem box27031_11_gram428_checked : box27031_11_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram402_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram428_run box27031_11_gram428_left_eq box27031_11_gram428_right_eq box27031_11_gram429_checked box27031_11_gram430_checked

def box27031_11_gram402 : Tree 12 := .split 0 0x0 0 10 (25701491096078) box27031_11_gram403 box27031_11_gram428
private theorem box27031_11_gram402_checked : box27031_11_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram358_right = true :=
  Tree.checkToFrom_split_eq box27031_11_gram402_run box27031_11_gram402_left_eq box27031_11_gram402_right_eq box27031_11_gram403_checked box27031_11_gram428_checked

def box27031_11_gram358 : Tree 12 := .split 1 0xa497 0 7 (91416101816583) box27031_11_gram359 box27031_11_gram402
theorem box27031_11_gram358_checked : box27031_11_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_11_gram357_left = true :=
  Tree.checkToFrom_split_eq box27031_11_gram358_run box27031_11_gram358_left_eq box27031_11_gram358_right_eq box27031_11_gram359_checked box27031_11_gram402_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
