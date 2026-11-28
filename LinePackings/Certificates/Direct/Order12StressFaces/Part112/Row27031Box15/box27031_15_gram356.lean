module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

/-! # Gram checks for row 27031 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram355_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_15_gram356_run0 : Option (Grid 12) := box27031_15_gram356_run0Rows.map Grid.ofRows
private theorem box27031_15_gram356_run0_eq : (box27031_15_gram355_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_15_gram356_run0 := by decide +kernel

private theorem box27031_15_gram356_run : box27031_15_gram355_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_15_gram356_run0 :=
  box27031_15_gram356_run0_eq

private def box27031_15_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram356_run0 0 0 0 7 (94568960541316) false).map Grid.toRows)
private def box27031_15_gram356_left : Option (Grid 12) := box27031_15_gram356_leftRows.map Grid.ofRows
private theorem box27031_15_gram356_left_eq : splitChild? row27031Orientation.signs box27031_15_gram356_run0 0 0 0 7 (94568960541316) false = box27031_15_gram356_left := by decide +kernel

private def box27031_15_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram356_run0 0 0 0 7 (94568960541316) true).map Grid.toRows)
private def box27031_15_gram356_right : Option (Grid 12) := box27031_15_gram356_rightRows.map Grid.ofRows
private theorem box27031_15_gram356_right_eq : splitChild? row27031Orientation.signs box27031_15_gram356_run0 0 0 0 7 (94568960541316) true = box27031_15_gram356_right := by decide +kernel

private def box27031_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram356_left.bind (run row27031Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27031_15_gram357_run0 : Option (Grid 12) := box27031_15_gram357_run0Rows.map Grid.ofRows
private theorem box27031_15_gram357_run0_eq : (box27031_15_gram356_left.bind (run row27031Orientation.signs 1 0x9072)) = box27031_15_gram357_run0 := by decide +kernel

private theorem box27031_15_gram357_run : box27031_15_gram356_left.bind (run row27031Orientation.signs 1 0x9072) = box27031_15_gram357_run0 :=
  box27031_15_gram357_run0_eq

private def box27031_15_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram357_run0 0 0 0 10 (22052852600703) false).map Grid.toRows)
private def box27031_15_gram357_left : Option (Grid 12) := box27031_15_gram357_leftRows.map Grid.ofRows
private theorem box27031_15_gram357_left_eq : splitChild? row27031Orientation.signs box27031_15_gram357_run0 0 0 0 10 (22052852600703) false = box27031_15_gram357_left := by decide +kernel

private def box27031_15_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram357_run0 0 0 0 10 (22052852600703) true).map Grid.toRows)
private def box27031_15_gram357_right : Option (Grid 12) := box27031_15_gram357_rightRows.map Grid.ofRows
private theorem box27031_15_gram357_right_eq : splitChild? row27031Orientation.signs box27031_15_gram357_run0 0 0 0 10 (22052852600703) true = box27031_15_gram357_right := by decide +kernel

private def box27031_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram357_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_15_gram358_run0 : Option (Grid 12) := box27031_15_gram358_run0Rows.map Grid.ofRows
private theorem box27031_15_gram358_run0_eq : (box27031_15_gram357_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_15_gram358_run0 := by decide +kernel

private theorem box27031_15_gram358_run : box27031_15_gram357_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_15_gram358_run0 :=
  box27031_15_gram358_run0_eq

private def box27031_15_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram358_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram358_left : Option (Grid 12) := box27031_15_gram358_leftRows.map Grid.ofRows
private theorem box27031_15_gram358_left_eq : splitChild? row27031Orientation.signs box27031_15_gram358_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram358_left := by decide +kernel

private def box27031_15_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram358_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram358_right : Option (Grid 12) := box27031_15_gram358_rightRows.map Grid.ofRows
private theorem box27031_15_gram358_right_eq : splitChild? row27031Orientation.signs box27031_15_gram358_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram358_right := by decide +kernel

private def box27031_15_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram358_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_15_gram359_run0 : Option (Grid 12) := box27031_15_gram359_run0Rows.map Grid.ofRows
private theorem box27031_15_gram359_run0_eq : (box27031_15_gram358_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_15_gram359_run0 := by decide +kernel

private theorem box27031_15_gram359_run : box27031_15_gram358_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_15_gram359_run0 :=
  box27031_15_gram359_run0_eq

private def box27031_15_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram359_run0 0 0 0 7 (62222666247459) false).map Grid.toRows)
private def box27031_15_gram359_left : Option (Grid 12) := box27031_15_gram359_leftRows.map Grid.ofRows
private theorem box27031_15_gram359_left_eq : splitChild? row27031Orientation.signs box27031_15_gram359_run0 0 0 0 7 (62222666247459) false = box27031_15_gram359_left := by decide +kernel

private def box27031_15_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram359_run0 0 0 0 7 (62222666247459) true).map Grid.toRows)
private def box27031_15_gram359_right : Option (Grid 12) := box27031_15_gram359_rightRows.map Grid.ofRows
private theorem box27031_15_gram359_right_eq : splitChild? row27031Orientation.signs box27031_15_gram359_run0 0 0 0 7 (62222666247459) true = box27031_15_gram359_right := by decide +kernel

private def box27031_15_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram359_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340))).map Grid.toRows)
private def box27031_15_gram360_run0 : Option (Grid 12) := box27031_15_gram360_run0Rows.map Grid.ofRows
private theorem box27031_15_gram360_run0_eq : (box27031_15_gram359_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340)) = box27031_15_gram360_run0 := by decide +kernel

private theorem box27031_15_gram360_run : box27031_15_gram359_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340) = box27031_15_gram360_run0 :=
  box27031_15_gram360_run0_eq

private def box27031_15_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram360_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram360_left : Option (Grid 12) := box27031_15_gram360_leftRows.map Grid.ofRows
private theorem box27031_15_gram360_left_eq : splitChild? row27031Orientation.signs box27031_15_gram360_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram360_left := by decide +kernel

private def box27031_15_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram360_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram360_right : Option (Grid 12) := box27031_15_gram360_rightRows.map Grid.ofRows
private theorem box27031_15_gram360_right_eq : splitChild? row27031Orientation.signs box27031_15_gram360_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram360_right := by decide +kernel

private def box27031_15_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram360_left.bind (run row27031Orientation.signs 8 0xa09790a4a974a94090a7a49774a0a470))).map Grid.toRows)
private def box27031_15_gram361_run0 : Option (Grid 12) := box27031_15_gram361_run0Rows.map Grid.ofRows
private theorem box27031_15_gram361_run0_eq : (box27031_15_gram360_left.bind (run row27031Orientation.signs 8 0xa09790a4a974a94090a7a49774a0a470)) = box27031_15_gram361_run0 := by decide +kernel

private theorem box27031_15_gram361_run : box27031_15_gram360_left.bind (run row27031Orientation.signs 8 0xa09790a4a974a94090a7a49774a0a470) = box27031_15_gram361_run0 :=
  box27031_15_gram361_run0_eq

def box27031_15_gram361 : Tree 12 := .close 8 0xa09790a4a974a94090a7a49774a0a470
private theorem box27031_15_gram361_checked : box27031_15_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram360_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram361_run (by decide +kernel)

private theorem box27031_15_gram362_run : box27031_15_gram360_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram360_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram360_right

private def box27031_15_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram360_right 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram362_left : Option (Grid 12) := box27031_15_gram362_leftRows.map Grid.ofRows
private theorem box27031_15_gram362_left_eq : splitChild? row27031Orientation.signs box27031_15_gram360_right 0 0 4 7 (-187221046937460) false = box27031_15_gram362_left := by decide +kernel

private def box27031_15_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram360_right 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram362_right : Option (Grid 12) := box27031_15_gram362_rightRows.map Grid.ofRows
private theorem box27031_15_gram362_right_eq : splitChild? row27031Orientation.signs box27031_15_gram360_right 0 0 4 7 (-187221046937460) true = box27031_15_gram362_right := by decide +kernel

private def box27031_15_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram362_left.bind (run row27031Orientation.signs 5 0x974090a4a97090a4a974))).map Grid.toRows)
private def box27031_15_gram363_run0 : Option (Grid 12) := box27031_15_gram363_run0Rows.map Grid.ofRows
private theorem box27031_15_gram363_run0_eq : (box27031_15_gram362_left.bind (run row27031Orientation.signs 5 0x974090a4a97090a4a974)) = box27031_15_gram363_run0 := by decide +kernel

private theorem box27031_15_gram363_run : box27031_15_gram362_left.bind (run row27031Orientation.signs 5 0x974090a4a97090a4a974) = box27031_15_gram363_run0 :=
  box27031_15_gram363_run0_eq

def box27031_15_gram363 : Tree 12 := .close 5 0x974090a4a97090a4a974
private theorem box27031_15_gram363_checked : box27031_15_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram362_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram363_run (by decide +kernel)

private def box27031_15_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram362_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470))).map Grid.toRows)
private def box27031_15_gram364_run0 : Option (Grid 12) := box27031_15_gram364_run0Rows.map Grid.ofRows
private theorem box27031_15_gram364_run0_eq : (box27031_15_gram362_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470)) = box27031_15_gram364_run0 := by decide +kernel

private theorem box27031_15_gram364_run : box27031_15_gram362_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470) = box27031_15_gram364_run0 :=
  box27031_15_gram364_run0_eq

def box27031_15_gram364 : Tree 12 := .close 5 0xa970a94090a4a974a470
private theorem box27031_15_gram364_checked : box27031_15_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram362_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram364_run (by decide +kernel)

def box27031_15_gram362 : Tree 12 := .split 0 0x0 4 7 (-187221046937460) box27031_15_gram363 box27031_15_gram364
private theorem box27031_15_gram362_checked : box27031_15_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram360_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram362_run box27031_15_gram362_left_eq box27031_15_gram362_right_eq box27031_15_gram363_checked box27031_15_gram364_checked

def box27031_15_gram360 : Tree 12 := .split 6 0x90419174713090a7a4707340 0 10 (-1122318424311) box27031_15_gram361 box27031_15_gram362
private theorem box27031_15_gram360_checked : box27031_15_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram359_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram360_run box27031_15_gram360_left_eq box27031_15_gram360_right_eq box27031_15_gram361_checked box27031_15_gram362_checked

private def box27031_15_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram359_right.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_15_gram365_run0 : Option (Grid 12) := box27031_15_gram365_run0Rows.map Grid.ofRows
private theorem box27031_15_gram365_run0_eq : (box27031_15_gram359_right.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_15_gram365_run0 := by decide +kernel

private theorem box27031_15_gram365_run : box27031_15_gram359_right.bind (run row27031Orientation.signs 1 0x90a7) = box27031_15_gram365_run0 :=
  box27031_15_gram365_run0_eq

private def box27031_15_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram365_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram365_left : Option (Grid 12) := box27031_15_gram365_leftRows.map Grid.ofRows
private theorem box27031_15_gram365_left_eq : splitChild? row27031Orientation.signs box27031_15_gram365_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram365_left := by decide +kernel

private def box27031_15_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram365_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram365_right : Option (Grid 12) := box27031_15_gram365_rightRows.map Grid.ofRows
private theorem box27031_15_gram365_right_eq : splitChild? row27031Orientation.signs box27031_15_gram365_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram365_right := by decide +kernel

private def box27031_15_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram365_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_15_gram366_run0 : Option (Grid 12) := box27031_15_gram366_run0Rows.map Grid.ofRows
private theorem box27031_15_gram366_run0_eq : (box27031_15_gram365_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_15_gram366_run0 := by decide +kernel

private theorem box27031_15_gram366_run : box27031_15_gram365_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_15_gram366_run0 :=
  box27031_15_gram366_run0_eq

private def box27031_15_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram366_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram366_left : Option (Grid 12) := box27031_15_gram366_leftRows.map Grid.ofRows
private theorem box27031_15_gram366_left_eq : splitChild? row27031Orientation.signs box27031_15_gram366_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram366_left := by decide +kernel

private def box27031_15_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram366_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram366_right : Option (Grid 12) := box27031_15_gram366_rightRows.map Grid.ofRows
private theorem box27031_15_gram366_right_eq : splitChild? row27031Orientation.signs box27031_15_gram366_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram366_right := by decide +kernel

private def box27031_15_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram366_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140))).map Grid.toRows)
private def box27031_15_gram367_run0 : Option (Grid 12) := box27031_15_gram367_run0Rows.map Grid.ofRows
private theorem box27031_15_gram367_run0_eq : (box27031_15_gram366_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140)) = box27031_15_gram367_run0 := by decide +kernel

private theorem box27031_15_gram367_run : box27031_15_gram366_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140) = box27031_15_gram367_run0 :=
  box27031_15_gram367_run0_eq

def box27031_15_gram367 : Tree 12 := .close 8 0x907292a090a4a9749041a49791747140
private theorem box27031_15_gram367_checked : box27031_15_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram366_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram367_run (by decide +kernel)

private def box27031_15_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram366_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_15_gram368_run0 : Option (Grid 12) := box27031_15_gram368_run0Rows.map Grid.ofRows
private theorem box27031_15_gram368_run0_eq : (box27031_15_gram366_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_15_gram368_run0 := by decide +kernel

private theorem box27031_15_gram368_run : box27031_15_gram366_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_15_gram368_run0 :=
  box27031_15_gram368_run0_eq

def box27031_15_gram368 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_15_gram368_checked : box27031_15_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram366_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram368_run (by decide +kernel)

def box27031_15_gram366 : Tree 12 := .split 2 0xa270a430 4 7 (-187221046937460) box27031_15_gram367 box27031_15_gram368
private theorem box27031_15_gram366_checked : box27031_15_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram365_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram366_run box27031_15_gram366_left_eq box27031_15_gram366_right_eq box27031_15_gram367_checked box27031_15_gram368_checked

private def box27031_15_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram365_right.bind (run row27031Orientation.signs 7 0x90419174713073a0a270a340a430))).map Grid.toRows)
private def box27031_15_gram369_run0 : Option (Grid 12) := box27031_15_gram369_run0Rows.map Grid.ofRows
private theorem box27031_15_gram369_run0_eq : (box27031_15_gram365_right.bind (run row27031Orientation.signs 7 0x90419174713073a0a270a340a430)) = box27031_15_gram369_run0 := by decide +kernel

private theorem box27031_15_gram369_run : box27031_15_gram365_right.bind (run row27031Orientation.signs 7 0x90419174713073a0a270a340a430) = box27031_15_gram369_run0 :=
  box27031_15_gram369_run0_eq

private def box27031_15_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram369_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram369_left : Option (Grid 12) := box27031_15_gram369_leftRows.map Grid.ofRows
private theorem box27031_15_gram369_left_eq : splitChild? row27031Orientation.signs box27031_15_gram369_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram369_left := by decide +kernel

private def box27031_15_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram369_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram369_right : Option (Grid 12) := box27031_15_gram369_rightRows.map Grid.ofRows
private theorem box27031_15_gram369_right_eq : splitChild? row27031Orientation.signs box27031_15_gram369_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram369_right := by decide +kernel

private def box27031_15_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram369_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_15_gram370_run0 : Option (Grid 12) := box27031_15_gram370_run0Rows.map Grid.ofRows
private theorem box27031_15_gram370_run0_eq : (box27031_15_gram369_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470)) = box27031_15_gram370_run0 := by decide +kernel

private theorem box27031_15_gram370_run : box27031_15_gram369_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470) = box27031_15_gram370_run0 :=
  box27031_15_gram370_run0_eq

def box27031_15_gram370 : Tree 12 := .close 6 0x907292a0a97090a4a974a470
private theorem box27031_15_gram370_checked : box27031_15_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram369_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram370_run (by decide +kernel)

private def box27031_15_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram369_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_15_gram371_run0 : Option (Grid 12) := box27031_15_gram371_run0Rows.map Grid.ofRows
private theorem box27031_15_gram371_run0_eq : (box27031_15_gram369_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_15_gram371_run0 := by decide +kernel

private theorem box27031_15_gram371_run : box27031_15_gram369_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_15_gram371_run0 :=
  box27031_15_gram371_run0_eq

def box27031_15_gram371 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_15_gram371_checked : box27031_15_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram369_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram371_run (by decide +kernel)

def box27031_15_gram369 : Tree 12 := .split 7 0x90419174713073a0a270a340a430 4 7 (-187221046937460) box27031_15_gram370 box27031_15_gram371
private theorem box27031_15_gram369_checked : box27031_15_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram365_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram369_run box27031_15_gram369_left_eq box27031_15_gram369_right_eq box27031_15_gram370_checked box27031_15_gram371_checked

def box27031_15_gram365 : Tree 12 := .split 1 0x90a7 0 10 (-1122318424311) box27031_15_gram366 box27031_15_gram369
private theorem box27031_15_gram365_checked : box27031_15_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram359_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram365_run box27031_15_gram365_left_eq box27031_15_gram365_right_eq box27031_15_gram366_checked box27031_15_gram369_checked

def box27031_15_gram359 : Tree 12 := .split 1 0xa497 0 7 (62222666247459) box27031_15_gram360 box27031_15_gram365
private theorem box27031_15_gram359_checked : box27031_15_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram358_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram359_run box27031_15_gram359_left_eq box27031_15_gram359_right_eq box27031_15_gram360_checked box27031_15_gram365_checked

private def box27031_15_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram358_right.bind (run row27031Orientation.signs 3 0x73a0a340a470))).map Grid.toRows)
private def box27031_15_gram372_run0 : Option (Grid 12) := box27031_15_gram372_run0Rows.map Grid.ofRows
private theorem box27031_15_gram372_run0_eq : (box27031_15_gram358_right.bind (run row27031Orientation.signs 3 0x73a0a340a470)) = box27031_15_gram372_run0 := by decide +kernel

private theorem box27031_15_gram372_run : box27031_15_gram358_right.bind (run row27031Orientation.signs 3 0x73a0a340a470) = box27031_15_gram372_run0 :=
  box27031_15_gram372_run0_eq

private def box27031_15_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram372_run0 0 0 0 7 (62222666247459) false).map Grid.toRows)
private def box27031_15_gram372_left : Option (Grid 12) := box27031_15_gram372_leftRows.map Grid.ofRows
private theorem box27031_15_gram372_left_eq : splitChild? row27031Orientation.signs box27031_15_gram372_run0 0 0 0 7 (62222666247459) false = box27031_15_gram372_left := by decide +kernel

private def box27031_15_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram372_run0 0 0 0 7 (62222666247459) true).map Grid.toRows)
private def box27031_15_gram372_right : Option (Grid 12) := box27031_15_gram372_rightRows.map Grid.ofRows
private theorem box27031_15_gram372_right_eq : splitChild? row27031Orientation.signs box27031_15_gram372_run0 0 0 0 7 (62222666247459) true = box27031_15_gram372_right := by decide +kernel

private def box27031_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram372_left.bind (run row27031Orientation.signs 32 0x42303210429732419231214074a9429793a4a9709370927090a4a974917490414231a470a340321074a991a4a9749174a470a14071402130321074a9a974a470327073402130321074a9a470213074a9a470327074a9a974a47074a9a974a470734074a990a7a974a4707130))).map Grid.toRows)
private def box27031_15_gram373_run0 : Option (Grid 12) := box27031_15_gram373_run0Rows.map Grid.ofRows
private theorem box27031_15_gram373_run0_eq : (box27031_15_gram372_left.bind (run row27031Orientation.signs 32 0x42303210429732419231214074a9429793a4a9709370927090a4a974917490414231a470a340321074a991a4a9749174a470a14071402130321074a9a974a470327073402130321074a9a470213074a9a470327074a9a974a47074a9a974a470734074a990a7a974a4707130)) = box27031_15_gram373_run0 := by decide +kernel

private def box27031_15_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram373_run0.bind (run row27031Orientation.signs 22 0x42303210429732419231214074a9429793a4a9709370927090a4a974917490414231a470a340321074a991a4))).map Grid.toRows)
private def box27031_15_gram373_run32 : Option (Grid 12) := box27031_15_gram373_run32Rows.map Grid.ofRows
private theorem box27031_15_gram373_run32_eq : (box27031_15_gram373_run0.bind (run row27031Orientation.signs 22 0x42303210429732419231214074a9429793a4a9709370927090a4a974917490414231a470a340321074a991a4)) = box27031_15_gram373_run32 := by decide +kernel

private theorem box27031_15_gram373_run : box27031_15_gram372_left.bind (run row27031Orientation.signs 54 0x42303210429732419231214074a9429793a4a9709370927090a4a974917490414231a470a340321074a991a4a9749174a470a14071402130321074a9a974a470327073402130321074a9a470213074a9a470327074a9a974a47074a9a974a470734074a990a7a974a4707130) = box27031_15_gram373_run32 :=
  run_from_eq row27031Orientation.signs 32 22 0x42303210429732419231214074a9429793a4a9709370927090a4a974917490414231a470a340321074a991a4a9749174a470a14071402130321074a9a974a470327073402130321074a9a470213074a9a470327074a9a974a47074a9a974a470734074a990a7a974a4707130 box27031_15_gram373_run0_eq (box27031_15_gram373_run32_eq)

def box27031_15_gram373 : Tree 12 := .close 54 0x42303210429732419231214074a9429793a4a9709370927090a4a974917490414231a470a340321074a991a4a9749174a470a14071402130321074a9a974a470327073402130321074a9a470213074a9a470327074a9a974a47074a9a974a470734074a990a7a974a4707130
private theorem box27031_15_gram373_checked : box27031_15_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram372_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram373_run (by decide +kernel)

private def box27031_15_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram372_right.bind (run row27031Orientation.signs 6 0x904191747140713073a07340))).map Grid.toRows)
private def box27031_15_gram374_run0 : Option (Grid 12) := box27031_15_gram374_run0Rows.map Grid.ofRows
private theorem box27031_15_gram374_run0_eq : (box27031_15_gram372_right.bind (run row27031Orientation.signs 6 0x904191747140713073a07340)) = box27031_15_gram374_run0 := by decide +kernel

private theorem box27031_15_gram374_run : box27031_15_gram372_right.bind (run row27031Orientation.signs 6 0x904191747140713073a07340) = box27031_15_gram374_run0 :=
  box27031_15_gram374_run0_eq

private def box27031_15_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram374_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram374_left : Option (Grid 12) := box27031_15_gram374_leftRows.map Grid.ofRows
private theorem box27031_15_gram374_left_eq : splitChild? row27031Orientation.signs box27031_15_gram374_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram374_left := by decide +kernel

private def box27031_15_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram374_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram374_right : Option (Grid 12) := box27031_15_gram374_rightRows.map Grid.ofRows
private theorem box27031_15_gram374_right_eq : splitChild? row27031Orientation.signs box27031_15_gram374_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram374_right := by decide +kernel

private def box27031_15_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram374_left.bind (run row27031Orientation.signs 6 0x21a0a140213032a0a470a270))).map Grid.toRows)
private def box27031_15_gram375_run0 : Option (Grid 12) := box27031_15_gram375_run0Rows.map Grid.ofRows
private theorem box27031_15_gram375_run0_eq : (box27031_15_gram374_left.bind (run row27031Orientation.signs 6 0x21a0a140213032a0a470a270)) = box27031_15_gram375_run0 := by decide +kernel

private theorem box27031_15_gram375_run : box27031_15_gram374_left.bind (run row27031Orientation.signs 6 0x21a0a140213032a0a470a270) = box27031_15_gram375_run0 :=
  box27031_15_gram375_run0_eq

private def box27031_15_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram375_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram375_left : Option (Grid 12) := box27031_15_gram375_leftRows.map Grid.ofRows
private theorem box27031_15_gram375_left_eq : splitChild? row27031Orientation.signs box27031_15_gram375_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram375_left := by decide +kernel

private def box27031_15_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram375_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram375_right : Option (Grid 12) := box27031_15_gram375_rightRows.map Grid.ofRows
private theorem box27031_15_gram375_right_eq : splitChild? row27031Orientation.signs box27031_15_gram375_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram375_right := by decide +kernel

private def box27031_15_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram375_left.bind (run row27031Orientation.signs 7 0x9074907292a1a971904191747140))).map Grid.toRows)
private def box27031_15_gram376_run0 : Option (Grid 12) := box27031_15_gram376_run0Rows.map Grid.ofRows
private theorem box27031_15_gram376_run0_eq : (box27031_15_gram375_left.bind (run row27031Orientation.signs 7 0x9074907292a1a971904191747140)) = box27031_15_gram376_run0 := by decide +kernel

private theorem box27031_15_gram376_run : box27031_15_gram375_left.bind (run row27031Orientation.signs 7 0x9074907292a1a971904191747140) = box27031_15_gram376_run0 :=
  box27031_15_gram376_run0_eq

def box27031_15_gram376 : Tree 12 := .close 7 0x9074907292a1a971904191747140
private theorem box27031_15_gram376_checked : box27031_15_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram375_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram376_run (by decide +kernel)

private def box27031_15_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram375_right.bind (run row27031Orientation.signs 10 0xa940a92092a790a4a974907292a1a971a4707140))).map Grid.toRows)
private def box27031_15_gram377_run0 : Option (Grid 12) := box27031_15_gram377_run0Rows.map Grid.ofRows
private theorem box27031_15_gram377_run0_eq : (box27031_15_gram375_right.bind (run row27031Orientation.signs 10 0xa940a92092a790a4a974907292a1a971a4707140)) = box27031_15_gram377_run0 := by decide +kernel

private theorem box27031_15_gram377_run : box27031_15_gram375_right.bind (run row27031Orientation.signs 10 0xa940a92092a790a4a974907292a1a971a4707140) = box27031_15_gram377_run0 :=
  box27031_15_gram377_run0_eq

def box27031_15_gram377 : Tree 12 := .close 10 0xa940a92092a790a4a974907292a1a971a4707140
private theorem box27031_15_gram377_checked : box27031_15_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram375_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram377_run (by decide +kernel)

def box27031_15_gram375 : Tree 12 := .split 6 0x21a0a140213032a0a470a270 4 7 (-142265425513501) box27031_15_gram376 box27031_15_gram377
private theorem box27031_15_gram375_checked : box27031_15_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram374_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram375_run box27031_15_gram375_left_eq box27031_15_gram375_right_eq box27031_15_gram376_checked box27031_15_gram377_checked

private def box27031_15_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram374_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram378_run0 : Option (Grid 12) := box27031_15_gram378_run0Rows.map Grid.ofRows
private theorem box27031_15_gram378_run0_eq : (box27031_15_gram374_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram378_run0 := by decide +kernel

private theorem box27031_15_gram378_run : box27031_15_gram374_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram378_run0 :=
  box27031_15_gram378_run0_eq

private def box27031_15_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram378_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram378_left : Option (Grid 12) := box27031_15_gram378_leftRows.map Grid.ofRows
private theorem box27031_15_gram378_left_eq : splitChild? row27031Orientation.signs box27031_15_gram378_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram378_left := by decide +kernel

private def box27031_15_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram378_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram378_right : Option (Grid 12) := box27031_15_gram378_rightRows.map Grid.ofRows
private theorem box27031_15_gram378_right_eq : splitChild? row27031Orientation.signs box27031_15_gram378_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram378_right := by decide +kernel

private def box27031_15_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram378_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_15_gram379_run0 : Option (Grid 12) := box27031_15_gram379_run0Rows.map Grid.ofRows
private theorem box27031_15_gram379_run0_eq : (box27031_15_gram378_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_15_gram379_run0 := by decide +kernel

private theorem box27031_15_gram379_run : box27031_15_gram378_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_15_gram379_run0 :=
  box27031_15_gram379_run0_eq

def box27031_15_gram379 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_15_gram379_checked : box27031_15_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram378_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram379_run (by decide +kernel)

private def box27031_15_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram378_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_15_gram380_run0 : Option (Grid 12) := box27031_15_gram380_run0Rows.map Grid.ofRows
private theorem box27031_15_gram380_run0_eq : (box27031_15_gram378_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_15_gram380_run0 := by decide +kernel

private theorem box27031_15_gram380_run : box27031_15_gram378_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_15_gram380_run0 :=
  box27031_15_gram380_run0_eq

def box27031_15_gram380 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_15_gram380_checked : box27031_15_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram378_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram380_run (by decide +kernel)

def box27031_15_gram378 : Tree 12 := .split 1 0xa270 4 7 (-142265425513501) box27031_15_gram379 box27031_15_gram380
private theorem box27031_15_gram378_checked : box27031_15_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram374_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram378_run box27031_15_gram378_left_eq box27031_15_gram378_right_eq box27031_15_gram379_checked box27031_15_gram380_checked

def box27031_15_gram374 : Tree 12 := .split 6 0x904191747140713073a07340 0 10 (-1122318424311) box27031_15_gram375 box27031_15_gram378
private theorem box27031_15_gram374_checked : box27031_15_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram372_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram374_run box27031_15_gram374_left_eq box27031_15_gram374_right_eq box27031_15_gram375_checked box27031_15_gram378_checked

def box27031_15_gram372 : Tree 12 := .split 3 0x73a0a340a470 0 7 (62222666247459) box27031_15_gram373 box27031_15_gram374
private theorem box27031_15_gram372_checked : box27031_15_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram358_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram372_run box27031_15_gram372_left_eq box27031_15_gram372_right_eq box27031_15_gram373_checked box27031_15_gram374_checked

def box27031_15_gram358 : Tree 12 := .split 2 0x73a0a430 4 7 (-164743236225480) box27031_15_gram359 box27031_15_gram372
private theorem box27031_15_gram358_checked : box27031_15_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram357_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram358_run box27031_15_gram358_left_eq box27031_15_gram358_right_eq box27031_15_gram359_checked box27031_15_gram372_checked

private def box27031_15_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram357_right.bind (run row27031Orientation.signs 8 0x3210213042a773a032a0a430a230a130))).map Grid.toRows)
private def box27031_15_gram381_run0 : Option (Grid 12) := box27031_15_gram381_run0Rows.map Grid.ofRows
private theorem box27031_15_gram381_run0_eq : (box27031_15_gram357_right.bind (run row27031Orientation.signs 8 0x3210213042a773a032a0a430a230a130)) = box27031_15_gram381_run0 := by decide +kernel

private theorem box27031_15_gram381_run : box27031_15_gram357_right.bind (run row27031Orientation.signs 8 0x3210213042a773a032a0a430a230a130) = box27031_15_gram381_run0 :=
  box27031_15_gram381_run0_eq

private def box27031_15_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram381_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram381_left : Option (Grid 12) := box27031_15_gram381_leftRows.map Grid.ofRows
private theorem box27031_15_gram381_left_eq : splitChild? row27031Orientation.signs box27031_15_gram381_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram381_left := by decide +kernel

private def box27031_15_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram381_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram381_right : Option (Grid 12) := box27031_15_gram381_rightRows.map Grid.ofRows
private theorem box27031_15_gram381_right_eq : splitChild? row27031Orientation.signs box27031_15_gram381_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram381_right := by decide +kernel

private def box27031_15_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram381_left.bind (run row27031Orientation.signs 7 0x50a4541050a454a1a140a4977340))).map Grid.toRows)
private def box27031_15_gram382_run0 : Option (Grid 12) := box27031_15_gram382_run0Rows.map Grid.ofRows
private theorem box27031_15_gram382_run0_eq : (box27031_15_gram381_left.bind (run row27031Orientation.signs 7 0x50a4541050a454a1a140a4977340)) = box27031_15_gram382_run0 := by decide +kernel

private theorem box27031_15_gram382_run : box27031_15_gram381_left.bind (run row27031Orientation.signs 7 0x50a4541050a454a1a140a4977340) = box27031_15_gram382_run0 :=
  box27031_15_gram382_run0_eq

private def box27031_15_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram382_run0 0 0 0 7 (62222666247459) false).map Grid.toRows)
private def box27031_15_gram382_left : Option (Grid 12) := box27031_15_gram382_leftRows.map Grid.ofRows
private theorem box27031_15_gram382_left_eq : splitChild? row27031Orientation.signs box27031_15_gram382_run0 0 0 0 7 (62222666247459) false = box27031_15_gram382_left := by decide +kernel

private def box27031_15_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram382_run0 0 0 0 7 (62222666247459) true).map Grid.toRows)
private def box27031_15_gram382_right : Option (Grid 12) := box27031_15_gram382_rightRows.map Grid.ofRows
private theorem box27031_15_gram382_right_eq : splitChild? row27031Orientation.signs box27031_15_gram382_run0 0 0 0 7 (62222666247459) true = box27031_15_gram382_right := by decide +kernel

private def box27031_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram382_left.bind (run row27031Orientation.signs 17 0x50a4541050a4541050a4541050a4541050a49041541050a491749072734071305410))).map Grid.toRows)
private def box27031_15_gram383_run0 : Option (Grid 12) := box27031_15_gram383_run0Rows.map Grid.ofRows
private theorem box27031_15_gram383_run0_eq : (box27031_15_gram382_left.bind (run row27031Orientation.signs 17 0x50a4541050a4541050a4541050a4541050a49041541050a491749072734071305410)) = box27031_15_gram383_run0 := by decide +kernel

private theorem box27031_15_gram383_run : box27031_15_gram382_left.bind (run row27031Orientation.signs 17 0x50a4541050a4541050a4541050a4541050a49041541050a491749072734071305410) = box27031_15_gram383_run0 :=
  box27031_15_gram383_run0_eq

private def box27031_15_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram383_run0 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram383_left : Option (Grid 12) := box27031_15_gram383_leftRows.map Grid.ofRows
private theorem box27031_15_gram383_left_eq : splitChild? row27031Orientation.signs box27031_15_gram383_run0 0 0 0 10 (45228023625717) false = box27031_15_gram383_left := by decide +kernel

private def box27031_15_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram383_run0 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram383_right : Option (Grid 12) := box27031_15_gram383_rightRows.map Grid.ofRows
private theorem box27031_15_gram383_right_eq : splitChild? row27031Orientation.signs box27031_15_gram383_run0 0 0 0 10 (45228023625717) true = box27031_15_gram383_right := by decide +kernel

private def box27031_15_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram383_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram384_run0 : Option (Grid 12) := box27031_15_gram384_run0Rows.map Grid.ofRows
private theorem box27031_15_gram384_run0_eq : (box27031_15_gram383_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram384_run0 := by decide +kernel

private theorem box27031_15_gram384_run : box27031_15_gram383_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram384_run0 :=
  box27031_15_gram384_run0_eq

private def box27031_15_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram384_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram384_left : Option (Grid 12) := box27031_15_gram384_leftRows.map Grid.ofRows
private theorem box27031_15_gram384_left_eq : splitChild? row27031Orientation.signs box27031_15_gram384_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram384_left := by decide +kernel

private def box27031_15_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram384_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram384_right : Option (Grid 12) := box27031_15_gram384_rightRows.map Grid.ofRows
private theorem box27031_15_gram384_right_eq : splitChild? row27031Orientation.signs box27031_15_gram384_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram384_right := by decide +kernel

private def box27031_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram384_left.bind (run row27031Orientation.signs 5 0xa094a970a49790a4a974))).map Grid.toRows)
private def box27031_15_gram385_run0 : Option (Grid 12) := box27031_15_gram385_run0Rows.map Grid.ofRows
private theorem box27031_15_gram385_run0_eq : (box27031_15_gram384_left.bind (run row27031Orientation.signs 5 0xa094a970a49790a4a974)) = box27031_15_gram385_run0 := by decide +kernel

private theorem box27031_15_gram385_run : box27031_15_gram384_left.bind (run row27031Orientation.signs 5 0xa094a970a49790a4a974) = box27031_15_gram385_run0 :=
  box27031_15_gram385_run0_eq

def box27031_15_gram385 : Tree 12 := .close 5 0xa094a970a49790a4a974
private theorem box27031_15_gram385_checked : box27031_15_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram384_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram385_run (by decide +kernel)

private def box27031_15_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram384_right.bind (run row27031Orientation.signs 3 0x709490a4a974))).map Grid.toRows)
private def box27031_15_gram386_run0 : Option (Grid 12) := box27031_15_gram386_run0Rows.map Grid.ofRows
private theorem box27031_15_gram386_run0_eq : (box27031_15_gram384_right.bind (run row27031Orientation.signs 3 0x709490a4a974)) = box27031_15_gram386_run0 := by decide +kernel

private theorem box27031_15_gram386_run : box27031_15_gram384_right.bind (run row27031Orientation.signs 3 0x709490a4a974) = box27031_15_gram386_run0 :=
  box27031_15_gram386_run0_eq

def box27031_15_gram386 : Tree 12 := .close 3 0x709490a4a974
private theorem box27031_15_gram386_checked : box27031_15_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram384_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram386_run (by decide +kernel)

def box27031_15_gram384 : Tree 12 := .split 1 0xa430 4 7 (-187221046937460) box27031_15_gram385 box27031_15_gram386
private theorem box27031_15_gram384_checked : box27031_15_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram383_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram384_run box27031_15_gram384_left_eq box27031_15_gram384_right_eq box27031_15_gram385_checked box27031_15_gram386_checked

private def box27031_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram383_right.bind (run row27031Orientation.signs 31 0x924092304230321042a990a7329793a492a490a4a054423154a0a970a4504250a940a34021305410521090a450a4a97454a373a032a0a270a450a340a430))).map Grid.toRows)
private def box27031_15_gram387_run0 : Option (Grid 12) := box27031_15_gram387_run0Rows.map Grid.ofRows
private theorem box27031_15_gram387_run0_eq : (box27031_15_gram383_right.bind (run row27031Orientation.signs 31 0x924092304230321042a990a7329793a492a490a4a054423154a0a970a4504250a940a34021305410521090a450a4a97454a373a032a0a270a450a340a430)) = box27031_15_gram387_run0 := by decide +kernel

private theorem box27031_15_gram387_run : box27031_15_gram383_right.bind (run row27031Orientation.signs 31 0x924092304230321042a990a7329793a492a490a4a054423154a0a970a4504250a940a34021305410521090a450a4a97454a373a032a0a270a450a340a430) = box27031_15_gram387_run0 :=
  box27031_15_gram387_run0_eq

def box27031_15_gram387 : Tree 12 := .close 31 0x924092304230321042a990a7329793a492a490a4a054423154a0a970a4504250a940a34021305410521090a450a4a97454a373a032a0a270a450a340a430
private theorem box27031_15_gram387_checked : box27031_15_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram383_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram387_run (by decide +kernel)

def box27031_15_gram383 : Tree 12 := .split 17 0x50a4541050a4541050a4541050a4541050a49041541050a491749072734071305410 0 10 (45228023625717) box27031_15_gram384 box27031_15_gram387
private theorem box27031_15_gram383_checked : box27031_15_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram382_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram383_run box27031_15_gram383_left_eq box27031_15_gram383_right_eq box27031_15_gram384_checked box27031_15_gram387_checked

private def box27031_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram382_right.bind (run row27031Orientation.signs 5 0x541050a4541050a45410))).map Grid.toRows)
private def box27031_15_gram388_run0 : Option (Grid 12) := box27031_15_gram388_run0Rows.map Grid.ofRows
private theorem box27031_15_gram388_run0_eq : (box27031_15_gram382_right.bind (run row27031Orientation.signs 5 0x541050a4541050a45410)) = box27031_15_gram388_run0 := by decide +kernel

private theorem box27031_15_gram388_run : box27031_15_gram382_right.bind (run row27031Orientation.signs 5 0x541050a4541050a45410) = box27031_15_gram388_run0 :=
  box27031_15_gram388_run0_eq

private def box27031_15_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram388_run0 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram388_left : Option (Grid 12) := box27031_15_gram388_leftRows.map Grid.ofRows
private theorem box27031_15_gram388_left_eq : splitChild? row27031Orientation.signs box27031_15_gram388_run0 0 0 0 10 (45228023625717) false = box27031_15_gram388_left := by decide +kernel

private def box27031_15_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram388_run0 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram388_right : Option (Grid 12) := box27031_15_gram388_rightRows.map Grid.ofRows
private theorem box27031_15_gram388_right_eq : splitChild? row27031Orientation.signs box27031_15_gram388_run0 0 0 0 10 (45228023625717) true = box27031_15_gram388_right := by decide +kernel

private def box27031_15_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram388_left.bind (run row27031Orientation.signs 4 0x9174713073a0a270))).map Grid.toRows)
private def box27031_15_gram389_run0 : Option (Grid 12) := box27031_15_gram389_run0Rows.map Grid.ofRows
private theorem box27031_15_gram389_run0_eq : (box27031_15_gram388_left.bind (run row27031Orientation.signs 4 0x9174713073a0a270)) = box27031_15_gram389_run0 := by decide +kernel

private theorem box27031_15_gram389_run : box27031_15_gram388_left.bind (run row27031Orientation.signs 4 0x9174713073a0a270) = box27031_15_gram389_run0 :=
  box27031_15_gram389_run0_eq

private def box27031_15_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram389_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram389_left : Option (Grid 12) := box27031_15_gram389_leftRows.map Grid.ofRows
private theorem box27031_15_gram389_left_eq : splitChild? row27031Orientation.signs box27031_15_gram389_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram389_left := by decide +kernel

private def box27031_15_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram389_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram389_right : Option (Grid 12) := box27031_15_gram389_rightRows.map Grid.ofRows
private theorem box27031_15_gram389_right_eq : splitChild? row27031Orientation.signs box27031_15_gram389_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram389_right := by decide +kernel

private def box27031_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram389_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470))).map Grid.toRows)
private def box27031_15_gram390_run0 : Option (Grid 12) := box27031_15_gram390_run0Rows.map Grid.ofRows
private theorem box27031_15_gram390_run0_eq : (box27031_15_gram389_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470)) = box27031_15_gram390_run0 := by decide +kernel

private theorem box27031_15_gram390_run : box27031_15_gram389_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470) = box27031_15_gram390_run0 :=
  box27031_15_gram390_run0_eq

def box27031_15_gram390 : Tree 12 := .close 6 0xa420429792a4a97442a0a470
private theorem box27031_15_gram390_checked : box27031_15_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram389_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram390_run (by decide +kernel)

private def box27031_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram389_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a9749071))).map Grid.toRows)
private def box27031_15_gram391_run0 : Option (Grid 12) := box27031_15_gram391_run0Rows.map Grid.ofRows
private theorem box27031_15_gram391_run0_eq : (box27031_15_gram389_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a9749071)) = box27031_15_gram391_run0 := by decide +kernel

private theorem box27031_15_gram391_run : box27031_15_gram389_right.bind (run row27031Orientation.signs 6 0x907292a092a790a4a9749071) = box27031_15_gram391_run0 :=
  box27031_15_gram391_run0_eq

def box27031_15_gram391 : Tree 12 := .close 6 0x907292a092a790a4a9749071
private theorem box27031_15_gram391_checked : box27031_15_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram389_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram391_run (by decide +kernel)

def box27031_15_gram389 : Tree 12 := .split 4 0x9174713073a0a270 4 7 (-187221046937460) box27031_15_gram390 box27031_15_gram391
private theorem box27031_15_gram389_checked : box27031_15_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram388_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram389_run box27031_15_gram389_left_eq box27031_15_gram389_right_eq box27031_15_gram390_checked box27031_15_gram391_checked

private def box27031_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram388_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a470a270a430))).map Grid.toRows)
private def box27031_15_gram392_run0 : Option (Grid 12) := box27031_15_gram392_run0Rows.map Grid.ofRows
private theorem box27031_15_gram392_run0_eq : (box27031_15_gram388_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a470a270a430)) = box27031_15_gram392_run0 := by decide +kernel

private theorem box27031_15_gram392_run : box27031_15_gram388_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a470a270a430) = box27031_15_gram392_run0 :=
  box27031_15_gram392_run0_eq

def box27031_15_gram392 : Tree 12 := .close 11 0xa42042a992a4a974a05474a054a042a0a470a270a430
private theorem box27031_15_gram392_checked : box27031_15_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram388_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram392_run (by decide +kernel)

def box27031_15_gram388 : Tree 12 := .split 5 0x541050a4541050a45410 0 10 (45228023625717) box27031_15_gram389 box27031_15_gram392
private theorem box27031_15_gram388_checked : box27031_15_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram382_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram388_run box27031_15_gram388_left_eq box27031_15_gram388_right_eq box27031_15_gram389_checked box27031_15_gram392_checked

def box27031_15_gram382 : Tree 12 := .split 7 0x50a4541050a454a1a140a4977340 0 7 (62222666247459) box27031_15_gram383 box27031_15_gram388
private theorem box27031_15_gram382_checked : box27031_15_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram381_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram382_run box27031_15_gram382_left_eq box27031_15_gram382_right_eq box27031_15_gram383_checked box27031_15_gram388_checked

private def box27031_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram381_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_15_gram393_run0 : Option (Grid 12) := box27031_15_gram393_run0Rows.map Grid.ofRows
private theorem box27031_15_gram393_run0_eq : (box27031_15_gram381_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_15_gram393_run0 := by decide +kernel

private theorem box27031_15_gram393_run : box27031_15_gram381_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_15_gram393_run0 :=
  box27031_15_gram393_run0_eq

private def box27031_15_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram393_run0 0 0 0 7 (62222666247459) false).map Grid.toRows)
private def box27031_15_gram393_left : Option (Grid 12) := box27031_15_gram393_leftRows.map Grid.ofRows
private theorem box27031_15_gram393_left_eq : splitChild? row27031Orientation.signs box27031_15_gram393_run0 0 0 0 7 (62222666247459) false = box27031_15_gram393_left := by decide +kernel

private def box27031_15_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram393_run0 0 0 0 7 (62222666247459) true).map Grid.toRows)
private def box27031_15_gram393_right : Option (Grid 12) := box27031_15_gram393_rightRows.map Grid.ofRows
private theorem box27031_15_gram393_right_eq : splitChild? row27031Orientation.signs box27031_15_gram393_run0 0 0 0 7 (62222666247459) true = box27031_15_gram393_right := by decide +kernel

private def box27031_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram393_left.bind (run row27031Orientation.signs 11 0x32102130321090412130917490723270734071407130))).map Grid.toRows)
private def box27031_15_gram394_run0 : Option (Grid 12) := box27031_15_gram394_run0Rows.map Grid.ofRows
private theorem box27031_15_gram394_run0_eq : (box27031_15_gram393_left.bind (run row27031Orientation.signs 11 0x32102130321090412130917490723270734071407130)) = box27031_15_gram394_run0 := by decide +kernel

private theorem box27031_15_gram394_run : box27031_15_gram393_left.bind (run row27031Orientation.signs 11 0x32102130321090412130917490723270734071407130) = box27031_15_gram394_run0 :=
  box27031_15_gram394_run0_eq

private def box27031_15_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram394_run0 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram394_left : Option (Grid 12) := box27031_15_gram394_leftRows.map Grid.ofRows
private theorem box27031_15_gram394_left_eq : splitChild? row27031Orientation.signs box27031_15_gram394_run0 0 0 0 10 (45228023625717) false = box27031_15_gram394_left := by decide +kernel

private def box27031_15_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram394_run0 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram394_right : Option (Grid 12) := box27031_15_gram394_rightRows.map Grid.ofRows
private theorem box27031_15_gram394_right_eq : splitChild? row27031Orientation.signs box27031_15_gram394_run0 0 0 0 10 (45228023625717) true = box27031_15_gram394_right := by decide +kernel

private theorem box27031_15_gram395_run : box27031_15_gram394_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram394_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram394_left

private def box27031_15_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram394_left 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram395_left : Option (Grid 12) := box27031_15_gram395_leftRows.map Grid.ofRows
private theorem box27031_15_gram395_left_eq : splitChild? row27031Orientation.signs box27031_15_gram394_left 0 0 4 7 (-142265425513501) false = box27031_15_gram395_left := by decide +kernel

private def box27031_15_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram394_left 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram395_right : Option (Grid 12) := box27031_15_gram395_rightRows.map Grid.ofRows
private theorem box27031_15_gram395_right_eq : splitChild? row27031Orientation.signs box27031_15_gram394_left 0 0 4 7 (-142265425513501) true = box27031_15_gram395_right := by decide +kernel

private def box27031_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram395_left.bind (run row27031Orientation.signs 17 0x42304297329793a492a0a970a470a27092707340709490749041a340a49791747140))).map Grid.toRows)
private def box27031_15_gram396_run0 : Option (Grid 12) := box27031_15_gram396_run0Rows.map Grid.ofRows
private theorem box27031_15_gram396_run0_eq : (box27031_15_gram395_left.bind (run row27031Orientation.signs 17 0x42304297329793a492a0a970a470a27092707340709490749041a340a49791747140)) = box27031_15_gram396_run0 := by decide +kernel

private theorem box27031_15_gram396_run : box27031_15_gram395_left.bind (run row27031Orientation.signs 17 0x42304297329793a492a0a970a470a27092707340709490749041a340a49791747140) = box27031_15_gram396_run0 :=
  box27031_15_gram396_run0_eq

def box27031_15_gram396 : Tree 12 := .close 17 0x42304297329793a492a0a970a470a27092707340709490749041a340a49791747140
private theorem box27031_15_gram396_checked : box27031_15_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram395_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram396_run (by decide +kernel)

private def box27031_15_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram395_right.bind (run row27031Orientation.signs 17 0x423032104297329793a492a44231a97093709270a340213090a4a97442a0a4707340))).map Grid.toRows)
private def box27031_15_gram397_run0 : Option (Grid 12) := box27031_15_gram397_run0Rows.map Grid.ofRows
private theorem box27031_15_gram397_run0_eq : (box27031_15_gram395_right.bind (run row27031Orientation.signs 17 0x423032104297329793a492a44231a97093709270a340213090a4a97442a0a4707340)) = box27031_15_gram397_run0 := by decide +kernel

private theorem box27031_15_gram397_run : box27031_15_gram395_right.bind (run row27031Orientation.signs 17 0x423032104297329793a492a44231a97093709270a340213090a4a97442a0a4707340) = box27031_15_gram397_run0 :=
  box27031_15_gram397_run0_eq

def box27031_15_gram397 : Tree 12 := .close 17 0x423032104297329793a492a44231a97093709270a340213090a4a97442a0a4707340
private theorem box27031_15_gram397_checked : box27031_15_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram395_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram397_run (by decide +kernel)

def box27031_15_gram395 : Tree 12 := .split 0 0x0 4 7 (-142265425513501) box27031_15_gram396 box27031_15_gram397
private theorem box27031_15_gram395_checked : box27031_15_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram394_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram395_run box27031_15_gram395_left_eq box27031_15_gram395_right_eq box27031_15_gram396_checked box27031_15_gram397_checked

private def box27031_15_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram394_right.bind (run row27031Orientation.signs 6 0x4231a2303210213032102130))).map Grid.toRows)
private def box27031_15_gram398_run0 : Option (Grid 12) := box27031_15_gram398_run0Rows.map Grid.ofRows
private theorem box27031_15_gram398_run0_eq : (box27031_15_gram394_right.bind (run row27031Orientation.signs 6 0x4231a2303210213032102130)) = box27031_15_gram398_run0 := by decide +kernel

private theorem box27031_15_gram398_run : box27031_15_gram394_right.bind (run row27031Orientation.signs 6 0x4231a2303210213032102130) = box27031_15_gram398_run0 :=
  box27031_15_gram398_run0_eq

private def box27031_15_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram398_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram398_left : Option (Grid 12) := box27031_15_gram398_leftRows.map Grid.ofRows
private theorem box27031_15_gram398_left_eq : splitChild? row27031Orientation.signs box27031_15_gram398_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram398_left := by decide +kernel

private def box27031_15_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram398_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram398_right : Option (Grid 12) := box27031_15_gram398_rightRows.map Grid.ofRows
private theorem box27031_15_gram398_right_eq : splitChild? row27031Orientation.signs box27031_15_gram398_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram398_right := by decide +kernel

private def box27031_15_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram398_left.bind (run row27031Orientation.signs 14 0x32404297329793a492a4a97093709270a340a49790a4a974a4707340))).map Grid.toRows)
private def box27031_15_gram399_run0 : Option (Grid 12) := box27031_15_gram399_run0Rows.map Grid.ofRows
private theorem box27031_15_gram399_run0_eq : (box27031_15_gram398_left.bind (run row27031Orientation.signs 14 0x32404297329793a492a4a97093709270a340a49790a4a974a4707340)) = box27031_15_gram399_run0 := by decide +kernel

private theorem box27031_15_gram399_run : box27031_15_gram398_left.bind (run row27031Orientation.signs 14 0x32404297329793a492a4a97093709270a340a49790a4a974a4707340) = box27031_15_gram399_run0 :=
  box27031_15_gram399_run0_eq

def box27031_15_gram399 : Tree 12 := .close 14 0x32404297329793a492a4a97093709270a340a49790a4a974a4707340
private theorem box27031_15_gram399_checked : box27031_15_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram398_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram399_run (by decide +kernel)

private def box27031_15_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram398_right.bind (run row27031Orientation.signs 13 0x42303210429792a4a9709270213090a4a974a470427032707340))).map Grid.toRows)
private def box27031_15_gram400_run0 : Option (Grid 12) := box27031_15_gram400_run0Rows.map Grid.ofRows
private theorem box27031_15_gram400_run0_eq : (box27031_15_gram398_right.bind (run row27031Orientation.signs 13 0x42303210429792a4a9709270213090a4a974a470427032707340)) = box27031_15_gram400_run0 := by decide +kernel

private theorem box27031_15_gram400_run : box27031_15_gram398_right.bind (run row27031Orientation.signs 13 0x42303210429792a4a9709270213090a4a974a470427032707340) = box27031_15_gram400_run0 :=
  box27031_15_gram400_run0_eq

def box27031_15_gram400 : Tree 12 := .close 13 0x42303210429792a4a9709270213090a4a974a470427032707340
private theorem box27031_15_gram400_checked : box27031_15_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram398_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram400_run (by decide +kernel)

def box27031_15_gram398 : Tree 12 := .split 6 0x4231a2303210213032102130 4 7 (-142265425513501) box27031_15_gram399 box27031_15_gram400
private theorem box27031_15_gram398_checked : box27031_15_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram394_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram398_run box27031_15_gram398_left_eq box27031_15_gram398_right_eq box27031_15_gram399_checked box27031_15_gram400_checked

def box27031_15_gram394 : Tree 12 := .split 11 0x32102130321090412130917490723270734071407130 0 10 (45228023625717) box27031_15_gram395 box27031_15_gram398
private theorem box27031_15_gram394_checked : box27031_15_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram393_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram394_run box27031_15_gram394_left_eq box27031_15_gram394_right_eq box27031_15_gram395_checked box27031_15_gram398_checked

private def box27031_15_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram393_right.bind (run row27031Orientation.signs 3 0x904191747130))).map Grid.toRows)
private def box27031_15_gram401_run0 : Option (Grid 12) := box27031_15_gram401_run0Rows.map Grid.ofRows
private theorem box27031_15_gram401_run0_eq : (box27031_15_gram393_right.bind (run row27031Orientation.signs 3 0x904191747130)) = box27031_15_gram401_run0 := by decide +kernel

private theorem box27031_15_gram401_run : box27031_15_gram393_right.bind (run row27031Orientation.signs 3 0x904191747130) = box27031_15_gram401_run0 :=
  box27031_15_gram401_run0_eq

private def box27031_15_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram401_run0 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram401_left : Option (Grid 12) := box27031_15_gram401_leftRows.map Grid.ofRows
private theorem box27031_15_gram401_left_eq : splitChild? row27031Orientation.signs box27031_15_gram401_run0 0 0 0 10 (45228023625717) false = box27031_15_gram401_left := by decide +kernel

private def box27031_15_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram401_run0 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram401_right : Option (Grid 12) := box27031_15_gram401_rightRows.map Grid.ofRows
private theorem box27031_15_gram401_right_eq : splitChild? row27031Orientation.signs box27031_15_gram401_run0 0 0 0 10 (45228023625717) true = box27031_15_gram401_right := by decide +kernel

private def box27031_15_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram401_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram402_run0 : Option (Grid 12) := box27031_15_gram402_run0Rows.map Grid.ofRows
private theorem box27031_15_gram402_run0_eq : (box27031_15_gram401_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram402_run0 := by decide +kernel

private theorem box27031_15_gram402_run : box27031_15_gram401_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram402_run0 :=
  box27031_15_gram402_run0_eq

private def box27031_15_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram402_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram402_left : Option (Grid 12) := box27031_15_gram402_leftRows.map Grid.ofRows
private theorem box27031_15_gram402_left_eq : splitChild? row27031Orientation.signs box27031_15_gram402_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram402_left := by decide +kernel

private def box27031_15_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram402_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram402_right : Option (Grid 12) := box27031_15_gram402_rightRows.map Grid.ofRows
private theorem box27031_15_gram402_right_eq : splitChild? row27031Orientation.signs box27031_15_gram402_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram402_right := by decide +kernel

private def box27031_15_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram402_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470))).map Grid.toRows)
private def box27031_15_gram403_run0 : Option (Grid 12) := box27031_15_gram403_run0Rows.map Grid.ofRows
private theorem box27031_15_gram403_run0_eq : (box27031_15_gram402_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470)) = box27031_15_gram403_run0 := by decide +kernel

private theorem box27031_15_gram403_run : box27031_15_gram402_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470) = box27031_15_gram403_run0 :=
  box27031_15_gram403_run0_eq

def box27031_15_gram403 : Tree 12 := .close 8 0x9074907292a0a97092a790a4a974a470
private theorem box27031_15_gram403_checked : box27031_15_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram402_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram403_run (by decide +kernel)

private def box27031_15_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram402_right.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470))).map Grid.toRows)
private def box27031_15_gram404_run0 : Option (Grid 12) := box27031_15_gram404_run0Rows.map Grid.ofRows
private theorem box27031_15_gram404_run0_eq : (box27031_15_gram402_right.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470)) = box27031_15_gram404_run0 := by decide +kernel

private theorem box27031_15_gram404_run : box27031_15_gram402_right.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470) = box27031_15_gram404_run0 :=
  box27031_15_gram404_run0_eq

def box27031_15_gram404 : Tree 12 := .close 8 0x9074907292a0a97092a790a4a974a470
private theorem box27031_15_gram404_checked : box27031_15_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram402_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram404_run (by decide +kernel)

def box27031_15_gram402 : Tree 12 := .split 1 0xa270 4 7 (-142265425513501) box27031_15_gram403 box27031_15_gram404
private theorem box27031_15_gram402_checked : box27031_15_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram401_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram402_run box27031_15_gram402_left_eq box27031_15_gram402_right_eq box27031_15_gram403_checked box27031_15_gram404_checked

private def box27031_15_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram401_right.bind (run row27031Orientation.signs 12 0x7094907490a4a974a497a940907292a7a974a470a270a430))).map Grid.toRows)
private def box27031_15_gram405_run0 : Option (Grid 12) := box27031_15_gram405_run0Rows.map Grid.ofRows
private theorem box27031_15_gram405_run0_eq : (box27031_15_gram401_right.bind (run row27031Orientation.signs 12 0x7094907490a4a974a497a940907292a7a974a470a270a430)) = box27031_15_gram405_run0 := by decide +kernel

private theorem box27031_15_gram405_run : box27031_15_gram401_right.bind (run row27031Orientation.signs 12 0x7094907490a4a974a497a940907292a7a974a470a270a430) = box27031_15_gram405_run0 :=
  box27031_15_gram405_run0_eq

def box27031_15_gram405 : Tree 12 := .close 12 0x7094907490a4a974a497a940907292a7a974a470a270a430
private theorem box27031_15_gram405_checked : box27031_15_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram401_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram405_run (by decide +kernel)

def box27031_15_gram401 : Tree 12 := .split 3 0x904191747130 0 10 (45228023625717) box27031_15_gram402 box27031_15_gram405
private theorem box27031_15_gram401_checked : box27031_15_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram393_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram401_run box27031_15_gram401_left_eq box27031_15_gram401_right_eq box27031_15_gram402_checked box27031_15_gram405_checked

def box27031_15_gram393 : Tree 12 := .split 1 0x7340 0 7 (62222666247459) box27031_15_gram394 box27031_15_gram401
private theorem box27031_15_gram393_checked : box27031_15_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram381_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram393_run box27031_15_gram393_left_eq box27031_15_gram393_right_eq box27031_15_gram394_checked box27031_15_gram401_checked

def box27031_15_gram381 : Tree 12 := .split 8 0x3210213042a773a032a0a430a230a130 4 7 (-164743236225480) box27031_15_gram382 box27031_15_gram393
private theorem box27031_15_gram381_checked : box27031_15_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram381_run box27031_15_gram381_left_eq box27031_15_gram381_right_eq box27031_15_gram382_checked box27031_15_gram393_checked

def box27031_15_gram357 : Tree 12 := .split 1 0x9072 0 10 (22052852600703) box27031_15_gram358 box27031_15_gram381
private theorem box27031_15_gram357_checked : box27031_15_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram356_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram357_run box27031_15_gram357_left_eq box27031_15_gram357_right_eq box27031_15_gram358_checked box27031_15_gram381_checked

private theorem box27031_15_gram406_run : box27031_15_gram356_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram356_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram356_right

private def box27031_15_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram356_right 0 0 0 10 (22052852600703) false).map Grid.toRows)
private def box27031_15_gram406_left : Option (Grid 12) := box27031_15_gram406_leftRows.map Grid.ofRows
private theorem box27031_15_gram406_left_eq : splitChild? row27031Orientation.signs box27031_15_gram356_right 0 0 0 10 (22052852600703) false = box27031_15_gram406_left := by decide +kernel

private def box27031_15_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram356_right 0 0 0 10 (22052852600703) true).map Grid.toRows)
private def box27031_15_gram406_right : Option (Grid 12) := box27031_15_gram406_rightRows.map Grid.ofRows
private theorem box27031_15_gram406_right_eq : splitChild? row27031Orientation.signs box27031_15_gram356_right 0 0 0 10 (22052852600703) true = box27031_15_gram406_right := by decide +kernel

private def box27031_15_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram406_left.bind (run row27031Orientation.signs 3 0x70a273a0a430))).map Grid.toRows)
private def box27031_15_gram407_run0 : Option (Grid 12) := box27031_15_gram407_run0Rows.map Grid.ofRows
private theorem box27031_15_gram407_run0_eq : (box27031_15_gram406_left.bind (run row27031Orientation.signs 3 0x70a273a0a430)) = box27031_15_gram407_run0 := by decide +kernel

private theorem box27031_15_gram407_run : box27031_15_gram406_left.bind (run row27031Orientation.signs 3 0x70a273a0a430) = box27031_15_gram407_run0 :=
  box27031_15_gram407_run0_eq

private def box27031_15_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram407_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram407_left : Option (Grid 12) := box27031_15_gram407_leftRows.map Grid.ofRows
private theorem box27031_15_gram407_left_eq : splitChild? row27031Orientation.signs box27031_15_gram407_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram407_left := by decide +kernel

private def box27031_15_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram407_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram407_right : Option (Grid 12) := box27031_15_gram407_rightRows.map Grid.ofRows
private theorem box27031_15_gram407_right_eq : splitChild? row27031Orientation.signs box27031_15_gram407_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram407_right := by decide +kernel

private def box27031_15_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram407_left.bind (run row27031Orientation.signs 4 0xa497719491747140))).map Grid.toRows)
private def box27031_15_gram408_run0 : Option (Grid 12) := box27031_15_gram408_run0Rows.map Grid.ofRows
private theorem box27031_15_gram408_run0_eq : (box27031_15_gram407_left.bind (run row27031Orientation.signs 4 0xa497719491747140)) = box27031_15_gram408_run0 := by decide +kernel

private theorem box27031_15_gram408_run : box27031_15_gram407_left.bind (run row27031Orientation.signs 4 0xa497719491747140) = box27031_15_gram408_run0 :=
  box27031_15_gram408_run0_eq

private def box27031_15_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram408_run0 0 0 0 7 (126390294560181) false).map Grid.toRows)
private def box27031_15_gram408_left : Option (Grid 12) := box27031_15_gram408_leftRows.map Grid.ofRows
private theorem box27031_15_gram408_left_eq : splitChild? row27031Orientation.signs box27031_15_gram408_run0 0 0 0 7 (126390294560181) false = box27031_15_gram408_left := by decide +kernel

private def box27031_15_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram408_run0 0 0 0 7 (126390294560181) true).map Grid.toRows)
private def box27031_15_gram408_right : Option (Grid 12) := box27031_15_gram408_rightRows.map Grid.ofRows
private theorem box27031_15_gram408_right_eq : splitChild? row27031Orientation.signs box27031_15_gram408_run0 0 0 0 7 (126390294560181) true = box27031_15_gram408_right := by decide +kernel

private def box27031_15_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram408_left.bind (run row27031Orientation.signs 2 0x91749072))).map Grid.toRows)
private def box27031_15_gram409_run0 : Option (Grid 12) := box27031_15_gram409_run0Rows.map Grid.ofRows
private theorem box27031_15_gram409_run0_eq : (box27031_15_gram408_left.bind (run row27031Orientation.signs 2 0x91749072)) = box27031_15_gram409_run0 := by decide +kernel

private theorem box27031_15_gram409_run : box27031_15_gram408_left.bind (run row27031Orientation.signs 2 0x91749072) = box27031_15_gram409_run0 :=
  box27031_15_gram409_run0_eq

private def box27031_15_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram409_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram409_left : Option (Grid 12) := box27031_15_gram409_leftRows.map Grid.ofRows
private theorem box27031_15_gram409_left_eq : splitChild? row27031Orientation.signs box27031_15_gram409_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram409_left := by decide +kernel

private def box27031_15_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram409_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram409_right : Option (Grid 12) := box27031_15_gram409_rightRows.map Grid.ofRows
private theorem box27031_15_gram409_right_eq : splitChild? row27031Orientation.signs box27031_15_gram409_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram409_right := by decide +kernel

private def box27031_15_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram409_left.bind (run row27031Orientation.signs 3 0x90a7a270a430))).map Grid.toRows)
private def box27031_15_gram410_run0 : Option (Grid 12) := box27031_15_gram410_run0Rows.map Grid.ofRows
private theorem box27031_15_gram410_run0_eq : (box27031_15_gram409_left.bind (run row27031Orientation.signs 3 0x90a7a270a430)) = box27031_15_gram410_run0 := by decide +kernel

private theorem box27031_15_gram410_run : box27031_15_gram409_left.bind (run row27031Orientation.signs 3 0x90a7a270a430) = box27031_15_gram410_run0 :=
  box27031_15_gram410_run0_eq

private def box27031_15_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram410_run0 0 0 4 7 (-187221046937460) false).map Grid.toRows)
private def box27031_15_gram410_left : Option (Grid 12) := box27031_15_gram410_leftRows.map Grid.ofRows
private theorem box27031_15_gram410_left_eq : splitChild? row27031Orientation.signs box27031_15_gram410_run0 0 0 4 7 (-187221046937460) false = box27031_15_gram410_left := by decide +kernel

private def box27031_15_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram410_run0 0 0 4 7 (-187221046937460) true).map Grid.toRows)
private def box27031_15_gram410_right : Option (Grid 12) := box27031_15_gram410_rightRows.map Grid.ofRows
private theorem box27031_15_gram410_right_eq : splitChild? row27031Orientation.signs box27031_15_gram410_run0 0 0 4 7 (-187221046937460) true = box27031_15_gram410_right := by decide +kernel

private def box27031_15_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram410_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_15_gram411_run0 : Option (Grid 12) := box27031_15_gram411_run0Rows.map Grid.ofRows
private theorem box27031_15_gram411_run0_eq : (box27031_15_gram410_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_15_gram411_run0 := by decide +kernel

private theorem box27031_15_gram411_run : box27031_15_gram410_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_15_gram411_run0 :=
  box27031_15_gram411_run0_eq

def box27031_15_gram411 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_15_gram411_checked : box27031_15_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram410_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram411_run (by decide +kernel)

private def box27031_15_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram410_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a97490717140))).map Grid.toRows)
private def box27031_15_gram412_run0 : Option (Grid 12) := box27031_15_gram412_run0Rows.map Grid.ofRows
private theorem box27031_15_gram412_run0_eq : (box27031_15_gram410_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a97490717140)) = box27031_15_gram412_run0 := by decide +kernel

private theorem box27031_15_gram412_run : box27031_15_gram410_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a97490717140) = box27031_15_gram412_run0 :=
  box27031_15_gram412_run0_eq

def box27031_15_gram412 : Tree 12 := .close 8 0x9074907292a092a790a4a97490717140
private theorem box27031_15_gram412_checked : box27031_15_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram410_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram412_run (by decide +kernel)

def box27031_15_gram410 : Tree 12 := .split 3 0x90a7a270a430 4 7 (-187221046937460) box27031_15_gram411 box27031_15_gram412
private theorem box27031_15_gram410_checked : box27031_15_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram409_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram410_run box27031_15_gram410_left_eq box27031_15_gram410_right_eq box27031_15_gram411_checked box27031_15_gram412_checked

private def box27031_15_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram409_right.bind (run row27031Orientation.signs 12 0xa094907292a0a97090a4907292a790a7a974a470a270a430))).map Grid.toRows)
private def box27031_15_gram413_run0 : Option (Grid 12) := box27031_15_gram413_run0Rows.map Grid.ofRows
private theorem box27031_15_gram413_run0_eq : (box27031_15_gram409_right.bind (run row27031Orientation.signs 12 0xa094907292a0a97090a4907292a790a7a974a470a270a430)) = box27031_15_gram413_run0 := by decide +kernel

private theorem box27031_15_gram413_run : box27031_15_gram409_right.bind (run row27031Orientation.signs 12 0xa094907292a0a97090a4907292a790a7a974a470a270a430) = box27031_15_gram413_run0 :=
  box27031_15_gram413_run0_eq

def box27031_15_gram413 : Tree 12 := .close 12 0xa094907292a0a97090a4907292a790a7a974a470a270a430
private theorem box27031_15_gram413_checked : box27031_15_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram409_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram413_run (by decide +kernel)

def box27031_15_gram409 : Tree 12 := .split 2 0x91749072 0 10 (-1122318424311) box27031_15_gram410 box27031_15_gram413
private theorem box27031_15_gram409_checked : box27031_15_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram408_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram409_run box27031_15_gram409_left_eq box27031_15_gram409_right_eq box27031_15_gram410_checked box27031_15_gram413_checked

private def box27031_15_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram408_right.bind (run row27031Orientation.signs 19 0xa240429792a442a092a7429792a3a27393a03270a340734090a4a97470a2907173a0a470a270))).map Grid.toRows)
private def box27031_15_gram414_run0 : Option (Grid 12) := box27031_15_gram414_run0Rows.map Grid.ofRows
private theorem box27031_15_gram414_run0_eq : (box27031_15_gram408_right.bind (run row27031Orientation.signs 19 0xa240429792a442a092a7429792a3a27393a03270a340734090a4a97470a2907173a0a470a270)) = box27031_15_gram414_run0 := by decide +kernel

private theorem box27031_15_gram414_run : box27031_15_gram408_right.bind (run row27031Orientation.signs 19 0xa240429792a442a092a7429792a3a27393a03270a340734090a4a97470a2907173a0a470a270) = box27031_15_gram414_run0 :=
  box27031_15_gram414_run0_eq

def box27031_15_gram414 : Tree 12 := .close 19 0xa240429792a442a092a7429792a3a27393a03270a340734090a4a97470a2907173a0a470a270
private theorem box27031_15_gram414_checked : box27031_15_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram408_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram414_run (by decide +kernel)

def box27031_15_gram408 : Tree 12 := .split 4 0xa497719491747140 0 7 (126390294560181) box27031_15_gram409 box27031_15_gram414
private theorem box27031_15_gram408_checked : box27031_15_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram407_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram408_run box27031_15_gram408_left_eq box27031_15_gram408_right_eq box27031_15_gram409_checked box27031_15_gram414_checked

private theorem box27031_15_gram415_run : box27031_15_gram407_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram407_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram407_right

private def box27031_15_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram407_right 0 0 0 7 (126390294560181) false).map Grid.toRows)
private def box27031_15_gram415_left : Option (Grid 12) := box27031_15_gram415_leftRows.map Grid.ofRows
private theorem box27031_15_gram415_left_eq : splitChild? row27031Orientation.signs box27031_15_gram407_right 0 0 0 7 (126390294560181) false = box27031_15_gram415_left := by decide +kernel

private def box27031_15_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram407_right 0 0 0 7 (126390294560181) true).map Grid.toRows)
private def box27031_15_gram415_right : Option (Grid 12) := box27031_15_gram415_rightRows.map Grid.ofRows
private theorem box27031_15_gram415_right_eq : splitChild? row27031Orientation.signs box27031_15_gram407_right 0 0 0 7 (126390294560181) true = box27031_15_gram415_right := by decide +kernel

private def box27031_15_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram415_left.bind (run row27031Orientation.signs 4 0x9174713090727340))).map Grid.toRows)
private def box27031_15_gram416_run0 : Option (Grid 12) := box27031_15_gram416_run0Rows.map Grid.ofRows
private theorem box27031_15_gram416_run0_eq : (box27031_15_gram415_left.bind (run row27031Orientation.signs 4 0x9174713090727340)) = box27031_15_gram416_run0 := by decide +kernel

private theorem box27031_15_gram416_run : box27031_15_gram415_left.bind (run row27031Orientation.signs 4 0x9174713090727340) = box27031_15_gram416_run0 :=
  box27031_15_gram416_run0_eq

private def box27031_15_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram416_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram416_left : Option (Grid 12) := box27031_15_gram416_leftRows.map Grid.ofRows
private theorem box27031_15_gram416_left_eq : splitChild? row27031Orientation.signs box27031_15_gram416_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram416_left := by decide +kernel

private def box27031_15_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram416_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram416_right : Option (Grid 12) := box27031_15_gram416_rightRows.map Grid.ofRows
private theorem box27031_15_gram416_right_eq : splitChild? row27031Orientation.signs box27031_15_gram416_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram416_right := by decide +kernel

private def box27031_15_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram416_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram417_run0 : Option (Grid 12) := box27031_15_gram417_run0Rows.map Grid.ofRows
private theorem box27031_15_gram417_run0_eq : (box27031_15_gram416_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram417_run0 := by decide +kernel

private theorem box27031_15_gram417_run : box27031_15_gram416_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram417_run0 :=
  box27031_15_gram417_run0_eq

private def box27031_15_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram417_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram417_left : Option (Grid 12) := box27031_15_gram417_leftRows.map Grid.ofRows
private theorem box27031_15_gram417_left_eq : splitChild? row27031Orientation.signs box27031_15_gram417_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram417_left := by decide +kernel

private def box27031_15_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram417_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram417_right : Option (Grid 12) := box27031_15_gram417_rightRows.map Grid.ofRows
private theorem box27031_15_gram417_right_eq : splitChild? row27031Orientation.signs box27031_15_gram417_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram417_right := by decide +kernel

private def box27031_15_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram417_left.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140))).map Grid.toRows)
private def box27031_15_gram418_run0 : Option (Grid 12) := box27031_15_gram418_run0Rows.map Grid.ofRows
private theorem box27031_15_gram418_run0_eq : (box27031_15_gram417_left.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140)) = box27031_15_gram418_run0 := by decide +kernel

private theorem box27031_15_gram418_run : box27031_15_gram417_left.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140) = box27031_15_gram418_run0 :=
  box27031_15_gram418_run0_eq

def box27031_15_gram418 : Tree 12 := .close 9 0x9074907292a0a97090a4a9749071a4707140
private theorem box27031_15_gram418_checked : box27031_15_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram417_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram418_run (by decide +kernel)

private def box27031_15_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram417_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140))).map Grid.toRows)
private def box27031_15_gram419_run0 : Option (Grid 12) := box27031_15_gram419_run0Rows.map Grid.ofRows
private theorem box27031_15_gram419_run0_eq : (box27031_15_gram417_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140)) = box27031_15_gram419_run0 := by decide +kernel

private theorem box27031_15_gram419_run : box27031_15_gram417_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140) = box27031_15_gram419_run0 :=
  box27031_15_gram419_run0_eq

def box27031_15_gram419 : Tree 12 := .close 9 0x9074907292a0a97090a4a9749071a4707140
private theorem box27031_15_gram419_checked : box27031_15_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram417_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram419_run (by decide +kernel)

def box27031_15_gram417 : Tree 12 := .split 1 0xa270 4 7 (-142265425513501) box27031_15_gram418 box27031_15_gram419
private theorem box27031_15_gram417_checked : box27031_15_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram416_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram417_run box27031_15_gram417_left_eq box27031_15_gram417_right_eq box27031_15_gram418_checked box27031_15_gram419_checked

private def box27031_15_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram416_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_15_gram420_run0 : Option (Grid 12) := box27031_15_gram420_run0Rows.map Grid.ofRows
private theorem box27031_15_gram420_run0_eq : (box27031_15_gram416_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_15_gram420_run0 := by decide +kernel

private theorem box27031_15_gram420_run : box27031_15_gram416_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_15_gram420_run0 :=
  box27031_15_gram420_run0_eq

private def box27031_15_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram420_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram420_left : Option (Grid 12) := box27031_15_gram420_leftRows.map Grid.ofRows
private theorem box27031_15_gram420_left_eq : splitChild? row27031Orientation.signs box27031_15_gram420_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram420_left := by decide +kernel

private def box27031_15_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram420_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram420_right : Option (Grid 12) := box27031_15_gram420_rightRows.map Grid.ofRows
private theorem box27031_15_gram420_right_eq : splitChild? row27031Orientation.signs box27031_15_gram420_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram420_right := by decide +kernel

private def box27031_15_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram420_left.bind (run row27031Orientation.signs 10 0x9074907292a0a97092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_15_gram421_run0 : Option (Grid 12) := box27031_15_gram421_run0Rows.map Grid.ofRows
private theorem box27031_15_gram421_run0_eq : (box27031_15_gram420_left.bind (run row27031Orientation.signs 10 0x9074907292a0a97092a790a4a9749071a4707140)) = box27031_15_gram421_run0 := by decide +kernel

private theorem box27031_15_gram421_run : box27031_15_gram420_left.bind (run row27031Orientation.signs 10 0x9074907292a0a97092a790a4a9749071a4707140) = box27031_15_gram421_run0 :=
  box27031_15_gram421_run0_eq

def box27031_15_gram421 : Tree 12 := .close 10 0x9074907292a0a97092a790a4a9749071a4707140
private theorem box27031_15_gram421_checked : box27031_15_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram420_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram421_run (by decide +kernel)

private def box27031_15_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram420_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_15_gram422_run0 : Option (Grid 12) := box27031_15_gram422_run0Rows.map Grid.ofRows
private theorem box27031_15_gram422_run0_eq : (box27031_15_gram420_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_15_gram422_run0 := by decide +kernel

private theorem box27031_15_gram422_run : box27031_15_gram420_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_15_gram422_run0 :=
  box27031_15_gram422_run0_eq

def box27031_15_gram422 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_15_gram422_checked : box27031_15_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram422_run (by decide +kernel)

def box27031_15_gram420 : Tree 12 := .split 1 0xa270 4 7 (-142265425513501) box27031_15_gram421 box27031_15_gram422
private theorem box27031_15_gram420_checked : box27031_15_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram416_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram420_run box27031_15_gram420_left_eq box27031_15_gram420_right_eq box27031_15_gram421_checked box27031_15_gram422_checked

def box27031_15_gram416 : Tree 12 := .split 4 0x9174713090727340 0 10 (-1122318424311) box27031_15_gram417 box27031_15_gram420
private theorem box27031_15_gram416_checked : box27031_15_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram415_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram416_run box27031_15_gram416_left_eq box27031_15_gram416_right_eq box27031_15_gram417_checked box27031_15_gram420_checked

private def box27031_15_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram415_right.bind (run row27031Orientation.signs 4 0x90a770a2a2704270))).map Grid.toRows)
private def box27031_15_gram423_run0 : Option (Grid 12) := box27031_15_gram423_run0Rows.map Grid.ofRows
private theorem box27031_15_gram423_run0_eq : (box27031_15_gram415_right.bind (run row27031Orientation.signs 4 0x90a770a2a2704270)) = box27031_15_gram423_run0 := by decide +kernel

private theorem box27031_15_gram423_run : box27031_15_gram415_right.bind (run row27031Orientation.signs 4 0x90a770a2a2704270) = box27031_15_gram423_run0 :=
  box27031_15_gram423_run0_eq

private def box27031_15_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram423_run0 0 0 0 10 (-1122318424311) false).map Grid.toRows)
private def box27031_15_gram423_left : Option (Grid 12) := box27031_15_gram423_leftRows.map Grid.ofRows
private theorem box27031_15_gram423_left_eq : splitChild? row27031Orientation.signs box27031_15_gram423_run0 0 0 0 10 (-1122318424311) false = box27031_15_gram423_left := by decide +kernel

private def box27031_15_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram423_run0 0 0 0 10 (-1122318424311) true).map Grid.toRows)
private def box27031_15_gram423_right : Option (Grid 12) := box27031_15_gram423_rightRows.map Grid.ofRows
private theorem box27031_15_gram423_right_eq : splitChild? row27031Orientation.signs box27031_15_gram423_run0 0 0 0 10 (-1122318424311) true = box27031_15_gram423_right := by decide +kernel

private def box27031_15_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram423_left.bind (run row27031Orientation.signs 5 0x907242a0a470a270a430))).map Grid.toRows)
private def box27031_15_gram424_run0 : Option (Grid 12) := box27031_15_gram424_run0Rows.map Grid.ofRows
private theorem box27031_15_gram424_run0_eq : (box27031_15_gram423_left.bind (run row27031Orientation.signs 5 0x907242a0a470a270a430)) = box27031_15_gram424_run0 := by decide +kernel

private theorem box27031_15_gram424_run : box27031_15_gram423_left.bind (run row27031Orientation.signs 5 0x907242a0a470a270a430) = box27031_15_gram424_run0 :=
  box27031_15_gram424_run0_eq

private def box27031_15_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram424_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram424_left : Option (Grid 12) := box27031_15_gram424_leftRows.map Grid.ofRows
private theorem box27031_15_gram424_left_eq : splitChild? row27031Orientation.signs box27031_15_gram424_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram424_left := by decide +kernel

private def box27031_15_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram424_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram424_right : Option (Grid 12) := box27031_15_gram424_rightRows.map Grid.ofRows
private theorem box27031_15_gram424_right_eq : splitChild? row27031Orientation.signs box27031_15_gram424_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram424_right := by decide +kernel

private def box27031_15_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram424_left.bind (run row27031Orientation.signs 7 0x9074907292a0924090a4a974a470))).map Grid.toRows)
private def box27031_15_gram425_run0 : Option (Grid 12) := box27031_15_gram425_run0Rows.map Grid.ofRows
private theorem box27031_15_gram425_run0_eq : (box27031_15_gram424_left.bind (run row27031Orientation.signs 7 0x9074907292a0924090a4a974a470)) = box27031_15_gram425_run0 := by decide +kernel

private theorem box27031_15_gram425_run : box27031_15_gram424_left.bind (run row27031Orientation.signs 7 0x9074907292a0924090a4a974a470) = box27031_15_gram425_run0 :=
  box27031_15_gram425_run0_eq

def box27031_15_gram425 : Tree 12 := .close 7 0x9074907292a0924090a4a974a470
private theorem box27031_15_gram425_checked : box27031_15_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram424_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram425_run (by decide +kernel)

private def box27031_15_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram424_right.bind (run row27031Orientation.signs 4 0x7420429792a7a974))).map Grid.toRows)
private def box27031_15_gram426_run0 : Option (Grid 12) := box27031_15_gram426_run0Rows.map Grid.ofRows
private theorem box27031_15_gram426_run0_eq : (box27031_15_gram424_right.bind (run row27031Orientation.signs 4 0x7420429792a7a974)) = box27031_15_gram426_run0 := by decide +kernel

private theorem box27031_15_gram426_run : box27031_15_gram424_right.bind (run row27031Orientation.signs 4 0x7420429792a7a974) = box27031_15_gram426_run0 :=
  box27031_15_gram426_run0_eq

def box27031_15_gram426 : Tree 12 := .close 4 0x7420429792a7a974
private theorem box27031_15_gram426_checked : box27031_15_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram424_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram426_run (by decide +kernel)

def box27031_15_gram424 : Tree 12 := .split 5 0x907242a0a470a270a430 4 7 (-142265425513501) box27031_15_gram425 box27031_15_gram426
private theorem box27031_15_gram424_checked : box27031_15_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram423_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram424_run box27031_15_gram424_left_eq box27031_15_gram424_right_eq box27031_15_gram425_checked box27031_15_gram426_checked

private def box27031_15_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram423_right.bind (run row27031Orientation.signs 17 0x74a0a4907490a970a940907470a29072a270924090a4a97470a242a0a470a270a430))).map Grid.toRows)
private def box27031_15_gram427_run0 : Option (Grid 12) := box27031_15_gram427_run0Rows.map Grid.ofRows
private theorem box27031_15_gram427_run0_eq : (box27031_15_gram423_right.bind (run row27031Orientation.signs 17 0x74a0a4907490a970a940907470a29072a270924090a4a97470a242a0a470a270a430)) = box27031_15_gram427_run0 := by decide +kernel

private theorem box27031_15_gram427_run : box27031_15_gram423_right.bind (run row27031Orientation.signs 17 0x74a0a4907490a970a940907470a29072a270924090a4a97470a242a0a470a270a430) = box27031_15_gram427_run0 :=
  box27031_15_gram427_run0_eq

def box27031_15_gram427 : Tree 12 := .close 17 0x74a0a4907490a970a940907470a29072a270924090a4a97470a242a0a470a270a430
private theorem box27031_15_gram427_checked : box27031_15_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram423_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram427_run (by decide +kernel)

def box27031_15_gram423 : Tree 12 := .split 4 0x90a770a2a2704270 0 10 (-1122318424311) box27031_15_gram424 box27031_15_gram427
private theorem box27031_15_gram423_checked : box27031_15_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram415_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram423_run box27031_15_gram423_left_eq box27031_15_gram423_right_eq box27031_15_gram424_checked box27031_15_gram427_checked

def box27031_15_gram415 : Tree 12 := .split 0 0x0 0 7 (126390294560181) box27031_15_gram416 box27031_15_gram423
private theorem box27031_15_gram415_checked : box27031_15_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram407_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram415_run box27031_15_gram415_left_eq box27031_15_gram415_right_eq box27031_15_gram416_checked box27031_15_gram423_checked

def box27031_15_gram407 : Tree 12 := .split 3 0x70a273a0a430 4 7 (-164743236225480) box27031_15_gram408 box27031_15_gram415
private theorem box27031_15_gram407_checked : box27031_15_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram406_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram407_run box27031_15_gram407_left_eq box27031_15_gram407_right_eq box27031_15_gram408_checked box27031_15_gram415_checked

private def box27031_15_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram406_right.bind (run row27031Orientation.signs 8 0xa4703270734090a770a273a032a0a430))).map Grid.toRows)
private def box27031_15_gram428_run0 : Option (Grid 12) := box27031_15_gram428_run0Rows.map Grid.ofRows
private theorem box27031_15_gram428_run0_eq : (box27031_15_gram406_right.bind (run row27031Orientation.signs 8 0xa4703270734090a770a273a032a0a430)) = box27031_15_gram428_run0 := by decide +kernel

private theorem box27031_15_gram428_run : box27031_15_gram406_right.bind (run row27031Orientation.signs 8 0xa4703270734090a770a273a032a0a430) = box27031_15_gram428_run0 :=
  box27031_15_gram428_run0_eq

private def box27031_15_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram428_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27031_15_gram428_left : Option (Grid 12) := box27031_15_gram428_leftRows.map Grid.ofRows
private theorem box27031_15_gram428_left_eq : splitChild? row27031Orientation.signs box27031_15_gram428_run0 0 0 4 7 (-164743236225480) false = box27031_15_gram428_left := by decide +kernel

private def box27031_15_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram428_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27031_15_gram428_right : Option (Grid 12) := box27031_15_gram428_rightRows.map Grid.ofRows
private theorem box27031_15_gram428_right_eq : splitChild? row27031Orientation.signs box27031_15_gram428_run0 0 0 4 7 (-164743236225480) true = box27031_15_gram428_right := by decide +kernel

private def box27031_15_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram428_left.bind (run row27031Orientation.signs 13 0x9072923193a032709140213090a470a4a974a043a47032707340))).map Grid.toRows)
private def box27031_15_gram429_run0 : Option (Grid 12) := box27031_15_gram429_run0Rows.map Grid.ofRows
private theorem box27031_15_gram429_run0_eq : (box27031_15_gram428_left.bind (run row27031Orientation.signs 13 0x9072923193a032709140213090a470a4a974a043a47032707340)) = box27031_15_gram429_run0 := by decide +kernel

private theorem box27031_15_gram429_run : box27031_15_gram428_left.bind (run row27031Orientation.signs 13 0x9072923193a032709140213090a470a4a974a043a47032707340) = box27031_15_gram429_run0 :=
  box27031_15_gram429_run0_eq

def box27031_15_gram429 : Tree 12 := .close 13 0x9072923193a032709140213090a470a4a974a043a47032707340
private theorem box27031_15_gram429_checked : box27031_15_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram428_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram429_run (by decide +kernel)

private def box27031_15_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram428_right.bind (run row27031Orientation.signs 2 0x90a7a974))).map Grid.toRows)
private def box27031_15_gram430_run0 : Option (Grid 12) := box27031_15_gram430_run0Rows.map Grid.ofRows
private theorem box27031_15_gram430_run0_eq : (box27031_15_gram428_right.bind (run row27031Orientation.signs 2 0x90a7a974)) = box27031_15_gram430_run0 := by decide +kernel

private theorem box27031_15_gram430_run : box27031_15_gram428_right.bind (run row27031Orientation.signs 2 0x90a7a974) = box27031_15_gram430_run0 :=
  box27031_15_gram430_run0_eq

private def box27031_15_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram430_run0 0 0 0 10 (45228023625717) false).map Grid.toRows)
private def box27031_15_gram430_left : Option (Grid 12) := box27031_15_gram430_leftRows.map Grid.ofRows
private theorem box27031_15_gram430_left_eq : splitChild? row27031Orientation.signs box27031_15_gram430_run0 0 0 0 10 (45228023625717) false = box27031_15_gram430_left := by decide +kernel

private def box27031_15_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram430_run0 0 0 0 10 (45228023625717) true).map Grid.toRows)
private def box27031_15_gram430_right : Option (Grid 12) := box27031_15_gram430_rightRows.map Grid.ofRows
private theorem box27031_15_gram430_right_eq : splitChild? row27031Orientation.signs box27031_15_gram430_run0 0 0 0 10 (45228023625717) true = box27031_15_gram430_right := by decide +kernel

private def box27031_15_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram430_left.bind (run row27031Orientation.signs 18 0x4297907292a742a0a27070a2a27070a2a27090a4a97470a2a470a270427070a2a270a430))).map Grid.toRows)
private def box27031_15_gram431_run0 : Option (Grid 12) := box27031_15_gram431_run0Rows.map Grid.ofRows
private theorem box27031_15_gram431_run0_eq : (box27031_15_gram430_left.bind (run row27031Orientation.signs 18 0x4297907292a742a0a27070a2a27070a2a27090a4a97470a2a470a270427070a2a270a430)) = box27031_15_gram431_run0 := by decide +kernel

private theorem box27031_15_gram431_run : box27031_15_gram430_left.bind (run row27031Orientation.signs 18 0x4297907292a742a0a27070a2a27070a2a27090a4a97470a2a470a270427070a2a270a430) = box27031_15_gram431_run0 :=
  box27031_15_gram431_run0_eq

private def box27031_15_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram431_run0 0 0 4 7 (-142265425513501) false).map Grid.toRows)
private def box27031_15_gram431_left : Option (Grid 12) := box27031_15_gram431_leftRows.map Grid.ofRows
private theorem box27031_15_gram431_left_eq : splitChild? row27031Orientation.signs box27031_15_gram431_run0 0 0 4 7 (-142265425513501) false = box27031_15_gram431_left := by decide +kernel

private def box27031_15_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram431_run0 0 0 4 7 (-142265425513501) true).map Grid.toRows)
private def box27031_15_gram431_right : Option (Grid 12) := box27031_15_gram431_rightRows.map Grid.ofRows
private theorem box27031_15_gram431_right_eq : splitChild? row27031Orientation.signs box27031_15_gram431_run0 0 0 4 7 (-142265425513501) true = box27031_15_gram431_right := by decide +kernel

private def box27031_15_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram431_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_15_gram432_run0 : Option (Grid 12) := box27031_15_gram432_run0Rows.map Grid.ofRows
private theorem box27031_15_gram432_run0_eq : (box27031_15_gram431_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_15_gram432_run0 := by decide +kernel

private theorem box27031_15_gram432_run : box27031_15_gram431_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_15_gram432_run0 :=
  box27031_15_gram432_run0_eq

def box27031_15_gram432 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_15_gram432_checked : box27031_15_gram432.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram431_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram432_run (by decide +kernel)

private def box27031_15_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram431_right.bind (run row27031Orientation.signs 5 0x42909270427070949074))).map Grid.toRows)
private def box27031_15_gram433_run0 : Option (Grid 12) := box27031_15_gram433_run0Rows.map Grid.ofRows
private theorem box27031_15_gram433_run0_eq : (box27031_15_gram431_right.bind (run row27031Orientation.signs 5 0x42909270427070949074)) = box27031_15_gram433_run0 := by decide +kernel

private theorem box27031_15_gram433_run : box27031_15_gram431_right.bind (run row27031Orientation.signs 5 0x42909270427070949074) = box27031_15_gram433_run0 :=
  box27031_15_gram433_run0_eq

def box27031_15_gram433 : Tree 12 := .close 5 0x42909270427070949074
private theorem box27031_15_gram433_checked : box27031_15_gram433.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram431_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram433_run (by decide +kernel)

def box27031_15_gram431 : Tree 12 := .split 18 0x4297907292a742a0a27070a2a27070a2a27090a4a97470a2a470a270427070a2a270a430 4 7 (-142265425513501) box27031_15_gram432 box27031_15_gram433
private theorem box27031_15_gram431_checked : box27031_15_gram431.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram430_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram431_run box27031_15_gram431_left_eq box27031_15_gram431_right_eq box27031_15_gram432_checked box27031_15_gram433_checked

private def box27031_15_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram430_right.bind (run row27031Orientation.signs 12 0x7094907292a790a4a974a27370a273a0a470a340a430a230))).map Grid.toRows)
private def box27031_15_gram434_run0 : Option (Grid 12) := box27031_15_gram434_run0Rows.map Grid.ofRows
private theorem box27031_15_gram434_run0_eq : (box27031_15_gram430_right.bind (run row27031Orientation.signs 12 0x7094907292a790a4a974a27370a273a0a470a340a430a230)) = box27031_15_gram434_run0 := by decide +kernel

private theorem box27031_15_gram434_run : box27031_15_gram430_right.bind (run row27031Orientation.signs 12 0x7094907292a790a4a974a27370a273a0a470a340a430a230) = box27031_15_gram434_run0 :=
  box27031_15_gram434_run0_eq

def box27031_15_gram434 : Tree 12 := .close 12 0x7094907292a790a4a974a27370a273a0a470a340a430a230
private theorem box27031_15_gram434_checked : box27031_15_gram434.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram430_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram434_run (by decide +kernel)

def box27031_15_gram430 : Tree 12 := .split 2 0x90a7a974 0 10 (45228023625717) box27031_15_gram431 box27031_15_gram434
private theorem box27031_15_gram430_checked : box27031_15_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram428_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram430_run box27031_15_gram430_left_eq box27031_15_gram430_right_eq box27031_15_gram431_checked box27031_15_gram434_checked

def box27031_15_gram428 : Tree 12 := .split 8 0xa4703270734090a770a273a032a0a430 4 7 (-164743236225480) box27031_15_gram429 box27031_15_gram430
private theorem box27031_15_gram428_checked : box27031_15_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram406_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram428_run box27031_15_gram428_left_eq box27031_15_gram428_right_eq box27031_15_gram429_checked box27031_15_gram430_checked

def box27031_15_gram406 : Tree 12 := .split 0 0x0 0 10 (22052852600703) box27031_15_gram407 box27031_15_gram428
private theorem box27031_15_gram406_checked : box27031_15_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram356_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram406_run box27031_15_gram406_left_eq box27031_15_gram406_right_eq box27031_15_gram407_checked box27031_15_gram428_checked

def box27031_15_gram356 : Tree 12 := .split 1 0xa497 0 7 (94568960541316) box27031_15_gram357 box27031_15_gram406
theorem box27031_15_gram356_checked : box27031_15_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram355_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram356_run box27031_15_gram356_left_eq box27031_15_gram356_right_eq box27031_15_gram357_checked box27031_15_gram406_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
