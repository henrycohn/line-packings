module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_10_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram353_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_10_gram354_run0 : Option (Grid 12) := box27031_10_gram354_run0Rows.map Grid.ofRows
private theorem box27031_10_gram354_run0_eq : (box27031_10_gram353_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_10_gram354_run0 := by decide +kernel

private theorem box27031_10_gram354_run : box27031_10_gram353_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_10_gram354_run0 :=
  box27031_10_gram354_run0_eq

private def box27031_10_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram354_run0 0 0 0 7 (90632206627561) false).map Grid.toRows)
private def box27031_10_gram354_left : Option (Grid 12) := box27031_10_gram354_leftRows.map Grid.ofRows
private theorem box27031_10_gram354_left_eq : splitChild? row27031Orientation.signs box27031_10_gram354_run0 0 0 0 7 (90632206627561) false = box27031_10_gram354_left := by decide +kernel

private def box27031_10_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram354_run0 0 0 0 7 (90632206627561) true).map Grid.toRows)
private def box27031_10_gram354_right : Option (Grid 12) := box27031_10_gram354_rightRows.map Grid.ofRows
private theorem box27031_10_gram354_right_eq : splitChild? row27031Orientation.signs box27031_10_gram354_run0 0 0 0 7 (90632206627561) true = box27031_10_gram354_right := by decide +kernel

private def box27031_10_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram354_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_10_gram355_run0 : Option (Grid 12) := box27031_10_gram355_run0Rows.map Grid.ofRows
private theorem box27031_10_gram355_run0_eq : (box27031_10_gram354_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_10_gram355_run0 := by decide +kernel

private theorem box27031_10_gram355_run : box27031_10_gram354_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_10_gram355_run0 :=
  box27031_10_gram355_run0_eq

private def box27031_10_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram355_run0 0 0 0 10 (26599171140223) false).map Grid.toRows)
private def box27031_10_gram355_left : Option (Grid 12) := box27031_10_gram355_leftRows.map Grid.ofRows
private theorem box27031_10_gram355_left_eq : splitChild? row27031Orientation.signs box27031_10_gram355_run0 0 0 0 10 (26599171140223) false = box27031_10_gram355_left := by decide +kernel

private def box27031_10_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram355_run0 0 0 0 10 (26599171140223) true).map Grid.toRows)
private def box27031_10_gram355_right : Option (Grid 12) := box27031_10_gram355_rightRows.map Grid.ofRows
private theorem box27031_10_gram355_right_eq : splitChild? row27031Orientation.signs box27031_10_gram355_run0 0 0 0 10 (26599171140223) true = box27031_10_gram355_right := by decide +kernel

private def box27031_10_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram355_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram356_run0 : Option (Grid 12) := box27031_10_gram356_run0Rows.map Grid.ofRows
private theorem box27031_10_gram356_run0_eq : (box27031_10_gram355_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram356_run0 := by decide +kernel

private theorem box27031_10_gram356_run : box27031_10_gram355_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram356_run0 :=
  box27031_10_gram356_run0_eq

private def box27031_10_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram356_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram356_left : Option (Grid 12) := box27031_10_gram356_leftRows.map Grid.ofRows
private theorem box27031_10_gram356_left_eq : splitChild? row27031Orientation.signs box27031_10_gram356_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram356_left := by decide +kernel

private def box27031_10_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram356_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram356_right : Option (Grid 12) := box27031_10_gram356_rightRows.map Grid.ofRows
private theorem box27031_10_gram356_right_eq : splitChild? row27031Orientation.signs box27031_10_gram356_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram356_right := by decide +kernel

private def box27031_10_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram356_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_10_gram357_run0 : Option (Grid 12) := box27031_10_gram357_run0Rows.map Grid.ofRows
private theorem box27031_10_gram357_run0_eq : (box27031_10_gram356_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_10_gram357_run0 := by decide +kernel

private theorem box27031_10_gram357_run : box27031_10_gram356_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_10_gram357_run0 :=
  box27031_10_gram357_run0_eq

private def box27031_10_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram357_run0 0 0 0 7 (57518962745905) false).map Grid.toRows)
private def box27031_10_gram357_left : Option (Grid 12) := box27031_10_gram357_leftRows.map Grid.ofRows
private theorem box27031_10_gram357_left_eq : splitChild? row27031Orientation.signs box27031_10_gram357_run0 0 0 0 7 (57518962745905) false = box27031_10_gram357_left := by decide +kernel

private def box27031_10_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram357_run0 0 0 0 7 (57518962745905) true).map Grid.toRows)
private def box27031_10_gram357_right : Option (Grid 12) := box27031_10_gram357_rightRows.map Grid.ofRows
private theorem box27031_10_gram357_right_eq : splitChild? row27031Orientation.signs box27031_10_gram357_run0 0 0 0 7 (57518962745905) true = box27031_10_gram357_right := by decide +kernel

private def box27031_10_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram357_left.bind (run row27031Orientation.signs 5 0xa497a94090a7a974a470))).map Grid.toRows)
private def box27031_10_gram358_run0 : Option (Grid 12) := box27031_10_gram358_run0Rows.map Grid.ofRows
private theorem box27031_10_gram358_run0_eq : (box27031_10_gram357_left.bind (run row27031Orientation.signs 5 0xa497a94090a7a974a470)) = box27031_10_gram358_run0 := by decide +kernel

private theorem box27031_10_gram358_run : box27031_10_gram357_left.bind (run row27031Orientation.signs 5 0xa497a94090a7a974a470) = box27031_10_gram358_run0 :=
  box27031_10_gram358_run0_eq

def box27031_10_gram358 : Tree 12 := .close 5 0xa497a94090a7a974a470
private theorem box27031_10_gram358_checked : box27031_10_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram357_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram358_run (by decide +kernel)

private def box27031_10_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram357_right.bind (run row27031Orientation.signs 6 0x904191747130734073a04270))).map Grid.toRows)
private def box27031_10_gram359_run0 : Option (Grid 12) := box27031_10_gram359_run0Rows.map Grid.ofRows
private theorem box27031_10_gram359_run0_eq : (box27031_10_gram357_right.bind (run row27031Orientation.signs 6 0x904191747130734073a04270)) = box27031_10_gram359_run0 := by decide +kernel

private theorem box27031_10_gram359_run : box27031_10_gram357_right.bind (run row27031Orientation.signs 6 0x904191747130734073a04270) = box27031_10_gram359_run0 :=
  box27031_10_gram359_run0_eq

private def box27031_10_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram359_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram359_left : Option (Grid 12) := box27031_10_gram359_leftRows.map Grid.ofRows
private theorem box27031_10_gram359_left_eq : splitChild? row27031Orientation.signs box27031_10_gram359_run0 0 0 0 10 (3154086214723) false = box27031_10_gram359_left := by decide +kernel

private def box27031_10_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram359_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram359_right : Option (Grid 12) := box27031_10_gram359_rightRows.map Grid.ofRows
private theorem box27031_10_gram359_right_eq : splitChild? row27031Orientation.signs box27031_10_gram359_run0 0 0 0 10 (3154086214723) true = box27031_10_gram359_right := by decide +kernel

private def box27031_10_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram359_left.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_10_gram360_run0 : Option (Grid 12) := box27031_10_gram360_run0Rows.map Grid.ofRows
private theorem box27031_10_gram360_run0_eq : (box27031_10_gram359_left.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_10_gram360_run0 := by decide +kernel

private theorem box27031_10_gram360_run : box27031_10_gram359_left.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_10_gram360_run0 :=
  box27031_10_gram360_run0_eq

private def box27031_10_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram360_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram360_left : Option (Grid 12) := box27031_10_gram360_leftRows.map Grid.ofRows
private theorem box27031_10_gram360_left_eq : splitChild? row27031Orientation.signs box27031_10_gram360_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram360_left := by decide +kernel

private def box27031_10_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram360_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram360_right : Option (Grid 12) := box27031_10_gram360_rightRows.map Grid.ofRows
private theorem box27031_10_gram360_right_eq : splitChild? row27031Orientation.signs box27031_10_gram360_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram360_right := by decide +kernel

private def box27031_10_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram360_left.bind (run row27031Orientation.signs 12 0x429792a4a97492a3934142a032a0a340a497a97491747140))).map Grid.toRows)
private def box27031_10_gram361_run0 : Option (Grid 12) := box27031_10_gram361_run0Rows.map Grid.ofRows
private theorem box27031_10_gram361_run0_eq : (box27031_10_gram360_left.bind (run row27031Orientation.signs 12 0x429792a4a97492a3934142a032a0a340a497a97491747140)) = box27031_10_gram361_run0 := by decide +kernel

private theorem box27031_10_gram361_run : box27031_10_gram360_left.bind (run row27031Orientation.signs 12 0x429792a4a97492a3934142a032a0a340a497a97491747140) = box27031_10_gram361_run0 :=
  box27031_10_gram361_run0_eq

def box27031_10_gram361 : Tree 12 := .close 12 0x429792a4a97492a3934142a032a0a340a497a97491747140
private theorem box27031_10_gram361_checked : box27031_10_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram360_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram361_run (by decide +kernel)

private def box27031_10_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram360_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_10_gram362_run0 : Option (Grid 12) := box27031_10_gram362_run0Rows.map Grid.ofRows
private theorem box27031_10_gram362_run0_eq : (box27031_10_gram360_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_10_gram362_run0 := by decide +kernel

private theorem box27031_10_gram362_run : box27031_10_gram360_right.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_10_gram362_run0 :=
  box27031_10_gram362_run0_eq

def box27031_10_gram362 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_10_gram362_checked : box27031_10_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram360_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram362_run (by decide +kernel)

def box27031_10_gram360 : Tree 12 := .split 2 0xa470a270 4 7 (-184920933208459) box27031_10_gram361 box27031_10_gram362
private theorem box27031_10_gram360_checked : box27031_10_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram359_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram360_run box27031_10_gram360_left_eq box27031_10_gram360_right_eq box27031_10_gram361_checked box27031_10_gram362_checked

private def box27031_10_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram359_right.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_10_gram363_run0 : Option (Grid 12) := box27031_10_gram363_run0Rows.map Grid.ofRows
private theorem box27031_10_gram363_run0_eq : (box27031_10_gram359_right.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_10_gram363_run0 := by decide +kernel

private theorem box27031_10_gram363_run : box27031_10_gram359_right.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_10_gram363_run0 :=
  box27031_10_gram363_run0_eq

private def box27031_10_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram363_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram363_left : Option (Grid 12) := box27031_10_gram363_leftRows.map Grid.ofRows
private theorem box27031_10_gram363_left_eq : splitChild? row27031Orientation.signs box27031_10_gram363_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram363_left := by decide +kernel

private def box27031_10_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram363_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram363_right : Option (Grid 12) := box27031_10_gram363_rightRows.map Grid.ofRows
private theorem box27031_10_gram363_right_eq : splitChild? row27031Orientation.signs box27031_10_gram363_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram363_right := by decide +kernel

private def box27031_10_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram363_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_10_gram364_run0 : Option (Grid 12) := box27031_10_gram364_run0Rows.map Grid.ofRows
private theorem box27031_10_gram364_run0_eq : (box27031_10_gram363_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_10_gram364_run0 := by decide +kernel

private theorem box27031_10_gram364_run : box27031_10_gram363_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_10_gram364_run0 :=
  box27031_10_gram364_run0_eq

def box27031_10_gram364 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_10_gram364_checked : box27031_10_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram363_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram364_run (by decide +kernel)

private def box27031_10_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram363_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_10_gram365_run0 : Option (Grid 12) := box27031_10_gram365_run0Rows.map Grid.ofRows
private theorem box27031_10_gram365_run0_eq : (box27031_10_gram363_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_10_gram365_run0 := by decide +kernel

private theorem box27031_10_gram365_run : box27031_10_gram363_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_10_gram365_run0 :=
  box27031_10_gram365_run0_eq

def box27031_10_gram365 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_10_gram365_checked : box27031_10_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram363_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram365_run (by decide +kernel)

def box27031_10_gram363 : Tree 12 := .split 2 0xa270a430 4 7 (-184920933208459) box27031_10_gram364 box27031_10_gram365
private theorem box27031_10_gram363_checked : box27031_10_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram359_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram363_run box27031_10_gram363_left_eq box27031_10_gram363_right_eq box27031_10_gram364_checked box27031_10_gram365_checked

def box27031_10_gram359 : Tree 12 := .split 6 0x904191747130734073a04270 0 10 (3154086214723) box27031_10_gram360 box27031_10_gram363
private theorem box27031_10_gram359_checked : box27031_10_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram359_run box27031_10_gram359_left_eq box27031_10_gram359_right_eq box27031_10_gram360_checked box27031_10_gram363_checked

def box27031_10_gram357 : Tree 12 := .split 1 0xa497 0 7 (57518962745905) box27031_10_gram358 box27031_10_gram359
private theorem box27031_10_gram357_checked : box27031_10_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram356_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram357_run box27031_10_gram357_left_eq box27031_10_gram357_right_eq box27031_10_gram358_checked box27031_10_gram359_checked

private def box27031_10_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram356_right.bind (run row27031Orientation.signs 1 0x73a0))).map Grid.toRows)
private def box27031_10_gram366_run0 : Option (Grid 12) := box27031_10_gram366_run0Rows.map Grid.ofRows
private theorem box27031_10_gram366_run0_eq : (box27031_10_gram356_right.bind (run row27031Orientation.signs 1 0x73a0)) = box27031_10_gram366_run0 := by decide +kernel

private theorem box27031_10_gram366_run : box27031_10_gram356_right.bind (run row27031Orientation.signs 1 0x73a0) = box27031_10_gram366_run0 :=
  box27031_10_gram366_run0_eq

private def box27031_10_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram366_run0 0 0 0 7 (57518962745905) false).map Grid.toRows)
private def box27031_10_gram366_left : Option (Grid 12) := box27031_10_gram366_leftRows.map Grid.ofRows
private theorem box27031_10_gram366_left_eq : splitChild? row27031Orientation.signs box27031_10_gram366_run0 0 0 0 7 (57518962745905) false = box27031_10_gram366_left := by decide +kernel

private def box27031_10_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram366_run0 0 0 0 7 (57518962745905) true).map Grid.toRows)
private def box27031_10_gram366_right : Option (Grid 12) := box27031_10_gram366_rightRows.map Grid.ofRows
private theorem box27031_10_gram366_right_eq : splitChild? row27031Orientation.signs box27031_10_gram366_run0 0 0 0 7 (57518962745905) true = box27031_10_gram366_right := by decide +kernel

private def box27031_10_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram366_left.bind (run row27031Orientation.signs 16 0x90749043934174a074a991a790a7a4979174a940a1407140713090a7a974a470))).map Grid.toRows)
private def box27031_10_gram367_run0 : Option (Grid 12) := box27031_10_gram367_run0Rows.map Grid.ofRows
private theorem box27031_10_gram367_run0_eq : (box27031_10_gram366_left.bind (run row27031Orientation.signs 16 0x90749043934174a074a991a790a7a4979174a940a1407140713090a7a974a470)) = box27031_10_gram367_run0 := by decide +kernel

private theorem box27031_10_gram367_run : box27031_10_gram366_left.bind (run row27031Orientation.signs 16 0x90749043934174a074a991a790a7a4979174a940a1407140713090a7a974a470) = box27031_10_gram367_run0 :=
  box27031_10_gram367_run0_eq

def box27031_10_gram367 : Tree 12 := .close 16 0x90749043934174a074a991a790a7a4979174a940a1407140713090a7a974a470
private theorem box27031_10_gram367_checked : box27031_10_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram366_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram367_run (by decide +kernel)

private def box27031_10_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram366_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0))).map Grid.toRows)
private def box27031_10_gram368_run0 : Option (Grid 12) := box27031_10_gram368_run0Rows.map Grid.ofRows
private theorem box27031_10_gram368_run0_eq : (box27031_10_gram366_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0)) = box27031_10_gram368_run0 := by decide +kernel

private theorem box27031_10_gram368_run : box27031_10_gram366_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0) = box27031_10_gram368_run0 :=
  box27031_10_gram368_run0_eq

private def box27031_10_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram368_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram368_left : Option (Grid 12) := box27031_10_gram368_leftRows.map Grid.ofRows
private theorem box27031_10_gram368_left_eq : splitChild? row27031Orientation.signs box27031_10_gram368_run0 0 0 0 10 (3154086214723) false = box27031_10_gram368_left := by decide +kernel

private def box27031_10_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram368_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram368_right : Option (Grid 12) := box27031_10_gram368_rightRows.map Grid.ofRows
private theorem box27031_10_gram368_right_eq : splitChild? row27031Orientation.signs box27031_10_gram368_run0 0 0 0 10 (3154086214723) true = box27031_10_gram368_right := by decide +kernel

private def box27031_10_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram368_left.bind (run row27031Orientation.signs 16 0x947292a1a971a9407140214074204297907292a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_10_gram369_run0 : Option (Grid 12) := box27031_10_gram369_run0Rows.map Grid.ofRows
private theorem box27031_10_gram369_run0_eq : (box27031_10_gram368_left.bind (run row27031Orientation.signs 16 0x947292a1a971a9407140214074204297907292a1a97121a0a14042a0a470a270)) = box27031_10_gram369_run0 := by decide +kernel

private theorem box27031_10_gram369_run : box27031_10_gram368_left.bind (run row27031Orientation.signs 16 0x947292a1a971a9407140214074204297907292a1a97121a0a14042a0a470a270) = box27031_10_gram369_run0 :=
  box27031_10_gram369_run0_eq

def box27031_10_gram369 : Tree 12 := .close 16 0x947292a1a971a9407140214074204297907292a1a97121a0a14042a0a470a270
private theorem box27031_10_gram369_checked : box27031_10_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram368_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram369_run (by decide +kernel)

private def box27031_10_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram368_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram370_run0 : Option (Grid 12) := box27031_10_gram370_run0Rows.map Grid.ofRows
private theorem box27031_10_gram370_run0_eq : (box27031_10_gram368_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram370_run0 := by decide +kernel

private theorem box27031_10_gram370_run : box27031_10_gram368_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram370_run0 :=
  box27031_10_gram370_run0_eq

private def box27031_10_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram370_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram370_left : Option (Grid 12) := box27031_10_gram370_leftRows.map Grid.ofRows
private theorem box27031_10_gram370_left_eq : splitChild? row27031Orientation.signs box27031_10_gram370_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram370_left := by decide +kernel

private def box27031_10_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram370_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram370_right : Option (Grid 12) := box27031_10_gram370_rightRows.map Grid.ofRows
private theorem box27031_10_gram370_right_eq : splitChild? row27031Orientation.signs box27031_10_gram370_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram370_right := by decide +kernel

private def box27031_10_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram370_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_10_gram371_run0 : Option (Grid 12) := box27031_10_gram371_run0Rows.map Grid.ofRows
private theorem box27031_10_gram371_run0_eq : (box27031_10_gram370_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_10_gram371_run0 := by decide +kernel

private theorem box27031_10_gram371_run : box27031_10_gram370_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_10_gram371_run0 :=
  box27031_10_gram371_run0_eq

def box27031_10_gram371 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_10_gram371_checked : box27031_10_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram370_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram371_run (by decide +kernel)

private def box27031_10_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram370_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_10_gram372_run0 : Option (Grid 12) := box27031_10_gram372_run0Rows.map Grid.ofRows
private theorem box27031_10_gram372_run0_eq : (box27031_10_gram370_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_10_gram372_run0 := by decide +kernel

private theorem box27031_10_gram372_run : box27031_10_gram370_right.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_10_gram372_run0 :=
  box27031_10_gram372_run0_eq

def box27031_10_gram372 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_10_gram372_checked : box27031_10_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram370_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram372_run (by decide +kernel)

def box27031_10_gram370 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram371 box27031_10_gram372
private theorem box27031_10_gram370_checked : box27031_10_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram368_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram370_run box27031_10_gram370_left_eq box27031_10_gram370_right_eq box27031_10_gram371_checked box27031_10_gram372_checked

def box27031_10_gram368 : Tree 12 := .split 5 0x904191747140713073a0 0 10 (3154086214723) box27031_10_gram369 box27031_10_gram370
private theorem box27031_10_gram368_checked : box27031_10_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram366_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram368_run box27031_10_gram368_left_eq box27031_10_gram368_right_eq box27031_10_gram369_checked box27031_10_gram370_checked

def box27031_10_gram366 : Tree 12 := .split 1 0x73a0 0 7 (57518962745905) box27031_10_gram367 box27031_10_gram368
private theorem box27031_10_gram366_checked : box27031_10_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram356_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram366_run box27031_10_gram366_left_eq box27031_10_gram366_right_eq box27031_10_gram367_checked box27031_10_gram368_checked

def box27031_10_gram356 : Tree 12 := .split 1 0xa430 4 7 (-161990188302143) box27031_10_gram357 box27031_10_gram366
private theorem box27031_10_gram356_checked : box27031_10_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram355_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram356_run box27031_10_gram356_left_eq box27031_10_gram356_right_eq box27031_10_gram357_checked box27031_10_gram366_checked

private def box27031_10_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram355_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430))).map Grid.toRows)
private def box27031_10_gram373_run0 : Option (Grid 12) := box27031_10_gram373_run0Rows.map Grid.ofRows
private theorem box27031_10_gram373_run0_eq : (box27031_10_gram355_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430)) = box27031_10_gram373_run0 := by decide +kernel

private theorem box27031_10_gram373_run : box27031_10_gram355_right.bind (run row27031Orientation.signs 5 0xa120213073a032a0a430) = box27031_10_gram373_run0 :=
  box27031_10_gram373_run0_eq

private def box27031_10_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram373_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram373_left : Option (Grid 12) := box27031_10_gram373_leftRows.map Grid.ofRows
private theorem box27031_10_gram373_left_eq : splitChild? row27031Orientation.signs box27031_10_gram373_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram373_left := by decide +kernel

private def box27031_10_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram373_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram373_right : Option (Grid 12) := box27031_10_gram373_rightRows.map Grid.ofRows
private theorem box27031_10_gram373_right_eq : splitChild? row27031Orientation.signs box27031_10_gram373_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram373_right := by decide +kernel

private def box27031_10_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram373_left.bind (run row27031Orientation.signs 3 0x54a1a140a497))).map Grid.toRows)
private def box27031_10_gram374_run0 : Option (Grid 12) := box27031_10_gram374_run0Rows.map Grid.ofRows
private theorem box27031_10_gram374_run0_eq : (box27031_10_gram373_left.bind (run row27031Orientation.signs 3 0x54a1a140a497)) = box27031_10_gram374_run0 := by decide +kernel

private theorem box27031_10_gram374_run : box27031_10_gram373_left.bind (run row27031Orientation.signs 3 0x54a1a140a497) = box27031_10_gram374_run0 :=
  box27031_10_gram374_run0_eq

private def box27031_10_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram374_run0 0 0 0 7 (57518962745905) false).map Grid.toRows)
private def box27031_10_gram374_left : Option (Grid 12) := box27031_10_gram374_leftRows.map Grid.ofRows
private theorem box27031_10_gram374_left_eq : splitChild? row27031Orientation.signs box27031_10_gram374_run0 0 0 0 7 (57518962745905) false = box27031_10_gram374_left := by decide +kernel

private def box27031_10_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram374_run0 0 0 0 7 (57518962745905) true).map Grid.toRows)
private def box27031_10_gram374_right : Option (Grid 12) := box27031_10_gram374_rightRows.map Grid.ofRows
private theorem box27031_10_gram374_right_eq : splitChild? row27031Orientation.signs box27031_10_gram374_run0 0 0 0 7 (57518962745905) true = box27031_10_gram374_right := by decide +kernel

private def box27031_10_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram374_left.bind (run row27031Orientation.signs 10 0x50a4541050a49041541050a49174907271407130))).map Grid.toRows)
private def box27031_10_gram375_run0 : Option (Grid 12) := box27031_10_gram375_run0Rows.map Grid.ofRows
private theorem box27031_10_gram375_run0_eq : (box27031_10_gram374_left.bind (run row27031Orientation.signs 10 0x50a4541050a49041541050a49174907271407130)) = box27031_10_gram375_run0 := by decide +kernel

private theorem box27031_10_gram375_run : box27031_10_gram374_left.bind (run row27031Orientation.signs 10 0x50a4541050a49041541050a49174907271407130) = box27031_10_gram375_run0 :=
  box27031_10_gram375_run0_eq

private def box27031_10_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram375_run0 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram375_left : Option (Grid 12) := box27031_10_gram375_leftRows.map Grid.ofRows
private theorem box27031_10_gram375_left_eq : splitChild? row27031Orientation.signs box27031_10_gram375_run0 0 0 0 10 (50044256065723) false = box27031_10_gram375_left := by decide +kernel

private def box27031_10_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram375_run0 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram375_right : Option (Grid 12) := box27031_10_gram375_rightRows.map Grid.ofRows
private theorem box27031_10_gram375_right_eq : splitChild? row27031Orientation.signs box27031_10_gram375_run0 0 0 0 10 (50044256065723) true = box27031_10_gram375_right := by decide +kernel

private def box27031_10_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram375_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram376_run0 : Option (Grid 12) := box27031_10_gram376_run0Rows.map Grid.ofRows
private theorem box27031_10_gram376_run0_eq : (box27031_10_gram375_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram376_run0 := by decide +kernel

private theorem box27031_10_gram376_run : box27031_10_gram375_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram376_run0 :=
  box27031_10_gram376_run0_eq

private def box27031_10_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram376_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram376_left : Option (Grid 12) := box27031_10_gram376_leftRows.map Grid.ofRows
private theorem box27031_10_gram376_left_eq : splitChild? row27031Orientation.signs box27031_10_gram376_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram376_left := by decide +kernel

private def box27031_10_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram376_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram376_right : Option (Grid 12) := box27031_10_gram376_rightRows.map Grid.ofRows
private theorem box27031_10_gram376_right_eq : splitChild? row27031Orientation.signs box27031_10_gram376_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram376_right := by decide +kernel

private def box27031_10_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram376_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974))).map Grid.toRows)
private def box27031_10_gram377_run0 : Option (Grid 12) := box27031_10_gram377_run0Rows.map Grid.ofRows
private theorem box27031_10_gram377_run0_eq : (box27031_10_gram376_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974)) = box27031_10_gram377_run0 := by decide +kernel

private theorem box27031_10_gram377_run : box27031_10_gram376_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974) = box27031_10_gram377_run0 :=
  box27031_10_gram377_run0_eq

def box27031_10_gram377 : Tree 12 := .close 4 0xa970a94090a4a974
private theorem box27031_10_gram377_checked : box27031_10_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram376_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram377_run (by decide +kernel)

private def box27031_10_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram376_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470))).map Grid.toRows)
private def box27031_10_gram378_run0 : Option (Grid 12) := box27031_10_gram378_run0Rows.map Grid.ofRows
private theorem box27031_10_gram378_run0_eq : (box27031_10_gram376_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470)) = box27031_10_gram378_run0 := by decide +kernel

private theorem box27031_10_gram378_run : box27031_10_gram376_right.bind (run row27031Orientation.signs 4 0x974090a4a974a470) = box27031_10_gram378_run0 :=
  box27031_10_gram378_run0_eq

def box27031_10_gram378 : Tree 12 := .close 4 0x974090a4a974a470
private theorem box27031_10_gram378_checked : box27031_10_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram376_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram378_run (by decide +kernel)

def box27031_10_gram376 : Tree 12 := .split 1 0xa430 4 7 (-184920933208459) box27031_10_gram377 box27031_10_gram378
private theorem box27031_10_gram376_checked : box27031_10_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram375_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram376_run box27031_10_gram376_left_eq box27031_10_gram376_right_eq box27031_10_gram377_checked box27031_10_gram378_checked

private def box27031_10_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram375_right.bind (run row27031Orientation.signs 5 0x40a550a454a0a450a430))).map Grid.toRows)
private def box27031_10_gram379_run0 : Option (Grid 12) := box27031_10_gram379_run0Rows.map Grid.ofRows
private theorem box27031_10_gram379_run0_eq : (box27031_10_gram375_right.bind (run row27031Orientation.signs 5 0x40a550a454a0a450a430)) = box27031_10_gram379_run0 := by decide +kernel

private theorem box27031_10_gram379_run : box27031_10_gram375_right.bind (run row27031Orientation.signs 5 0x40a550a454a0a450a430) = box27031_10_gram379_run0 :=
  box27031_10_gram379_run0_eq

def box27031_10_gram379 : Tree 12 := .close 5 0x40a550a454a0a450a430
private theorem box27031_10_gram379_checked : box27031_10_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram375_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram379_run (by decide +kernel)

def box27031_10_gram375 : Tree 12 := .split 10 0x50a4541050a49041541050a49174907271407130 0 10 (50044256065723) box27031_10_gram376 box27031_10_gram379
private theorem box27031_10_gram375_checked : box27031_10_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram374_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram375_run box27031_10_gram375_left_eq box27031_10_gram375_right_eq box27031_10_gram376_checked box27031_10_gram379_checked

private def box27031_10_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram374_right.bind (run row27031Orientation.signs 9 0x50a4541050a45410904150a49174713073a0))).map Grid.toRows)
private def box27031_10_gram380_run0 : Option (Grid 12) := box27031_10_gram380_run0Rows.map Grid.ofRows
private theorem box27031_10_gram380_run0_eq : (box27031_10_gram374_right.bind (run row27031Orientation.signs 9 0x50a4541050a45410904150a49174713073a0)) = box27031_10_gram380_run0 := by decide +kernel

private theorem box27031_10_gram380_run : box27031_10_gram374_right.bind (run row27031Orientation.signs 9 0x50a4541050a45410904150a49174713073a0) = box27031_10_gram380_run0 :=
  box27031_10_gram380_run0_eq

private def box27031_10_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram380_run0 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram380_left : Option (Grid 12) := box27031_10_gram380_leftRows.map Grid.ofRows
private theorem box27031_10_gram380_left_eq : splitChild? row27031Orientation.signs box27031_10_gram380_run0 0 0 0 10 (50044256065723) false = box27031_10_gram380_left := by decide +kernel

private def box27031_10_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram380_run0 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram380_right : Option (Grid 12) := box27031_10_gram380_rightRows.map Grid.ofRows
private theorem box27031_10_gram380_right_eq : splitChild? row27031Orientation.signs box27031_10_gram380_run0 0 0 0 10 (50044256065723) true = box27031_10_gram380_right := by decide +kernel

private def box27031_10_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram380_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram381_run0 : Option (Grid 12) := box27031_10_gram381_run0Rows.map Grid.ofRows
private theorem box27031_10_gram381_run0_eq : (box27031_10_gram380_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram381_run0 := by decide +kernel

private theorem box27031_10_gram381_run : box27031_10_gram380_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram381_run0 :=
  box27031_10_gram381_run0_eq

private def box27031_10_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram381_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram381_left : Option (Grid 12) := box27031_10_gram381_leftRows.map Grid.ofRows
private theorem box27031_10_gram381_left_eq : splitChild? row27031Orientation.signs box27031_10_gram381_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram381_left := by decide +kernel

private def box27031_10_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram381_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram381_right : Option (Grid 12) := box27031_10_gram381_rightRows.map Grid.ofRows
private theorem box27031_10_gram381_right_eq : splitChild? row27031Orientation.signs box27031_10_gram381_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram381_right := by decide +kernel

private def box27031_10_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram381_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470))).map Grid.toRows)
private def box27031_10_gram382_run0 : Option (Grid 12) := box27031_10_gram382_run0Rows.map Grid.ofRows
private theorem box27031_10_gram382_run0_eq : (box27031_10_gram381_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470)) = box27031_10_gram382_run0 := by decide +kernel

private theorem box27031_10_gram382_run : box27031_10_gram381_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470) = box27031_10_gram382_run0 :=
  box27031_10_gram382_run0_eq

def box27031_10_gram382 : Tree 12 := .close 5 0x907292a790a4a974a470
private theorem box27031_10_gram382_checked : box27031_10_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram381_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram382_run (by decide +kernel)

private def box27031_10_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram381_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_10_gram383_run0 : Option (Grid 12) := box27031_10_gram383_run0Rows.map Grid.ofRows
private theorem box27031_10_gram383_run0_eq : (box27031_10_gram381_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_10_gram383_run0 := by decide +kernel

private theorem box27031_10_gram383_run : box27031_10_gram381_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_10_gram383_run0 :=
  box27031_10_gram383_run0_eq

def box27031_10_gram383 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_10_gram383_checked : box27031_10_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram381_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram383_run (by decide +kernel)

def box27031_10_gram381 : Tree 12 := .split 1 0xa270 4 7 (-184920933208459) box27031_10_gram382 box27031_10_gram383
private theorem box27031_10_gram381_checked : box27031_10_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram380_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram381_run box27031_10_gram381_left_eq box27031_10_gram381_right_eq box27031_10_gram382_checked box27031_10_gram383_checked

private def box27031_10_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram380_right.bind (run row27031Orientation.signs 5 0x40a550a454a0a450a430))).map Grid.toRows)
private def box27031_10_gram384_run0 : Option (Grid 12) := box27031_10_gram384_run0Rows.map Grid.ofRows
private theorem box27031_10_gram384_run0_eq : (box27031_10_gram380_right.bind (run row27031Orientation.signs 5 0x40a550a454a0a450a430)) = box27031_10_gram384_run0 := by decide +kernel

private theorem box27031_10_gram384_run : box27031_10_gram380_right.bind (run row27031Orientation.signs 5 0x40a550a454a0a450a430) = box27031_10_gram384_run0 :=
  box27031_10_gram384_run0_eq

def box27031_10_gram384 : Tree 12 := .close 5 0x40a550a454a0a450a430
private theorem box27031_10_gram384_checked : box27031_10_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram380_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram384_run (by decide +kernel)

def box27031_10_gram380 : Tree 12 := .split 9 0x50a4541050a45410904150a49174713073a0 0 10 (50044256065723) box27031_10_gram381 box27031_10_gram384
private theorem box27031_10_gram380_checked : box27031_10_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram374_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram380_run box27031_10_gram380_left_eq box27031_10_gram380_right_eq box27031_10_gram381_checked box27031_10_gram384_checked

def box27031_10_gram374 : Tree 12 := .split 3 0x54a1a140a497 0 7 (57518962745905) box27031_10_gram375 box27031_10_gram380
private theorem box27031_10_gram374_checked : box27031_10_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram373_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram374_run box27031_10_gram374_left_eq box27031_10_gram374_right_eq box27031_10_gram375_checked box27031_10_gram380_checked

private theorem box27031_10_gram385_run : box27031_10_gram373_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram373_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram373_right

private def box27031_10_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram373_right 0 0 0 7 (57518962745905) false).map Grid.toRows)
private def box27031_10_gram385_left : Option (Grid 12) := box27031_10_gram385_leftRows.map Grid.ofRows
private theorem box27031_10_gram385_left_eq : splitChild? row27031Orientation.signs box27031_10_gram373_right 0 0 0 7 (57518962745905) false = box27031_10_gram385_left := by decide +kernel

private def box27031_10_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram373_right 0 0 0 7 (57518962745905) true).map Grid.toRows)
private def box27031_10_gram385_right : Option (Grid 12) := box27031_10_gram385_rightRows.map Grid.ofRows
private theorem box27031_10_gram385_right_eq : splitChild? row27031Orientation.signs box27031_10_gram373_right 0 0 0 7 (57518962745905) true = box27031_10_gram385_right := by decide +kernel

private def box27031_10_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram385_left.bind (run row27031Orientation.signs 14 0x423132102130321021303210917450739072a4703270734071407130))).map Grid.toRows)
private def box27031_10_gram386_run0 : Option (Grid 12) := box27031_10_gram386_run0Rows.map Grid.ofRows
private theorem box27031_10_gram386_run0_eq : (box27031_10_gram385_left.bind (run row27031Orientation.signs 14 0x423132102130321021303210917450739072a4703270734071407130)) = box27031_10_gram386_run0 := by decide +kernel

private theorem box27031_10_gram386_run : box27031_10_gram385_left.bind (run row27031Orientation.signs 14 0x423132102130321021303210917450739072a4703270734071407130) = box27031_10_gram386_run0 :=
  box27031_10_gram386_run0_eq

private def box27031_10_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram386_run0 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram386_left : Option (Grid 12) := box27031_10_gram386_leftRows.map Grid.ofRows
private theorem box27031_10_gram386_left_eq : splitChild? row27031Orientation.signs box27031_10_gram386_run0 0 0 0 10 (50044256065723) false = box27031_10_gram386_left := by decide +kernel

private def box27031_10_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram386_run0 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram386_right : Option (Grid 12) := box27031_10_gram386_rightRows.map Grid.ofRows
private theorem box27031_10_gram386_right_eq : splitChild? row27031Orientation.signs box27031_10_gram386_run0 0 0 0 10 (50044256065723) true = box27031_10_gram386_right := by decide +kernel

private def box27031_10_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram386_left.bind (run row27031Orientation.signs 32 0x429792a3324142317490a970a2402140429790a49231a970935490439541541095a750a4935495417540541095a750a47540541050a4541050a49341541091a450a454a1a140a974a470a270a340))).map Grid.toRows)
private def box27031_10_gram387_run0 : Option (Grid 12) := box27031_10_gram387_run0Rows.map Grid.ofRows
private theorem box27031_10_gram387_run0_eq : (box27031_10_gram386_left.bind (run row27031Orientation.signs 32 0x429792a3324142317490a970a2402140429790a49231a970935490439541541095a750a4935495417540541095a750a47540541050a4541050a49341541091a450a454a1a140a974a470a270a340)) = box27031_10_gram387_run0 := by decide +kernel

private def box27031_10_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram387_run0.bind (run row27031Orientation.signs 7 0x429792a3324142317490a970a240))).map Grid.toRows)
private def box27031_10_gram387_run32 : Option (Grid 12) := box27031_10_gram387_run32Rows.map Grid.ofRows
private theorem box27031_10_gram387_run32_eq : (box27031_10_gram387_run0.bind (run row27031Orientation.signs 7 0x429792a3324142317490a970a240)) = box27031_10_gram387_run32 := by decide +kernel

private theorem box27031_10_gram387_run : box27031_10_gram386_left.bind (run row27031Orientation.signs 39 0x429792a3324142317490a970a2402140429790a49231a970935490439541541095a750a4935495417540541095a750a47540541050a4541050a49341541091a450a454a1a140a974a470a270a340) = box27031_10_gram387_run32 :=
  run_from_eq row27031Orientation.signs 32 7 0x429792a3324142317490a970a2402140429790a49231a970935490439541541095a750a4935495417540541095a750a47540541050a4541050a49341541091a450a454a1a140a974a470a270a340 box27031_10_gram387_run0_eq (box27031_10_gram387_run32_eq)

def box27031_10_gram387 : Tree 12 := .close 39 0x429792a3324142317490a970a2402140429790a49231a970935490439541541095a750a4935495417540541095a750a47540541050a4541050a49341541091a450a454a1a140a974a470a270a340
private theorem box27031_10_gram387_checked : box27031_10_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram386_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram387_run (by decide +kernel)

private def box27031_10_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram386_right.bind (run row27031Orientation.signs 8 0xa051504154a050a454a1a45154a0a140))).map Grid.toRows)
private def box27031_10_gram388_run0 : Option (Grid 12) := box27031_10_gram388_run0Rows.map Grid.ofRows
private theorem box27031_10_gram388_run0_eq : (box27031_10_gram386_right.bind (run row27031Orientation.signs 8 0xa051504154a050a454a1a45154a0a140)) = box27031_10_gram388_run0 := by decide +kernel

private theorem box27031_10_gram388_run : box27031_10_gram386_right.bind (run row27031Orientation.signs 8 0xa051504154a050a454a1a45154a0a140) = box27031_10_gram388_run0 :=
  box27031_10_gram388_run0_eq

def box27031_10_gram388 : Tree 12 := .close 8 0xa051504154a050a454a1a45154a0a140
private theorem box27031_10_gram388_checked : box27031_10_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram386_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram388_run (by decide +kernel)

def box27031_10_gram386 : Tree 12 := .split 14 0x423132102130321021303210917450739072a4703270734071407130 0 10 (50044256065723) box27031_10_gram387 box27031_10_gram388
private theorem box27031_10_gram386_checked : box27031_10_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram385_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram386_run box27031_10_gram386_left_eq box27031_10_gram386_right_eq box27031_10_gram387_checked box27031_10_gram388_checked

private def box27031_10_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram385_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_10_gram389_run0 : Option (Grid 12) := box27031_10_gram389_run0Rows.map Grid.ofRows
private theorem box27031_10_gram389_run0_eq : (box27031_10_gram385_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_10_gram389_run0 := by decide +kernel

private theorem box27031_10_gram389_run : box27031_10_gram385_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_10_gram389_run0 :=
  box27031_10_gram389_run0_eq

private def box27031_10_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram389_run0 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram389_left : Option (Grid 12) := box27031_10_gram389_leftRows.map Grid.ofRows
private theorem box27031_10_gram389_left_eq : splitChild? row27031Orientation.signs box27031_10_gram389_run0 0 0 0 10 (50044256065723) false = box27031_10_gram389_left := by decide +kernel

private def box27031_10_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram389_run0 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram389_right : Option (Grid 12) := box27031_10_gram389_rightRows.map Grid.ofRows
private theorem box27031_10_gram389_right_eq : splitChild? row27031Orientation.signs box27031_10_gram389_run0 0 0 0 10 (50044256065723) true = box27031_10_gram389_right := by decide +kernel

private def box27031_10_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram389_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram390_run0 : Option (Grid 12) := box27031_10_gram390_run0Rows.map Grid.ofRows
private theorem box27031_10_gram390_run0_eq : (box27031_10_gram389_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram390_run0 := by decide +kernel

private theorem box27031_10_gram390_run : box27031_10_gram389_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram390_run0 :=
  box27031_10_gram390_run0_eq

private def box27031_10_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram390_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram390_left : Option (Grid 12) := box27031_10_gram390_leftRows.map Grid.ofRows
private theorem box27031_10_gram390_left_eq : splitChild? row27031Orientation.signs box27031_10_gram390_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram390_left := by decide +kernel

private def box27031_10_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram390_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram390_right : Option (Grid 12) := box27031_10_gram390_rightRows.map Grid.ofRows
private theorem box27031_10_gram390_right_eq : splitChild? row27031Orientation.signs box27031_10_gram390_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram390_right := by decide +kernel

private def box27031_10_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram390_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_10_gram391_run0 : Option (Grid 12) := box27031_10_gram391_run0Rows.map Grid.ofRows
private theorem box27031_10_gram391_run0_eq : (box27031_10_gram390_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_10_gram391_run0 := by decide +kernel

private theorem box27031_10_gram391_run : box27031_10_gram390_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_10_gram391_run0 :=
  box27031_10_gram391_run0_eq

def box27031_10_gram391 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_10_gram391_checked : box27031_10_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram390_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram391_run (by decide +kernel)

private def box27031_10_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_10_gram392_run0 : Option (Grid 12) := box27031_10_gram392_run0Rows.map Grid.ofRows
private theorem box27031_10_gram392_run0_eq : (box27031_10_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_10_gram392_run0 := by decide +kernel

private theorem box27031_10_gram392_run : box27031_10_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_10_gram392_run0 :=
  box27031_10_gram392_run0_eq

def box27031_10_gram392 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_10_gram392_checked : box27031_10_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram390_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram392_run (by decide +kernel)

def box27031_10_gram390 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram391 box27031_10_gram392
private theorem box27031_10_gram390_checked : box27031_10_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram389_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram390_run box27031_10_gram390_left_eq box27031_10_gram390_right_eq box27031_10_gram391_checked box27031_10_gram392_checked

private def box27031_10_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram389_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram393_run0 : Option (Grid 12) := box27031_10_gram393_run0Rows.map Grid.ofRows
private theorem box27031_10_gram393_run0_eq : (box27031_10_gram389_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram393_run0 := by decide +kernel

private theorem box27031_10_gram393_run : box27031_10_gram389_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram393_run0 :=
  box27031_10_gram393_run0_eq

private def box27031_10_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram393_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram393_left : Option (Grid 12) := box27031_10_gram393_leftRows.map Grid.ofRows
private theorem box27031_10_gram393_left_eq : splitChild? row27031Orientation.signs box27031_10_gram393_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram393_left := by decide +kernel

private def box27031_10_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram393_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram393_right : Option (Grid 12) := box27031_10_gram393_rightRows.map Grid.ofRows
private theorem box27031_10_gram393_right_eq : splitChild? row27031Orientation.signs box27031_10_gram393_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram393_right := by decide +kernel

private def box27031_10_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram393_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_10_gram394_run0 : Option (Grid 12) := box27031_10_gram394_run0Rows.map Grid.ofRows
private theorem box27031_10_gram394_run0_eq : (box27031_10_gram393_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_10_gram394_run0 := by decide +kernel

private theorem box27031_10_gram394_run : box27031_10_gram393_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_10_gram394_run0 :=
  box27031_10_gram394_run0_eq

def box27031_10_gram394 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_10_gram394_checked : box27031_10_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram393_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram394_run (by decide +kernel)

private def box27031_10_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram393_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_10_gram395_run0 : Option (Grid 12) := box27031_10_gram395_run0Rows.map Grid.ofRows
private theorem box27031_10_gram395_run0_eq : (box27031_10_gram393_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_10_gram395_run0 := by decide +kernel

private theorem box27031_10_gram395_run : box27031_10_gram393_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_10_gram395_run0 :=
  box27031_10_gram395_run0_eq

def box27031_10_gram395 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_10_gram395_checked : box27031_10_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram393_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram395_run (by decide +kernel)

def box27031_10_gram393 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram394 box27031_10_gram395
private theorem box27031_10_gram393_checked : box27031_10_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram389_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram393_run box27031_10_gram393_left_eq box27031_10_gram393_right_eq box27031_10_gram394_checked box27031_10_gram395_checked

def box27031_10_gram389 : Tree 12 := .split 4 0x9041917471407130 0 10 (50044256065723) box27031_10_gram390 box27031_10_gram393
private theorem box27031_10_gram389_checked : box27031_10_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram385_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram389_run box27031_10_gram389_left_eq box27031_10_gram389_right_eq box27031_10_gram390_checked box27031_10_gram393_checked

def box27031_10_gram385 : Tree 12 := .split 0 0x0 0 7 (57518962745905) box27031_10_gram386 box27031_10_gram389
private theorem box27031_10_gram385_checked : box27031_10_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram373_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram385_run box27031_10_gram385_left_eq box27031_10_gram385_right_eq box27031_10_gram386_checked box27031_10_gram389_checked

def box27031_10_gram373 : Tree 12 := .split 5 0xa120213073a032a0a430 4 7 (-161990188302143) box27031_10_gram374 box27031_10_gram385
private theorem box27031_10_gram373_checked : box27031_10_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram355_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram373_run box27031_10_gram373_left_eq box27031_10_gram373_right_eq box27031_10_gram374_checked box27031_10_gram385_checked

def box27031_10_gram355 : Tree 12 := .split 2 0x90727340 0 10 (26599171140223) box27031_10_gram356 box27031_10_gram373
private theorem box27031_10_gram355_checked : box27031_10_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram354_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram355_run box27031_10_gram355_left_eq box27031_10_gram355_right_eq box27031_10_gram356_checked box27031_10_gram373_checked

private theorem box27031_10_gram396_run : box27031_10_gram354_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram354_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram354_right

private def box27031_10_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram354_right 0 0 0 10 (26599171140223) false).map Grid.toRows)
private def box27031_10_gram396_left : Option (Grid 12) := box27031_10_gram396_leftRows.map Grid.ofRows
private theorem box27031_10_gram396_left_eq : splitChild? row27031Orientation.signs box27031_10_gram354_right 0 0 0 10 (26599171140223) false = box27031_10_gram396_left := by decide +kernel

private def box27031_10_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram354_right 0 0 0 10 (26599171140223) true).map Grid.toRows)
private def box27031_10_gram396_right : Option (Grid 12) := box27031_10_gram396_rightRows.map Grid.ofRows
private theorem box27031_10_gram396_right_eq : splitChild? row27031Orientation.signs box27031_10_gram354_right 0 0 0 10 (26599171140223) true = box27031_10_gram396_right := by decide +kernel

private def box27031_10_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram396_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_10_gram397_run0 : Option (Grid 12) := box27031_10_gram397_run0Rows.map Grid.ofRows
private theorem box27031_10_gram397_run0_eq : (box27031_10_gram396_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_10_gram397_run0 := by decide +kernel

private theorem box27031_10_gram397_run : box27031_10_gram396_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_10_gram397_run0 :=
  box27031_10_gram397_run0_eq

private def box27031_10_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram397_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram397_left : Option (Grid 12) := box27031_10_gram397_leftRows.map Grid.ofRows
private theorem box27031_10_gram397_left_eq : splitChild? row27031Orientation.signs box27031_10_gram397_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram397_left := by decide +kernel

private def box27031_10_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram397_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram397_right : Option (Grid 12) := box27031_10_gram397_rightRows.map Grid.ofRows
private theorem box27031_10_gram397_right_eq : splitChild? row27031Orientation.signs box27031_10_gram397_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram397_right := by decide +kernel

private def box27031_10_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram397_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140))).map Grid.toRows)
private def box27031_10_gram398_run0 : Option (Grid 12) := box27031_10_gram398_run0Rows.map Grid.ofRows
private theorem box27031_10_gram398_run0_eq : (box27031_10_gram397_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140)) = box27031_10_gram398_run0 := by decide +kernel

private theorem box27031_10_gram398_run : box27031_10_gram397_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140) = box27031_10_gram398_run0 :=
  box27031_10_gram398_run0_eq

private def box27031_10_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram398_run0 0 0 0 7 (123141551946941) false).map Grid.toRows)
private def box27031_10_gram398_left : Option (Grid 12) := box27031_10_gram398_leftRows.map Grid.ofRows
private theorem box27031_10_gram398_left_eq : splitChild? row27031Orientation.signs box27031_10_gram398_run0 0 0 0 7 (123141551946941) false = box27031_10_gram398_left := by decide +kernel

private def box27031_10_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram398_run0 0 0 0 7 (123141551946941) true).map Grid.toRows)
private def box27031_10_gram398_right : Option (Grid 12) := box27031_10_gram398_rightRows.map Grid.ofRows
private theorem box27031_10_gram398_right_eq : splitChild? row27031Orientation.signs box27031_10_gram398_run0 0 0 0 7 (123141551946941) true = box27031_10_gram398_right := by decide +kernel

private def box27031_10_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram398_left.bind (run row27031Orientation.signs 4 0x9041917490727140))).map Grid.toRows)
private def box27031_10_gram399_run0 : Option (Grid 12) := box27031_10_gram399_run0Rows.map Grid.ofRows
private theorem box27031_10_gram399_run0_eq : (box27031_10_gram398_left.bind (run row27031Orientation.signs 4 0x9041917490727140)) = box27031_10_gram399_run0 := by decide +kernel

private theorem box27031_10_gram399_run : box27031_10_gram398_left.bind (run row27031Orientation.signs 4 0x9041917490727140) = box27031_10_gram399_run0 :=
  box27031_10_gram399_run0_eq

private def box27031_10_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram399_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram399_left : Option (Grid 12) := box27031_10_gram399_leftRows.map Grid.ofRows
private theorem box27031_10_gram399_left_eq : splitChild? row27031Orientation.signs box27031_10_gram399_run0 0 0 0 10 (3154086214723) false = box27031_10_gram399_left := by decide +kernel

private def box27031_10_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram399_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram399_right : Option (Grid 12) := box27031_10_gram399_rightRows.map Grid.ofRows
private theorem box27031_10_gram399_right_eq : splitChild? row27031Orientation.signs box27031_10_gram399_run0 0 0 0 10 (3154086214723) true = box27031_10_gram399_right := by decide +kernel

private def box27031_10_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram399_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_10_gram400_run0 : Option (Grid 12) := box27031_10_gram400_run0Rows.map Grid.ofRows
private theorem box27031_10_gram400_run0_eq : (box27031_10_gram399_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_10_gram400_run0 := by decide +kernel

private theorem box27031_10_gram400_run : box27031_10_gram399_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_10_gram400_run0 :=
  box27031_10_gram400_run0_eq

private def box27031_10_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram400_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram400_left : Option (Grid 12) := box27031_10_gram400_leftRows.map Grid.ofRows
private theorem box27031_10_gram400_left_eq : splitChild? row27031Orientation.signs box27031_10_gram400_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram400_left := by decide +kernel

private def box27031_10_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram400_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram400_right : Option (Grid 12) := box27031_10_gram400_rightRows.map Grid.ofRows
private theorem box27031_10_gram400_right_eq : splitChild? row27031Orientation.signs box27031_10_gram400_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram400_right := by decide +kernel

private def box27031_10_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram400_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_10_gram401_run0 : Option (Grid 12) := box27031_10_gram401_run0Rows.map Grid.ofRows
private theorem box27031_10_gram401_run0_eq : (box27031_10_gram400_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_10_gram401_run0 := by decide +kernel

private theorem box27031_10_gram401_run : box27031_10_gram400_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_10_gram401_run0 :=
  box27031_10_gram401_run0_eq

def box27031_10_gram401 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_10_gram401_checked : box27031_10_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram400_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram401_run (by decide +kernel)

private def box27031_10_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram400_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140))).map Grid.toRows)
private def box27031_10_gram402_run0 : Option (Grid 12) := box27031_10_gram402_run0Rows.map Grid.ofRows
private theorem box27031_10_gram402_run0_eq : (box27031_10_gram400_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140)) = box27031_10_gram402_run0 := by decide +kernel

private theorem box27031_10_gram402_run : box27031_10_gram400_right.bind (run row27031Orientation.signs 7 0x907292a090a4a9749071a4707140) = box27031_10_gram402_run0 :=
  box27031_10_gram402_run0_eq

def box27031_10_gram402 : Tree 12 := .close 7 0x907292a090a4a9749071a4707140
private theorem box27031_10_gram402_checked : box27031_10_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram400_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram402_run (by decide +kernel)

def box27031_10_gram400 : Tree 12 := .split 2 0xa270a430 4 7 (-184920933208459) box27031_10_gram401 box27031_10_gram402
private theorem box27031_10_gram400_checked : box27031_10_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram399_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram400_run box27031_10_gram400_left_eq box27031_10_gram400_right_eq box27031_10_gram401_checked box27031_10_gram402_checked

private def box27031_10_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram399_right.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_10_gram403_run0 : Option (Grid 12) := box27031_10_gram403_run0Rows.map Grid.ofRows
private theorem box27031_10_gram403_run0_eq : (box27031_10_gram399_right.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_10_gram403_run0 := by decide +kernel

private theorem box27031_10_gram403_run : box27031_10_gram399_right.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_10_gram403_run0 :=
  box27031_10_gram403_run0_eq

private def box27031_10_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram403_run0 0 0 4 7 (-184920933208459) false).map Grid.toRows)
private def box27031_10_gram403_left : Option (Grid 12) := box27031_10_gram403_leftRows.map Grid.ofRows
private theorem box27031_10_gram403_left_eq : splitChild? row27031Orientation.signs box27031_10_gram403_run0 0 0 4 7 (-184920933208459) false = box27031_10_gram403_left := by decide +kernel

private def box27031_10_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram403_run0 0 0 4 7 (-184920933208459) true).map Grid.toRows)
private def box27031_10_gram403_right : Option (Grid 12) := box27031_10_gram403_rightRows.map Grid.ofRows
private theorem box27031_10_gram403_right_eq : splitChild? row27031Orientation.signs box27031_10_gram403_run0 0 0 4 7 (-184920933208459) true = box27031_10_gram403_right := by decide +kernel

private def box27031_10_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram403_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470))).map Grid.toRows)
private def box27031_10_gram404_run0 : Option (Grid 12) := box27031_10_gram404_run0Rows.map Grid.ofRows
private theorem box27031_10_gram404_run0_eq : (box27031_10_gram403_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470)) = box27031_10_gram404_run0 := by decide +kernel

private theorem box27031_10_gram404_run : box27031_10_gram403_left.bind (run row27031Orientation.signs 5 0x429792a4a97442a0a470) = box27031_10_gram404_run0 :=
  box27031_10_gram404_run0_eq

def box27031_10_gram404 : Tree 12 := .close 5 0x429792a4a97442a0a470
private theorem box27031_10_gram404_checked : box27031_10_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram403_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram404_run (by decide +kernel)

private def box27031_10_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram403_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_10_gram405_run0 : Option (Grid 12) := box27031_10_gram405_run0Rows.map Grid.ofRows
private theorem box27031_10_gram405_run0_eq : (box27031_10_gram403_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_10_gram405_run0 := by decide +kernel

private theorem box27031_10_gram405_run : box27031_10_gram403_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_10_gram405_run0 :=
  box27031_10_gram405_run0_eq

def box27031_10_gram405 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_10_gram405_checked : box27031_10_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram403_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram405_run (by decide +kernel)

def box27031_10_gram403 : Tree 12 := .split 2 0xa270a430 4 7 (-184920933208459) box27031_10_gram404 box27031_10_gram405
private theorem box27031_10_gram403_checked : box27031_10_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram399_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram403_run box27031_10_gram403_left_eq box27031_10_gram403_right_eq box27031_10_gram404_checked box27031_10_gram405_checked

def box27031_10_gram399 : Tree 12 := .split 4 0x9041917490727140 0 10 (3154086214723) box27031_10_gram400 box27031_10_gram403
private theorem box27031_10_gram399_checked : box27031_10_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram398_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram399_run box27031_10_gram399_left_eq box27031_10_gram399_right_eq box27031_10_gram400_checked box27031_10_gram403_checked

private def box27031_10_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram398_right.bind (run row27031Orientation.signs 6 0x9072a470734070a290717140))).map Grid.toRows)
private def box27031_10_gram406_run0 : Option (Grid 12) := box27031_10_gram406_run0Rows.map Grid.ofRows
private theorem box27031_10_gram406_run0_eq : (box27031_10_gram398_right.bind (run row27031Orientation.signs 6 0x9072a470734070a290717140)) = box27031_10_gram406_run0 := by decide +kernel

private theorem box27031_10_gram406_run : box27031_10_gram398_right.bind (run row27031Orientation.signs 6 0x9072a470734070a290717140) = box27031_10_gram406_run0 :=
  box27031_10_gram406_run0_eq

private def box27031_10_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram406_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram406_left : Option (Grid 12) := box27031_10_gram406_leftRows.map Grid.ofRows
private theorem box27031_10_gram406_left_eq : splitChild? row27031Orientation.signs box27031_10_gram406_run0 0 0 0 10 (3154086214723) false = box27031_10_gram406_left := by decide +kernel

private def box27031_10_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram406_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram406_right : Option (Grid 12) := box27031_10_gram406_rightRows.map Grid.ofRows
private theorem box27031_10_gram406_right_eq : splitChild? row27031Orientation.signs box27031_10_gram406_run0 0 0 0 10 (3154086214723) true = box27031_10_gram406_right := by decide +kernel

private def box27031_10_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram406_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a4a97442a0a270a430))).map Grid.toRows)
private def box27031_10_gram407_run0 : Option (Grid 12) := box27031_10_gram407_run0Rows.map Grid.ofRows
private theorem box27031_10_gram407_run0_eq : (box27031_10_gram406_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a4a97442a0a270a430)) = box27031_10_gram407_run0 := by decide +kernel

private theorem box27031_10_gram407_run : box27031_10_gram406_left.bind (run row27031Orientation.signs 9 0xa0949072a970924090a4a97442a0a270a430) = box27031_10_gram407_run0 :=
  box27031_10_gram407_run0_eq

def box27031_10_gram407 : Tree 12 := .close 9 0xa0949072a970924090a4a97442a0a270a430
private theorem box27031_10_gram407_checked : box27031_10_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram406_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram407_run (by decide +kernel)

private def box27031_10_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram406_right.bind (run row27031Orientation.signs 13 0x209792a490a4a974a27370a273a042a032a0a470a270a340a430))).map Grid.toRows)
private def box27031_10_gram408_run0 : Option (Grid 12) := box27031_10_gram408_run0Rows.map Grid.ofRows
private theorem box27031_10_gram408_run0_eq : (box27031_10_gram406_right.bind (run row27031Orientation.signs 13 0x209792a490a4a974a27370a273a042a032a0a470a270a340a430)) = box27031_10_gram408_run0 := by decide +kernel

private theorem box27031_10_gram408_run : box27031_10_gram406_right.bind (run row27031Orientation.signs 13 0x209792a490a4a974a27370a273a042a032a0a470a270a340a430) = box27031_10_gram408_run0 :=
  box27031_10_gram408_run0_eq

def box27031_10_gram408 : Tree 12 := .close 13 0x209792a490a4a974a27370a273a042a032a0a470a270a340a430
private theorem box27031_10_gram408_checked : box27031_10_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram406_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram408_run (by decide +kernel)

def box27031_10_gram406 : Tree 12 := .split 6 0x9072a470734070a290717140 0 10 (3154086214723) box27031_10_gram407 box27031_10_gram408
private theorem box27031_10_gram406_checked : box27031_10_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram398_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram406_run box27031_10_gram406_left_eq box27031_10_gram406_right_eq box27031_10_gram407_checked box27031_10_gram408_checked

def box27031_10_gram398 : Tree 12 := .split 5 0x917442a7a49771947140 0 7 (123141551946941) box27031_10_gram399 box27031_10_gram406
private theorem box27031_10_gram398_checked : box27031_10_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram397_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram398_run box27031_10_gram398_left_eq box27031_10_gram398_right_eq box27031_10_gram399_checked box27031_10_gram406_checked

private theorem box27031_10_gram409_run : box27031_10_gram397_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram397_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram397_right

private def box27031_10_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram397_right 0 0 0 7 (123141551946941) false).map Grid.toRows)
private def box27031_10_gram409_left : Option (Grid 12) := box27031_10_gram409_leftRows.map Grid.ofRows
private theorem box27031_10_gram409_left_eq : splitChild? row27031Orientation.signs box27031_10_gram397_right 0 0 0 7 (123141551946941) false = box27031_10_gram409_left := by decide +kernel

private def box27031_10_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram397_right 0 0 0 7 (123141551946941) true).map Grid.toRows)
private def box27031_10_gram409_right : Option (Grid 12) := box27031_10_gram409_rightRows.map Grid.ofRows
private theorem box27031_10_gram409_right_eq : splitChild? row27031Orientation.signs box27031_10_gram397_right 0 0 0 7 (123141551946941) true = box27031_10_gram409_right := by decide +kernel

private def box27031_10_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram409_left.bind (run row27031Orientation.signs 3 0x917471307340))).map Grid.toRows)
private def box27031_10_gram410_run0 : Option (Grid 12) := box27031_10_gram410_run0Rows.map Grid.ofRows
private theorem box27031_10_gram410_run0_eq : (box27031_10_gram409_left.bind (run row27031Orientation.signs 3 0x917471307340)) = box27031_10_gram410_run0 := by decide +kernel

private theorem box27031_10_gram410_run : box27031_10_gram409_left.bind (run row27031Orientation.signs 3 0x917471307340) = box27031_10_gram410_run0 :=
  box27031_10_gram410_run0_eq

private def box27031_10_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram410_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram410_left : Option (Grid 12) := box27031_10_gram410_leftRows.map Grid.ofRows
private theorem box27031_10_gram410_left_eq : splitChild? row27031Orientation.signs box27031_10_gram410_run0 0 0 0 10 (3154086214723) false = box27031_10_gram410_left := by decide +kernel

private def box27031_10_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram410_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram410_right : Option (Grid 12) := box27031_10_gram410_rightRows.map Grid.ofRows
private theorem box27031_10_gram410_right_eq : splitChild? row27031Orientation.signs box27031_10_gram410_run0 0 0 0 10 (3154086214723) true = box27031_10_gram410_right := by decide +kernel

private def box27031_10_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram410_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram411_run0 : Option (Grid 12) := box27031_10_gram411_run0Rows.map Grid.ofRows
private theorem box27031_10_gram411_run0_eq : (box27031_10_gram410_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram411_run0 := by decide +kernel

private theorem box27031_10_gram411_run : box27031_10_gram410_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram411_run0 :=
  box27031_10_gram411_run0_eq

private def box27031_10_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram411_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram411_left : Option (Grid 12) := box27031_10_gram411_leftRows.map Grid.ofRows
private theorem box27031_10_gram411_left_eq : splitChild? row27031Orientation.signs box27031_10_gram411_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram411_left := by decide +kernel

private def box27031_10_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram411_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram411_right : Option (Grid 12) := box27031_10_gram411_rightRows.map Grid.ofRows
private theorem box27031_10_gram411_right_eq : splitChild? row27031Orientation.signs box27031_10_gram411_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram411_right := by decide +kernel

private def box27031_10_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram411_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_10_gram412_run0 : Option (Grid 12) := box27031_10_gram412_run0Rows.map Grid.ofRows
private theorem box27031_10_gram412_run0_eq : (box27031_10_gram411_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_10_gram412_run0 := by decide +kernel

private theorem box27031_10_gram412_run : box27031_10_gram411_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_10_gram412_run0 :=
  box27031_10_gram412_run0_eq

def box27031_10_gram412 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_10_gram412_checked : box27031_10_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram411_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram412_run (by decide +kernel)

private def box27031_10_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram411_right.bind (run row27031Orientation.signs 8 0x907292a0a97090a4a9749071a4707140))).map Grid.toRows)
private def box27031_10_gram413_run0 : Option (Grid 12) := box27031_10_gram413_run0Rows.map Grid.ofRows
private theorem box27031_10_gram413_run0_eq : (box27031_10_gram411_right.bind (run row27031Orientation.signs 8 0x907292a0a97090a4a9749071a4707140)) = box27031_10_gram413_run0 := by decide +kernel

private theorem box27031_10_gram413_run : box27031_10_gram411_right.bind (run row27031Orientation.signs 8 0x907292a0a97090a4a9749071a4707140) = box27031_10_gram413_run0 :=
  box27031_10_gram413_run0_eq

def box27031_10_gram413 : Tree 12 := .close 8 0x907292a0a97090a4a9749071a4707140
private theorem box27031_10_gram413_checked : box27031_10_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram411_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram413_run (by decide +kernel)

def box27031_10_gram411 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram412 box27031_10_gram413
private theorem box27031_10_gram411_checked : box27031_10_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram410_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram411_run box27031_10_gram411_left_eq box27031_10_gram411_right_eq box27031_10_gram412_checked box27031_10_gram413_checked

private def box27031_10_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram410_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_10_gram414_run0 : Option (Grid 12) := box27031_10_gram414_run0Rows.map Grid.ofRows
private theorem box27031_10_gram414_run0_eq : (box27031_10_gram410_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_10_gram414_run0 := by decide +kernel

private theorem box27031_10_gram414_run : box27031_10_gram410_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_10_gram414_run0 :=
  box27031_10_gram414_run0_eq

private def box27031_10_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram414_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram414_left : Option (Grid 12) := box27031_10_gram414_leftRows.map Grid.ofRows
private theorem box27031_10_gram414_left_eq : splitChild? row27031Orientation.signs box27031_10_gram414_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram414_left := by decide +kernel

private def box27031_10_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram414_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram414_right : Option (Grid 12) := box27031_10_gram414_rightRows.map Grid.ofRows
private theorem box27031_10_gram414_right_eq : splitChild? row27031Orientation.signs box27031_10_gram414_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram414_right := by decide +kernel

private def box27031_10_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram414_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_10_gram415_run0 : Option (Grid 12) := box27031_10_gram415_run0Rows.map Grid.ofRows
private theorem box27031_10_gram415_run0_eq : (box27031_10_gram414_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_10_gram415_run0 := by decide +kernel

private theorem box27031_10_gram415_run : box27031_10_gram414_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_10_gram415_run0 :=
  box27031_10_gram415_run0_eq

def box27031_10_gram415 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_10_gram415_checked : box27031_10_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram414_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram415_run (by decide +kernel)

private def box27031_10_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram414_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_10_gram416_run0 : Option (Grid 12) := box27031_10_gram416_run0Rows.map Grid.ofRows
private theorem box27031_10_gram416_run0_eq : (box27031_10_gram414_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_10_gram416_run0 := by decide +kernel

private theorem box27031_10_gram416_run : box27031_10_gram414_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_10_gram416_run0 :=
  box27031_10_gram416_run0_eq

def box27031_10_gram416 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_10_gram416_checked : box27031_10_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram414_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram416_run (by decide +kernel)

def box27031_10_gram414 : Tree 12 := .split 1 0xa270 4 7 (-139059443395828) box27031_10_gram415 box27031_10_gram416
private theorem box27031_10_gram414_checked : box27031_10_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram410_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram414_run box27031_10_gram414_left_eq box27031_10_gram414_right_eq box27031_10_gram415_checked box27031_10_gram416_checked

def box27031_10_gram410 : Tree 12 := .split 3 0x917471307340 0 10 (3154086214723) box27031_10_gram411 box27031_10_gram414
private theorem box27031_10_gram410_checked : box27031_10_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram409_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram410_run box27031_10_gram410_left_eq box27031_10_gram410_right_eq box27031_10_gram411_checked box27031_10_gram414_checked

private def box27031_10_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram409_right.bind (run row27031Orientation.signs 3 0x70a2a27070a2))).map Grid.toRows)
private def box27031_10_gram417_run0 : Option (Grid 12) := box27031_10_gram417_run0Rows.map Grid.ofRows
private theorem box27031_10_gram417_run0_eq : (box27031_10_gram409_right.bind (run row27031Orientation.signs 3 0x70a2a27070a2)) = box27031_10_gram417_run0 := by decide +kernel

private theorem box27031_10_gram417_run : box27031_10_gram409_right.bind (run row27031Orientation.signs 3 0x70a2a27070a2) = box27031_10_gram417_run0 :=
  box27031_10_gram417_run0_eq

private def box27031_10_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram417_run0 0 0 0 10 (3154086214723) false).map Grid.toRows)
private def box27031_10_gram417_left : Option (Grid 12) := box27031_10_gram417_leftRows.map Grid.ofRows
private theorem box27031_10_gram417_left_eq : splitChild? row27031Orientation.signs box27031_10_gram417_run0 0 0 0 10 (3154086214723) false = box27031_10_gram417_left := by decide +kernel

private def box27031_10_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram417_run0 0 0 0 10 (3154086214723) true).map Grid.toRows)
private def box27031_10_gram417_right : Option (Grid 12) := box27031_10_gram417_rightRows.map Grid.ofRows
private theorem box27031_10_gram417_right_eq : splitChild? row27031Orientation.signs box27031_10_gram417_run0 0 0 0 10 (3154086214723) true = box27031_10_gram417_right := by decide +kernel

private def box27031_10_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram417_left.bind (run row27031Orientation.signs 4 0x90a79072a270a430))).map Grid.toRows)
private def box27031_10_gram418_run0 : Option (Grid 12) := box27031_10_gram418_run0Rows.map Grid.ofRows
private theorem box27031_10_gram418_run0_eq : (box27031_10_gram417_left.bind (run row27031Orientation.signs 4 0x90a79072a270a430)) = box27031_10_gram418_run0 := by decide +kernel

private theorem box27031_10_gram418_run : box27031_10_gram417_left.bind (run row27031Orientation.signs 4 0x90a79072a270a430) = box27031_10_gram418_run0 :=
  box27031_10_gram418_run0_eq

private def box27031_10_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram418_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram418_left : Option (Grid 12) := box27031_10_gram418_leftRows.map Grid.ofRows
private theorem box27031_10_gram418_left_eq : splitChild? row27031Orientation.signs box27031_10_gram418_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram418_left := by decide +kernel

private def box27031_10_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram418_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram418_right : Option (Grid 12) := box27031_10_gram418_rightRows.map Grid.ofRows
private theorem box27031_10_gram418_right_eq : splitChild? row27031Orientation.signs box27031_10_gram418_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram418_right := by decide +kernel

private def box27031_10_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram418_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_10_gram419_run0 : Option (Grid 12) := box27031_10_gram419_run0Rows.map Grid.ofRows
private theorem box27031_10_gram419_run0_eq : (box27031_10_gram418_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470)) = box27031_10_gram419_run0 := by decide +kernel

private theorem box27031_10_gram419_run : box27031_10_gram418_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470) = box27031_10_gram419_run0 :=
  box27031_10_gram419_run0_eq

def box27031_10_gram419 : Tree 12 := .close 7 0x9074907292a092a790a4a974a470
private theorem box27031_10_gram419_checked : box27031_10_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram418_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram419_run (by decide +kernel)

private def box27031_10_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram418_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470))).map Grid.toRows)
private def box27031_10_gram420_run0 : Option (Grid 12) := box27031_10_gram420_run0Rows.map Grid.ofRows
private theorem box27031_10_gram420_run0_eq : (box27031_10_gram418_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470)) = box27031_10_gram420_run0 := by decide +kernel

private theorem box27031_10_gram420_run : box27031_10_gram418_right.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470) = box27031_10_gram420_run0 :=
  box27031_10_gram420_run0_eq

def box27031_10_gram420 : Tree 12 := .close 5 0x429792a7a97442a0a470
private theorem box27031_10_gram420_checked : box27031_10_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram418_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram420_run (by decide +kernel)

def box27031_10_gram418 : Tree 12 := .split 4 0x90a79072a270a430 4 7 (-139059443395828) box27031_10_gram419 box27031_10_gram420
private theorem box27031_10_gram418_checked : box27031_10_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram417_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram418_run box27031_10_gram418_left_eq box27031_10_gram418_right_eq box27031_10_gram419_checked box27031_10_gram420_checked

private def box27031_10_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram417_right.bind (run row27031Orientation.signs 14 0x7094907292a092a790a49072a27092a790a7a97470a2a470a270a430))).map Grid.toRows)
private def box27031_10_gram421_run0 : Option (Grid 12) := box27031_10_gram421_run0Rows.map Grid.ofRows
private theorem box27031_10_gram421_run0_eq : (box27031_10_gram417_right.bind (run row27031Orientation.signs 14 0x7094907292a092a790a49072a27092a790a7a97470a2a470a270a430)) = box27031_10_gram421_run0 := by decide +kernel

private theorem box27031_10_gram421_run : box27031_10_gram417_right.bind (run row27031Orientation.signs 14 0x7094907292a092a790a49072a27092a790a7a97470a2a470a270a430) = box27031_10_gram421_run0 :=
  box27031_10_gram421_run0_eq

def box27031_10_gram421 : Tree 12 := .close 14 0x7094907292a092a790a49072a27092a790a7a97470a2a470a270a430
private theorem box27031_10_gram421_checked : box27031_10_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram417_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram421_run (by decide +kernel)

def box27031_10_gram417 : Tree 12 := .split 3 0x70a2a27070a2 0 10 (3154086214723) box27031_10_gram418 box27031_10_gram421
private theorem box27031_10_gram417_checked : box27031_10_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram409_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram417_run box27031_10_gram417_left_eq box27031_10_gram417_right_eq box27031_10_gram418_checked box27031_10_gram421_checked

def box27031_10_gram409 : Tree 12 := .split 0 0x0 0 7 (123141551946941) box27031_10_gram410 box27031_10_gram417
private theorem box27031_10_gram409_checked : box27031_10_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram397_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram409_run box27031_10_gram409_left_eq box27031_10_gram409_right_eq box27031_10_gram410_checked box27031_10_gram417_checked

def box27031_10_gram397 : Tree 12 := .split 2 0x73a0a430 4 7 (-161990188302143) box27031_10_gram398 box27031_10_gram409
private theorem box27031_10_gram397_checked : box27031_10_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram396_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram397_run box27031_10_gram397_left_eq box27031_10_gram397_right_eq box27031_10_gram398_checked box27031_10_gram409_checked

private def box27031_10_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram396_right.bind (run row27031Orientation.signs 7 0x42a790a770a273a032a0a430a230))).map Grid.toRows)
private def box27031_10_gram422_run0 : Option (Grid 12) := box27031_10_gram422_run0Rows.map Grid.ofRows
private theorem box27031_10_gram422_run0_eq : (box27031_10_gram396_right.bind (run row27031Orientation.signs 7 0x42a790a770a273a032a0a430a230)) = box27031_10_gram422_run0 := by decide +kernel

private theorem box27031_10_gram422_run : box27031_10_gram396_right.bind (run row27031Orientation.signs 7 0x42a790a770a273a032a0a430a230) = box27031_10_gram422_run0 :=
  box27031_10_gram422_run0_eq

private def box27031_10_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram422_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27031_10_gram422_left : Option (Grid 12) := box27031_10_gram422_leftRows.map Grid.ofRows
private theorem box27031_10_gram422_left_eq : splitChild? row27031Orientation.signs box27031_10_gram422_run0 0 0 4 7 (-161990188302143) false = box27031_10_gram422_left := by decide +kernel

private def box27031_10_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram422_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27031_10_gram422_right : Option (Grid 12) := box27031_10_gram422_rightRows.map Grid.ofRows
private theorem box27031_10_gram422_right_eq : splitChild? row27031Orientation.signs box27031_10_gram422_run0 0 0 4 7 (-161990188302143) true = box27031_10_gram422_right := by decide +kernel

private def box27031_10_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram422_left.bind (run row27031Orientation.signs 16 0x432132402140429792a492a3a273423193a0a340213090a4a974a47032707340))).map Grid.toRows)
private def box27031_10_gram423_run0 : Option (Grid 12) := box27031_10_gram423_run0Rows.map Grid.ofRows
private theorem box27031_10_gram423_run0_eq : (box27031_10_gram422_left.bind (run row27031Orientation.signs 16 0x432132402140429792a492a3a273423193a0a340213090a4a974a47032707340)) = box27031_10_gram423_run0 := by decide +kernel

private theorem box27031_10_gram423_run : box27031_10_gram422_left.bind (run row27031Orientation.signs 16 0x432132402140429792a492a3a273423193a0a340213090a4a974a47032707340) = box27031_10_gram423_run0 :=
  box27031_10_gram423_run0_eq

def box27031_10_gram423 : Tree 12 := .close 16 0x432132402140429792a492a3a273423193a0a340213090a4a974a47032707340
private theorem box27031_10_gram423_checked : box27031_10_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram422_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram423_run (by decide +kernel)

private theorem box27031_10_gram424_run : box27031_10_gram422_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram422_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram422_right

private def box27031_10_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram422_right 0 0 0 10 (50044256065723) false).map Grid.toRows)
private def box27031_10_gram424_left : Option (Grid 12) := box27031_10_gram424_leftRows.map Grid.ofRows
private theorem box27031_10_gram424_left_eq : splitChild? row27031Orientation.signs box27031_10_gram422_right 0 0 0 10 (50044256065723) false = box27031_10_gram424_left := by decide +kernel

private def box27031_10_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram422_right 0 0 0 10 (50044256065723) true).map Grid.toRows)
private def box27031_10_gram424_right : Option (Grid 12) := box27031_10_gram424_rightRows.map Grid.ofRows
private theorem box27031_10_gram424_right_eq : splitChild? row27031Orientation.signs box27031_10_gram422_right 0 0 0 10 (50044256065723) true = box27031_10_gram424_right := by decide +kernel

private def box27031_10_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram424_left.bind (run row27031Orientation.signs 14 0x90a7a97470a24231a470a2703270213070a23270734032a0a270a430))).map Grid.toRows)
private def box27031_10_gram425_run0 : Option (Grid 12) := box27031_10_gram425_run0Rows.map Grid.ofRows
private theorem box27031_10_gram425_run0_eq : (box27031_10_gram424_left.bind (run row27031Orientation.signs 14 0x90a7a97470a24231a470a2703270213070a23270734032a0a270a430)) = box27031_10_gram425_run0 := by decide +kernel

private theorem box27031_10_gram425_run : box27031_10_gram424_left.bind (run row27031Orientation.signs 14 0x90a7a97470a24231a470a2703270213070a23270734032a0a270a430) = box27031_10_gram425_run0 :=
  box27031_10_gram425_run0_eq

private def box27031_10_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram425_run0 0 0 4 7 (-139059443395828) false).map Grid.toRows)
private def box27031_10_gram425_left : Option (Grid 12) := box27031_10_gram425_leftRows.map Grid.ofRows
private theorem box27031_10_gram425_left_eq : splitChild? row27031Orientation.signs box27031_10_gram425_run0 0 0 4 7 (-139059443395828) false = box27031_10_gram425_left := by decide +kernel

private def box27031_10_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram425_run0 0 0 4 7 (-139059443395828) true).map Grid.toRows)
private def box27031_10_gram425_right : Option (Grid 12) := box27031_10_gram425_rightRows.map Grid.ofRows
private theorem box27031_10_gram425_right_eq : splitChild? row27031Orientation.signs box27031_10_gram425_run0 0 0 4 7 (-139059443395828) true = box27031_10_gram425_right := by decide +kernel

private def box27031_10_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram425_left.bind (run row27031Orientation.signs 6 0x9072924090a4a974a4704270))).map Grid.toRows)
private def box27031_10_gram426_run0 : Option (Grid 12) := box27031_10_gram426_run0Rows.map Grid.ofRows
private theorem box27031_10_gram426_run0_eq : (box27031_10_gram425_left.bind (run row27031Orientation.signs 6 0x9072924090a4a974a4704270)) = box27031_10_gram426_run0 := by decide +kernel

private theorem box27031_10_gram426_run : box27031_10_gram425_left.bind (run row27031Orientation.signs 6 0x9072924090a4a974a4704270) = box27031_10_gram426_run0 :=
  box27031_10_gram426_run0_eq

def box27031_10_gram426 : Tree 12 := .close 6 0x9072924090a4a974a4704270
private theorem box27031_10_gram426_checked : box27031_10_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram425_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram426_run (by decide +kernel)

private def box27031_10_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram425_right.bind (run row27031Orientation.signs 5 0x7094907292a790a4a974))).map Grid.toRows)
private def box27031_10_gram427_run0 : Option (Grid 12) := box27031_10_gram427_run0Rows.map Grid.ofRows
private theorem box27031_10_gram427_run0_eq : (box27031_10_gram425_right.bind (run row27031Orientation.signs 5 0x7094907292a790a4a974)) = box27031_10_gram427_run0 := by decide +kernel

private theorem box27031_10_gram427_run : box27031_10_gram425_right.bind (run row27031Orientation.signs 5 0x7094907292a790a4a974) = box27031_10_gram427_run0 :=
  box27031_10_gram427_run0_eq

def box27031_10_gram427 : Tree 12 := .close 5 0x7094907292a790a4a974
private theorem box27031_10_gram427_checked : box27031_10_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram425_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram427_run (by decide +kernel)

def box27031_10_gram425 : Tree 12 := .split 14 0x90a7a97470a24231a470a2703270213070a23270734032a0a270a430 4 7 (-139059443395828) box27031_10_gram426 box27031_10_gram427
private theorem box27031_10_gram425_checked : box27031_10_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram424_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram425_run box27031_10_gram425_left_eq box27031_10_gram425_right_eq box27031_10_gram426_checked box27031_10_gram427_checked

private def box27031_10_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram424_right.bind (run row27031Orientation.signs 12 0x7094907470a29072a27092a790a4a97470a2a470a270a430))).map Grid.toRows)
private def box27031_10_gram428_run0 : Option (Grid 12) := box27031_10_gram428_run0Rows.map Grid.ofRows
private theorem box27031_10_gram428_run0_eq : (box27031_10_gram424_right.bind (run row27031Orientation.signs 12 0x7094907470a29072a27092a790a4a97470a2a470a270a430)) = box27031_10_gram428_run0 := by decide +kernel

private theorem box27031_10_gram428_run : box27031_10_gram424_right.bind (run row27031Orientation.signs 12 0x7094907470a29072a27092a790a4a97470a2a470a270a430) = box27031_10_gram428_run0 :=
  box27031_10_gram428_run0_eq

def box27031_10_gram428 : Tree 12 := .close 12 0x7094907470a29072a27092a790a4a97470a2a470a270a430
private theorem box27031_10_gram428_checked : box27031_10_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram424_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram428_run (by decide +kernel)

def box27031_10_gram424 : Tree 12 := .split 0 0x0 0 10 (50044256065723) box27031_10_gram425 box27031_10_gram428
private theorem box27031_10_gram424_checked : box27031_10_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram422_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram424_run box27031_10_gram424_left_eq box27031_10_gram424_right_eq box27031_10_gram425_checked box27031_10_gram428_checked

def box27031_10_gram422 : Tree 12 := .split 7 0x42a790a770a273a032a0a430a230 4 7 (-161990188302143) box27031_10_gram423 box27031_10_gram424
private theorem box27031_10_gram422_checked : box27031_10_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram396_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram422_run box27031_10_gram422_left_eq box27031_10_gram422_right_eq box27031_10_gram423_checked box27031_10_gram424_checked

def box27031_10_gram396 : Tree 12 := .split 0 0x0 0 10 (26599171140223) box27031_10_gram397 box27031_10_gram422
private theorem box27031_10_gram396_checked : box27031_10_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram354_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram396_run box27031_10_gram396_left_eq box27031_10_gram396_right_eq box27031_10_gram397_checked box27031_10_gram422_checked

def box27031_10_gram354 : Tree 12 := .split 1 0xa497 0 7 (90632206627561) box27031_10_gram355 box27031_10_gram396
theorem box27031_10_gram354_checked : box27031_10_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram353_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram354_run box27031_10_gram354_left_eq box27031_10_gram354_right_eq box27031_10_gram355_checked box27031_10_gram396_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
