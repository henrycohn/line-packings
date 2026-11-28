module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_5_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram345_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_5_gram346_run0 : Option (Grid 12) := box27031_5_gram346_run0Rows.map Grid.ofRows
private theorem box27031_5_gram346_run0_eq : (box27031_5_gram345_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_5_gram346_run0 := by decide +kernel

private theorem box27031_5_gram346_run : box27031_5_gram345_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_5_gram346_run0 :=
  box27031_5_gram346_run0_eq

private def box27031_5_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram346_run0 0 0 0 7 (86737045200005) false).map Grid.toRows)
private def box27031_5_gram346_left : Option (Grid 12) := box27031_5_gram346_leftRows.map Grid.ofRows
private theorem box27031_5_gram346_left_eq : splitChild? row27031Orientation.signs box27031_5_gram346_run0 0 0 0 7 (86737045200005) false = box27031_5_gram346_left := by decide +kernel

private def box27031_5_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram346_run0 0 0 0 7 (86737045200005) true).map Grid.toRows)
private def box27031_5_gram346_right : Option (Grid 12) := box27031_5_gram346_rightRows.map Grid.ofRows
private theorem box27031_5_gram346_right_eq : splitChild? row27031Orientation.signs box27031_5_gram346_run0 0 0 0 7 (86737045200005) true = box27031_5_gram346_right := by decide +kernel

private def box27031_5_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram346_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_5_gram347_run0 : Option (Grid 12) := box27031_5_gram347_run0Rows.map Grid.ofRows
private theorem box27031_5_gram347_run0_eq : (box27031_5_gram346_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_5_gram347_run0 := by decide +kernel

private theorem box27031_5_gram347_run : box27031_5_gram346_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_5_gram347_run0 :=
  box27031_5_gram347_run0_eq

private def box27031_5_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram347_run0 0 0 0 10 (31001154100544) false).map Grid.toRows)
private def box27031_5_gram347_left : Option (Grid 12) := box27031_5_gram347_leftRows.map Grid.ofRows
private theorem box27031_5_gram347_left_eq : splitChild? row27031Orientation.signs box27031_5_gram347_run0 0 0 0 10 (31001154100544) false = box27031_5_gram347_left := by decide +kernel

private def box27031_5_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram347_run0 0 0 0 10 (31001154100544) true).map Grid.toRows)
private def box27031_5_gram347_right : Option (Grid 12) := box27031_5_gram347_rightRows.map Grid.ofRows
private theorem box27031_5_gram347_right_eq : splitChild? row27031Orientation.signs box27031_5_gram347_run0 0 0 0 10 (31001154100544) true = box27031_5_gram347_right := by decide +kernel

private def box27031_5_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram347_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_5_gram348_run0 : Option (Grid 12) := box27031_5_gram348_run0Rows.map Grid.ofRows
private theorem box27031_5_gram348_run0_eq : (box27031_5_gram347_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_5_gram348_run0 := by decide +kernel

private theorem box27031_5_gram348_run : box27031_5_gram347_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_5_gram348_run0 :=
  box27031_5_gram348_run0_eq

private def box27031_5_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram348_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram348_left : Option (Grid 12) := box27031_5_gram348_leftRows.map Grid.ofRows
private theorem box27031_5_gram348_left_eq : splitChild? row27031Orientation.signs box27031_5_gram348_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram348_left := by decide +kernel

private def box27031_5_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram348_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram348_right : Option (Grid 12) := box27031_5_gram348_rightRows.map Grid.ofRows
private theorem box27031_5_gram348_right_eq : splitChild? row27031Orientation.signs box27031_5_gram348_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram348_right := by decide +kernel

private def box27031_5_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram348_left.bind (run row27031Orientation.signs 3 0xa497a4707340))).map Grid.toRows)
private def box27031_5_gram349_run0 : Option (Grid 12) := box27031_5_gram349_run0Rows.map Grid.ofRows
private theorem box27031_5_gram349_run0_eq : (box27031_5_gram348_left.bind (run row27031Orientation.signs 3 0xa497a4707340)) = box27031_5_gram349_run0 := by decide +kernel

private theorem box27031_5_gram349_run : box27031_5_gram348_left.bind (run row27031Orientation.signs 3 0xa497a4707340) = box27031_5_gram349_run0 :=
  box27031_5_gram349_run0_eq

private def box27031_5_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram349_run0 0 0 0 7 (52860299718845) false).map Grid.toRows)
private def box27031_5_gram349_left : Option (Grid 12) := box27031_5_gram349_leftRows.map Grid.ofRows
private theorem box27031_5_gram349_left_eq : splitChild? row27031Orientation.signs box27031_5_gram349_run0 0 0 0 7 (52860299718845) false = box27031_5_gram349_left := by decide +kernel

private def box27031_5_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram349_run0 0 0 0 7 (52860299718845) true).map Grid.toRows)
private def box27031_5_gram349_right : Option (Grid 12) := box27031_5_gram349_rightRows.map Grid.ofRows
private theorem box27031_5_gram349_right_eq : splitChild? row27031Orientation.signs box27031_5_gram349_run0 0 0 0 7 (52860299718845) true = box27031_5_gram349_right := by decide +kernel

private def box27031_5_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram349_left.bind (run row27031Orientation.signs 11 0xa09790a4a9749041a94090a7a497917474a0a4707130))).map Grid.toRows)
private def box27031_5_gram350_run0 : Option (Grid 12) := box27031_5_gram350_run0Rows.map Grid.ofRows
private theorem box27031_5_gram350_run0_eq : (box27031_5_gram349_left.bind (run row27031Orientation.signs 11 0xa09790a4a9749041a94090a7a497917474a0a4707130)) = box27031_5_gram350_run0 := by decide +kernel

private theorem box27031_5_gram350_run : box27031_5_gram349_left.bind (run row27031Orientation.signs 11 0xa09790a4a9749041a94090a7a497917474a0a4707130) = box27031_5_gram350_run0 :=
  box27031_5_gram350_run0_eq

def box27031_5_gram350 : Tree 12 := .close 11 0xa09790a4a9749041a94090a7a497917474a0a4707130
private theorem box27031_5_gram350_checked : box27031_5_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram349_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram350_run (by decide +kernel)

private theorem box27031_5_gram351_run : box27031_5_gram349_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram349_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram349_right

private def box27031_5_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram349_right 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram351_left : Option (Grid 12) := box27031_5_gram351_leftRows.map Grid.ofRows
private theorem box27031_5_gram351_left_eq : splitChild? row27031Orientation.signs box27031_5_gram349_right 0 0 0 10 (7300588832478) false = box27031_5_gram351_left := by decide +kernel

private def box27031_5_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram349_right 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram351_right : Option (Grid 12) := box27031_5_gram351_rightRows.map Grid.ofRows
private theorem box27031_5_gram351_right_eq : splitChild? row27031Orientation.signs box27031_5_gram349_right 0 0 0 10 (7300588832478) true = box27031_5_gram351_right := by decide +kernel

private def box27031_5_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram351_left.bind (run row27031Orientation.signs 7 0x904191747130734073a0a470a270))).map Grid.toRows)
private def box27031_5_gram352_run0 : Option (Grid 12) := box27031_5_gram352_run0Rows.map Grid.ofRows
private theorem box27031_5_gram352_run0_eq : (box27031_5_gram351_left.bind (run row27031Orientation.signs 7 0x904191747130734073a0a470a270)) = box27031_5_gram352_run0 := by decide +kernel

private theorem box27031_5_gram352_run : box27031_5_gram351_left.bind (run row27031Orientation.signs 7 0x904191747130734073a0a470a270) = box27031_5_gram352_run0 :=
  box27031_5_gram352_run0_eq

private def box27031_5_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram352_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram352_left : Option (Grid 12) := box27031_5_gram352_leftRows.map Grid.ofRows
private theorem box27031_5_gram352_left_eq : splitChild? row27031Orientation.signs box27031_5_gram352_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram352_left := by decide +kernel

private def box27031_5_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram352_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram352_right : Option (Grid 12) := box27031_5_gram352_rightRows.map Grid.ofRows
private theorem box27031_5_gram352_right_eq : splitChild? row27031Orientation.signs box27031_5_gram352_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram352_right := by decide +kernel

private def box27031_5_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram352_left.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_5_gram353_run0 : Option (Grid 12) := box27031_5_gram353_run0Rows.map Grid.ofRows
private theorem box27031_5_gram353_run0_eq : (box27031_5_gram352_left.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_5_gram353_run0 := by decide +kernel

private theorem box27031_5_gram353_run : box27031_5_gram352_left.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_5_gram353_run0 :=
  box27031_5_gram353_run0_eq

def box27031_5_gram353 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_5_gram353_checked : box27031_5_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram352_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram353_run (by decide +kernel)

private def box27031_5_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram352_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_5_gram354_run0 : Option (Grid 12) := box27031_5_gram354_run0Rows.map Grid.ofRows
private theorem box27031_5_gram354_run0_eq : (box27031_5_gram352_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_5_gram354_run0 := by decide +kernel

private theorem box27031_5_gram354_run : box27031_5_gram352_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_5_gram354_run0 :=
  box27031_5_gram354_run0_eq

def box27031_5_gram354 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_5_gram354_checked : box27031_5_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram352_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram354_run (by decide +kernel)

def box27031_5_gram352 : Tree 12 := .split 7 0x904191747130734073a0a470a270 4 7 (-182626880537307) box27031_5_gram353 box27031_5_gram354
private theorem box27031_5_gram352_checked : box27031_5_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram351_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram352_run box27031_5_gram352_left_eq box27031_5_gram352_right_eq box27031_5_gram353_checked box27031_5_gram354_checked

private def box27031_5_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram351_right.bind (run row27031Orientation.signs 7 0x9041917471407130734073a0a270))).map Grid.toRows)
private def box27031_5_gram355_run0 : Option (Grid 12) := box27031_5_gram355_run0Rows.map Grid.ofRows
private theorem box27031_5_gram355_run0_eq : (box27031_5_gram351_right.bind (run row27031Orientation.signs 7 0x9041917471407130734073a0a270)) = box27031_5_gram355_run0 := by decide +kernel

private theorem box27031_5_gram355_run : box27031_5_gram351_right.bind (run row27031Orientation.signs 7 0x9041917471407130734073a0a270) = box27031_5_gram355_run0 :=
  box27031_5_gram355_run0_eq

private def box27031_5_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram355_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram355_left : Option (Grid 12) := box27031_5_gram355_leftRows.map Grid.ofRows
private theorem box27031_5_gram355_left_eq : splitChild? row27031Orientation.signs box27031_5_gram355_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram355_left := by decide +kernel

private def box27031_5_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram355_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram355_right : Option (Grid 12) := box27031_5_gram355_rightRows.map Grid.ofRows
private theorem box27031_5_gram355_right_eq : splitChild? row27031Orientation.signs box27031_5_gram355_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram355_right := by decide +kernel

private def box27031_5_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram355_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974))).map Grid.toRows)
private def box27031_5_gram356_run0 : Option (Grid 12) := box27031_5_gram356_run0Rows.map Grid.ofRows
private theorem box27031_5_gram356_run0_eq : (box27031_5_gram355_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974)) = box27031_5_gram356_run0 := by decide +kernel

private theorem box27031_5_gram356_run : box27031_5_gram355_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974) = box27031_5_gram356_run0 :=
  box27031_5_gram356_run0_eq

def box27031_5_gram356 : Tree 12 := .close 6 0x9074907292a0a97090a4a974
private theorem box27031_5_gram356_checked : box27031_5_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram355_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram356_run (by decide +kernel)

private def box27031_5_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram355_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_5_gram357_run0 : Option (Grid 12) := box27031_5_gram357_run0Rows.map Grid.ofRows
private theorem box27031_5_gram357_run0_eq : (box27031_5_gram355_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_5_gram357_run0 := by decide +kernel

private theorem box27031_5_gram357_run : box27031_5_gram355_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_5_gram357_run0 :=
  box27031_5_gram357_run0_eq

def box27031_5_gram357 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_5_gram357_checked : box27031_5_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram355_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram357_run (by decide +kernel)

def box27031_5_gram355 : Tree 12 := .split 7 0x9041917471407130734073a0a270 4 7 (-182626880537307) box27031_5_gram356 box27031_5_gram357
private theorem box27031_5_gram355_checked : box27031_5_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram351_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram355_run box27031_5_gram355_left_eq box27031_5_gram355_right_eq box27031_5_gram356_checked box27031_5_gram357_checked

def box27031_5_gram351 : Tree 12 := .split 0 0x0 0 10 (7300588832478) box27031_5_gram352 box27031_5_gram355
private theorem box27031_5_gram351_checked : box27031_5_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram349_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram351_run box27031_5_gram351_left_eq box27031_5_gram351_right_eq box27031_5_gram352_checked box27031_5_gram355_checked

def box27031_5_gram349 : Tree 12 := .split 3 0xa497a4707340 0 7 (52860299718845) box27031_5_gram350 box27031_5_gram351
private theorem box27031_5_gram349_checked : box27031_5_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram348_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram349_run box27031_5_gram349_left_eq box27031_5_gram349_right_eq box27031_5_gram350_checked box27031_5_gram351_checked

private def box27031_5_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram348_right.bind (run row27031Orientation.signs 4 0x73a0a340a974a470))).map Grid.toRows)
private def box27031_5_gram358_run0 : Option (Grid 12) := box27031_5_gram358_run0Rows.map Grid.ofRows
private theorem box27031_5_gram358_run0_eq : (box27031_5_gram348_right.bind (run row27031Orientation.signs 4 0x73a0a340a974a470)) = box27031_5_gram358_run0 := by decide +kernel

private theorem box27031_5_gram358_run : box27031_5_gram348_right.bind (run row27031Orientation.signs 4 0x73a0a340a974a470) = box27031_5_gram358_run0 :=
  box27031_5_gram358_run0_eq

private def box27031_5_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram358_run0 0 0 0 7 (52860299718845) false).map Grid.toRows)
private def box27031_5_gram358_left : Option (Grid 12) := box27031_5_gram358_leftRows.map Grid.ofRows
private theorem box27031_5_gram358_left_eq : splitChild? row27031Orientation.signs box27031_5_gram358_run0 0 0 0 7 (52860299718845) false = box27031_5_gram358_left := by decide +kernel

private def box27031_5_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram358_run0 0 0 0 7 (52860299718845) true).map Grid.toRows)
private def box27031_5_gram358_right : Option (Grid 12) := box27031_5_gram358_rightRows.map Grid.ofRows
private theorem box27031_5_gram358_right_eq : splitChild? row27031Orientation.signs box27031_5_gram358_run0 0 0 0 7 (52860299718845) true = box27031_5_gram358_right := by decide +kernel

private def box27031_5_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram358_left.bind (run row27031Orientation.signs 12 0xa09790a4a97474a0a470a94074a990a7a497a97474a0a470))).map Grid.toRows)
private def box27031_5_gram359_run0 : Option (Grid 12) := box27031_5_gram359_run0Rows.map Grid.ofRows
private theorem box27031_5_gram359_run0_eq : (box27031_5_gram358_left.bind (run row27031Orientation.signs 12 0xa09790a4a97474a0a470a94074a990a7a497a97474a0a470)) = box27031_5_gram359_run0 := by decide +kernel

private theorem box27031_5_gram359_run : box27031_5_gram358_left.bind (run row27031Orientation.signs 12 0xa09790a4a97474a0a470a94074a990a7a497a97474a0a470) = box27031_5_gram359_run0 :=
  box27031_5_gram359_run0_eq

def box27031_5_gram359 : Tree 12 := .close 12 0xa09790a4a97474a0a470a94074a990a7a497a97474a0a470
private theorem box27031_5_gram359_checked : box27031_5_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram358_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram359_run (by decide +kernel)

private def box27031_5_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram358_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_5_gram360_run0 : Option (Grid 12) := box27031_5_gram360_run0Rows.map Grid.ofRows
private theorem box27031_5_gram360_run0_eq : (box27031_5_gram358_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_5_gram360_run0 := by decide +kernel

private theorem box27031_5_gram360_run : box27031_5_gram358_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_5_gram360_run0 :=
  box27031_5_gram360_run0_eq

private def box27031_5_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram360_run0 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram360_left : Option (Grid 12) := box27031_5_gram360_leftRows.map Grid.ofRows
private theorem box27031_5_gram360_left_eq : splitChild? row27031Orientation.signs box27031_5_gram360_run0 0 0 0 10 (7300588832478) false = box27031_5_gram360_left := by decide +kernel

private def box27031_5_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram360_run0 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram360_right : Option (Grid 12) := box27031_5_gram360_rightRows.map Grid.ofRows
private theorem box27031_5_gram360_right_eq : splitChild? row27031Orientation.signs box27031_5_gram360_run0 0 0 0 10 (7300588832478) true = box27031_5_gram360_right := by decide +kernel

private def box27031_5_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram360_left.bind (run row27031Orientation.signs 11 0xa7407420a497429792a1a97142a021a0a270a940a140))).map Grid.toRows)
private def box27031_5_gram361_run0 : Option (Grid 12) := box27031_5_gram361_run0Rows.map Grid.ofRows
private theorem box27031_5_gram361_run0_eq : (box27031_5_gram360_left.bind (run row27031Orientation.signs 11 0xa7407420a497429792a1a97142a021a0a270a940a140)) = box27031_5_gram361_run0 := by decide +kernel

private theorem box27031_5_gram361_run : box27031_5_gram360_left.bind (run row27031Orientation.signs 11 0xa7407420a497429792a1a97142a021a0a270a940a140) = box27031_5_gram361_run0 :=
  box27031_5_gram361_run0_eq

def box27031_5_gram361 : Tree 12 := .close 11 0xa7407420a497429792a1a97142a021a0a270a940a140
private theorem box27031_5_gram361_checked : box27031_5_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram360_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram361_run (by decide +kernel)

private def box27031_5_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram360_right.bind (run row27031Orientation.signs 7 0xa497a940907292a121a0a270a140))).map Grid.toRows)
private def box27031_5_gram362_run0 : Option (Grid 12) := box27031_5_gram362_run0Rows.map Grid.ofRows
private theorem box27031_5_gram362_run0_eq : (box27031_5_gram360_right.bind (run row27031Orientation.signs 7 0xa497a940907292a121a0a270a140)) = box27031_5_gram362_run0 := by decide +kernel

private theorem box27031_5_gram362_run : box27031_5_gram360_right.bind (run row27031Orientation.signs 7 0xa497a940907292a121a0a270a140) = box27031_5_gram362_run0 :=
  box27031_5_gram362_run0_eq

def box27031_5_gram362 : Tree 12 := .close 7 0xa497a940907292a121a0a270a140
private theorem box27031_5_gram362_checked : box27031_5_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram360_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram362_run (by decide +kernel)

def box27031_5_gram360 : Tree 12 := .split 4 0x9041917471407130 0 10 (7300588832478) box27031_5_gram361 box27031_5_gram362
private theorem box27031_5_gram360_checked : box27031_5_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram358_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram360_run box27031_5_gram360_left_eq box27031_5_gram360_right_eq box27031_5_gram361_checked box27031_5_gram362_checked

def box27031_5_gram358 : Tree 12 := .split 4 0x73a0a340a974a470 0 7 (52860299718845) box27031_5_gram359 box27031_5_gram360
private theorem box27031_5_gram358_checked : box27031_5_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram348_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram358_run box27031_5_gram358_left_eq box27031_5_gram358_right_eq box27031_5_gram359_checked box27031_5_gram360_checked

def box27031_5_gram348 : Tree 12 := .split 2 0x73a0a430 4 7 (-159249262494504) box27031_5_gram349 box27031_5_gram358
private theorem box27031_5_gram348_checked : box27031_5_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram347_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram348_run box27031_5_gram348_left_eq box27031_5_gram348_right_eq box27031_5_gram349_checked box27031_5_gram358_checked

private def box27031_5_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram347_right.bind (run row27031Orientation.signs 7 0xa12021303210213073a032a0a430))).map Grid.toRows)
private def box27031_5_gram363_run0 : Option (Grid 12) := box27031_5_gram363_run0Rows.map Grid.ofRows
private theorem box27031_5_gram363_run0_eq : (box27031_5_gram347_right.bind (run row27031Orientation.signs 7 0xa12021303210213073a032a0a430)) = box27031_5_gram363_run0 := by decide +kernel

private theorem box27031_5_gram363_run : box27031_5_gram347_right.bind (run row27031Orientation.signs 7 0xa12021303210213073a032a0a430) = box27031_5_gram363_run0 :=
  box27031_5_gram363_run0_eq

private def box27031_5_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram363_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram363_left : Option (Grid 12) := box27031_5_gram363_leftRows.map Grid.ofRows
private theorem box27031_5_gram363_left_eq : splitChild? row27031Orientation.signs box27031_5_gram363_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram363_left := by decide +kernel

private def box27031_5_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram363_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram363_right : Option (Grid 12) := box27031_5_gram363_rightRows.map Grid.ofRows
private theorem box27031_5_gram363_right_eq : splitChild? row27031Orientation.signs box27031_5_gram363_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram363_right := by decide +kernel

private def box27031_5_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram363_left.bind (run row27031Orientation.signs 28 0x50a4a054a430541050a4a054a450a430541050a4a054a450a430a054541050a4a450541050a4541050a4541050a454a1a140a49742707340))).map Grid.toRows)
private def box27031_5_gram364_run0 : Option (Grid 12) := box27031_5_gram364_run0Rows.map Grid.ofRows
private theorem box27031_5_gram364_run0_eq : (box27031_5_gram363_left.bind (run row27031Orientation.signs 28 0x50a4a054a430541050a4a054a450a430541050a4a054a450a430a054541050a4a450541050a4541050a4541050a454a1a140a49742707340)) = box27031_5_gram364_run0 := by decide +kernel

private theorem box27031_5_gram364_run : box27031_5_gram363_left.bind (run row27031Orientation.signs 28 0x50a4a054a430541050a4a054a450a430541050a4a054a450a430a054541050a4a450541050a4541050a4541050a454a1a140a49742707340) = box27031_5_gram364_run0 :=
  box27031_5_gram364_run0_eq

private def box27031_5_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram364_run0 0 0 0 7 (52860299718845) false).map Grid.toRows)
private def box27031_5_gram364_left : Option (Grid 12) := box27031_5_gram364_leftRows.map Grid.ofRows
private theorem box27031_5_gram364_left_eq : splitChild? row27031Orientation.signs box27031_5_gram364_run0 0 0 0 7 (52860299718845) false = box27031_5_gram364_left := by decide +kernel

private def box27031_5_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram364_run0 0 0 0 7 (52860299718845) true).map Grid.toRows)
private def box27031_5_gram364_right : Option (Grid 12) := box27031_5_gram364_rightRows.map Grid.ofRows
private theorem box27031_5_gram364_right_eq : splitChild? row27031Orientation.signs box27031_5_gram364_run0 0 0 0 7 (52860299718845) true = box27031_5_gram364_right := by decide +kernel

private def box27031_5_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram364_left.bind (run row27031Orientation.signs 30 0xa970a94090a4a974a0549051a470a450541095a450a4a974a054a470a450541050a4a054a470a450541050a49174a0549072a470a450714071305410))).map Grid.toRows)
private def box27031_5_gram365_run0 : Option (Grid 12) := box27031_5_gram365_run0Rows.map Grid.ofRows
private theorem box27031_5_gram365_run0_eq : (box27031_5_gram364_left.bind (run row27031Orientation.signs 30 0xa970a94090a4a974a0549051a470a450541095a450a4a974a054a470a450541050a4a054a470a450541050a49174a0549072a470a450714071305410)) = box27031_5_gram365_run0 := by decide +kernel

private theorem box27031_5_gram365_run : box27031_5_gram364_left.bind (run row27031Orientation.signs 30 0xa970a94090a4a974a0549051a470a450541095a450a4a974a054a470a450541050a4a054a470a450541050a49174a0549072a470a450714071305410) = box27031_5_gram365_run0 :=
  box27031_5_gram365_run0_eq

def box27031_5_gram365 : Tree 12 := .close 30 0xa970a94090a4a974a0549051a470a450541095a450a4a974a054a470a450541050a4a054a470a450541050a49174a0549072a470a450714071305410
private theorem box27031_5_gram365_checked : box27031_5_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram364_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram365_run (by decide +kernel)

private def box27031_5_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram364_right.bind (run row27031Orientation.signs 13 0x541050a4a05442a0a270a450a340a430541090a795a4a974a054))).map Grid.toRows)
private def box27031_5_gram366_run0 : Option (Grid 12) := box27031_5_gram366_run0Rows.map Grid.ofRows
private theorem box27031_5_gram366_run0_eq : (box27031_5_gram364_right.bind (run row27031Orientation.signs 13 0x541050a4a05442a0a270a450a340a430541090a795a4a974a054)) = box27031_5_gram366_run0 := by decide +kernel

private theorem box27031_5_gram366_run : box27031_5_gram364_right.bind (run row27031Orientation.signs 13 0x541050a4a05442a0a270a450a340a430541090a795a4a974a054) = box27031_5_gram366_run0 :=
  box27031_5_gram366_run0_eq

private def box27031_5_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram366_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram366_left : Option (Grid 12) := box27031_5_gram366_leftRows.map Grid.ofRows
private theorem box27031_5_gram366_left_eq : splitChild? row27031Orientation.signs box27031_5_gram366_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram366_left := by decide +kernel

private def box27031_5_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram366_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram366_right : Option (Grid 12) := box27031_5_gram366_rightRows.map Grid.ofRows
private theorem box27031_5_gram366_right_eq : splitChild? row27031Orientation.signs box27031_5_gram366_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram366_right := by decide +kernel

private def box27031_5_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram366_left.bind (run row27031Orientation.signs 7 0x7094907292a790a4a974a054a470))).map Grid.toRows)
private def box27031_5_gram367_run0 : Option (Grid 12) := box27031_5_gram367_run0Rows.map Grid.ofRows
private theorem box27031_5_gram367_run0_eq : (box27031_5_gram366_left.bind (run row27031Orientation.signs 7 0x7094907292a790a4a974a054a470)) = box27031_5_gram367_run0 := by decide +kernel

private theorem box27031_5_gram367_run : box27031_5_gram366_left.bind (run row27031Orientation.signs 7 0x7094907292a790a4a974a054a470) = box27031_5_gram367_run0 :=
  box27031_5_gram367_run0_eq

def box27031_5_gram367 : Tree 12 := .close 7 0x7094907292a790a4a974a054a470
private theorem box27031_5_gram367_checked : box27031_5_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram366_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram367_run (by decide +kernel)

private def box27031_5_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram366_right.bind (run row27031Orientation.signs 9 0x742042979275957475a352a3427075407340))).map Grid.toRows)
private def box27031_5_gram368_run0 : Option (Grid 12) := box27031_5_gram368_run0Rows.map Grid.ofRows
private theorem box27031_5_gram368_run0_eq : (box27031_5_gram366_right.bind (run row27031Orientation.signs 9 0x742042979275957475a352a3427075407340)) = box27031_5_gram368_run0 := by decide +kernel

private theorem box27031_5_gram368_run : box27031_5_gram366_right.bind (run row27031Orientation.signs 9 0x742042979275957475a352a3427075407340) = box27031_5_gram368_run0 :=
  box27031_5_gram368_run0_eq

def box27031_5_gram368 : Tree 12 := .close 9 0x742042979275957475a352a3427075407340
private theorem box27031_5_gram368_checked : box27031_5_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram366_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram368_run (by decide +kernel)

def box27031_5_gram366 : Tree 12 := .split 13 0x541050a4a05442a0a270a450a340a430541090a795a4a974a054 4 7 (-182626880537307) box27031_5_gram367 box27031_5_gram368
private theorem box27031_5_gram366_checked : box27031_5_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram364_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram366_run box27031_5_gram366_left_eq box27031_5_gram366_right_eq box27031_5_gram367_checked box27031_5_gram368_checked

def box27031_5_gram364 : Tree 12 := .split 28 0x50a4a054a430541050a4a054a450a430541050a4a054a450a430a054541050a4a450541050a4541050a4541050a454a1a140a49742707340 0 7 (52860299718845) box27031_5_gram365 box27031_5_gram366
private theorem box27031_5_gram364_checked : box27031_5_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram363_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram364_run box27031_5_gram364_left_eq box27031_5_gram364_right_eq box27031_5_gram365_checked box27031_5_gram366_checked

private theorem box27031_5_gram369_run : box27031_5_gram363_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram363_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram363_right

private def box27031_5_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram363_right 0 0 0 7 (52860299718845) false).map Grid.toRows)
private def box27031_5_gram369_left : Option (Grid 12) := box27031_5_gram369_leftRows.map Grid.ofRows
private theorem box27031_5_gram369_left_eq : splitChild? row27031Orientation.signs box27031_5_gram363_right 0 0 0 7 (52860299718845) false = box27031_5_gram369_left := by decide +kernel

private def box27031_5_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram363_right 0 0 0 7 (52860299718845) true).map Grid.toRows)
private def box27031_5_gram369_right : Option (Grid 12) := box27031_5_gram369_rightRows.map Grid.ofRows
private theorem box27031_5_gram369_right_eq : splitChild? row27031Orientation.signs box27031_5_gram363_right 0 0 0 7 (52860299718845) true = box27031_5_gram369_right := by decide +kernel

private def box27031_5_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram369_left.bind (run row27031Orientation.signs 7 0x50a454a1a14050739072a4707340))).map Grid.toRows)
private def box27031_5_gram370_run0 : Option (Grid 12) := box27031_5_gram370_run0Rows.map Grid.ofRows
private theorem box27031_5_gram370_run0_eq : (box27031_5_gram369_left.bind (run row27031Orientation.signs 7 0x50a454a1a14050739072a4707340)) = box27031_5_gram370_run0 := by decide +kernel

private theorem box27031_5_gram370_run : box27031_5_gram369_left.bind (run row27031Orientation.signs 7 0x50a454a1a14050739072a4707340) = box27031_5_gram370_run0 :=
  box27031_5_gram370_run0_eq

private def box27031_5_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram370_run0 0 0 0 10 (54701719368609) false).map Grid.toRows)
private def box27031_5_gram370_left : Option (Grid 12) := box27031_5_gram370_leftRows.map Grid.ofRows
private theorem box27031_5_gram370_left_eq : splitChild? row27031Orientation.signs box27031_5_gram370_run0 0 0 0 10 (54701719368609) false = box27031_5_gram370_left := by decide +kernel

private def box27031_5_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram370_run0 0 0 0 10 (54701719368609) true).map Grid.toRows)
private def box27031_5_gram370_right : Option (Grid 12) := box27031_5_gram370_rightRows.map Grid.ofRows
private theorem box27031_5_gram370_right_eq : splitChild? row27031Orientation.signs box27031_5_gram370_run0 0 0 0 10 (54701719368609) true = box27031_5_gram370_right := by decide +kernel

private def box27031_5_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram370_left.bind (run row27031Orientation.signs 7 0xa051504154a0a470a140a497a940))).map Grid.toRows)
private def box27031_5_gram371_run0 : Option (Grid 12) := box27031_5_gram371_run0Rows.map Grid.ofRows
private theorem box27031_5_gram371_run0_eq : (box27031_5_gram370_left.bind (run row27031Orientation.signs 7 0xa051504154a0a470a140a497a940)) = box27031_5_gram371_run0 := by decide +kernel

private theorem box27031_5_gram371_run : box27031_5_gram370_left.bind (run row27031Orientation.signs 7 0xa051504154a0a470a140a497a940) = box27031_5_gram371_run0 :=
  box27031_5_gram371_run0_eq

def box27031_5_gram371 : Tree 12 := .close 7 0xa051504154a0a470a140a497a940
private theorem box27031_5_gram371_checked : box27031_5_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram370_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram371_run (by decide +kernel)

private def box27031_5_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram370_right.bind (run row27031Orientation.signs 3 0xa051504154a0))).map Grid.toRows)
private def box27031_5_gram372_run0 : Option (Grid 12) := box27031_5_gram372_run0Rows.map Grid.ofRows
private theorem box27031_5_gram372_run0_eq : (box27031_5_gram370_right.bind (run row27031Orientation.signs 3 0xa051504154a0)) = box27031_5_gram372_run0 := by decide +kernel

private theorem box27031_5_gram372_run : box27031_5_gram370_right.bind (run row27031Orientation.signs 3 0xa051504154a0) = box27031_5_gram372_run0 :=
  box27031_5_gram372_run0_eq

def box27031_5_gram372 : Tree 12 := .close 3 0xa051504154a0
private theorem box27031_5_gram372_checked : box27031_5_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram370_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram372_run (by decide +kernel)

def box27031_5_gram370 : Tree 12 := .split 7 0x50a454a1a14050739072a4707340 0 10 (54701719368609) box27031_5_gram371 box27031_5_gram372
private theorem box27031_5_gram370_checked : box27031_5_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram369_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram370_run box27031_5_gram370_left_eq box27031_5_gram370_right_eq box27031_5_gram371_checked box27031_5_gram372_checked

private def box27031_5_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram369_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_5_gram373_run0 : Option (Grid 12) := box27031_5_gram373_run0Rows.map Grid.ofRows
private theorem box27031_5_gram373_run0_eq : (box27031_5_gram369_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_5_gram373_run0 := by decide +kernel

private theorem box27031_5_gram373_run : box27031_5_gram369_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_5_gram373_run0 :=
  box27031_5_gram373_run0_eq

private def box27031_5_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram373_run0 0 0 0 10 (54701719368609) false).map Grid.toRows)
private def box27031_5_gram373_left : Option (Grid 12) := box27031_5_gram373_leftRows.map Grid.ofRows
private theorem box27031_5_gram373_left_eq : splitChild? row27031Orientation.signs box27031_5_gram373_run0 0 0 0 10 (54701719368609) false = box27031_5_gram373_left := by decide +kernel

private def box27031_5_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram373_run0 0 0 0 10 (54701719368609) true).map Grid.toRows)
private def box27031_5_gram373_right : Option (Grid 12) := box27031_5_gram373_rightRows.map Grid.ofRows
private theorem box27031_5_gram373_right_eq : splitChild? row27031Orientation.signs box27031_5_gram373_run0 0 0 0 10 (54701719368609) true = box27031_5_gram373_right := by decide +kernel

private def box27031_5_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram373_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_5_gram374_run0 : Option (Grid 12) := box27031_5_gram374_run0Rows.map Grid.ofRows
private theorem box27031_5_gram374_run0_eq : (box27031_5_gram373_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_5_gram374_run0 := by decide +kernel

private theorem box27031_5_gram374_run : box27031_5_gram373_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_5_gram374_run0 :=
  box27031_5_gram374_run0_eq

private def box27031_5_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram374_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram374_left : Option (Grid 12) := box27031_5_gram374_leftRows.map Grid.ofRows
private theorem box27031_5_gram374_left_eq : splitChild? row27031Orientation.signs box27031_5_gram374_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram374_left := by decide +kernel

private def box27031_5_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram374_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram374_right : Option (Grid 12) := box27031_5_gram374_rightRows.map Grid.ofRows
private theorem box27031_5_gram374_right_eq : splitChild? row27031Orientation.signs box27031_5_gram374_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram374_right := by decide +kernel

private def box27031_5_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram374_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_5_gram375_run0 : Option (Grid 12) := box27031_5_gram375_run0Rows.map Grid.ofRows
private theorem box27031_5_gram375_run0_eq : (box27031_5_gram374_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_5_gram375_run0 := by decide +kernel

private theorem box27031_5_gram375_run : box27031_5_gram374_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_5_gram375_run0 :=
  box27031_5_gram375_run0_eq

def box27031_5_gram375 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_5_gram375_checked : box27031_5_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram374_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram375_run (by decide +kernel)

private def box27031_5_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_5_gram376_run0 : Option (Grid 12) := box27031_5_gram376_run0Rows.map Grid.ofRows
private theorem box27031_5_gram376_run0_eq : (box27031_5_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_5_gram376_run0 := by decide +kernel

private theorem box27031_5_gram376_run : box27031_5_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_5_gram376_run0 :=
  box27031_5_gram376_run0_eq

def box27031_5_gram376 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_5_gram376_checked : box27031_5_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram374_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram376_run (by decide +kernel)

def box27031_5_gram374 : Tree 12 := .split 1 0xa270 4 7 (-135871644451701) box27031_5_gram375 box27031_5_gram376
private theorem box27031_5_gram374_checked : box27031_5_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram373_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram374_run box27031_5_gram374_left_eq box27031_5_gram374_right_eq box27031_5_gram375_checked box27031_5_gram376_checked

private def box27031_5_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram373_right.bind (run row27031Orientation.signs 25 0x40a550a4541050a4a451a140541050a454a1a4515021a1402130321052a3a451a340a1402130a45132a0a270a140a430a130))).map Grid.toRows)
private def box27031_5_gram377_run0 : Option (Grid 12) := box27031_5_gram377_run0Rows.map Grid.ofRows
private theorem box27031_5_gram377_run0_eq : (box27031_5_gram373_right.bind (run row27031Orientation.signs 25 0x40a550a4541050a4a451a140541050a454a1a4515021a1402130321052a3a451a340a1402130a45132a0a270a140a430a130)) = box27031_5_gram377_run0 := by decide +kernel

private theorem box27031_5_gram377_run : box27031_5_gram373_right.bind (run row27031Orientation.signs 25 0x40a550a4541050a4a451a140541050a454a1a4515021a1402130321052a3a451a340a1402130a45132a0a270a140a430a130) = box27031_5_gram377_run0 :=
  box27031_5_gram377_run0_eq

def box27031_5_gram377 : Tree 12 := .close 25 0x40a550a4541050a4a451a140541050a454a1a4515021a1402130321052a3a451a340a1402130a45132a0a270a140a430a130
private theorem box27031_5_gram377_checked : box27031_5_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram373_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram377_run (by decide +kernel)

def box27031_5_gram373 : Tree 12 := .split 4 0x9041917471407130 0 10 (54701719368609) box27031_5_gram374 box27031_5_gram377
private theorem box27031_5_gram373_checked : box27031_5_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram369_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram373_run box27031_5_gram373_left_eq box27031_5_gram373_right_eq box27031_5_gram374_checked box27031_5_gram377_checked

def box27031_5_gram369 : Tree 12 := .split 0 0x0 0 7 (52860299718845) box27031_5_gram370 box27031_5_gram373
private theorem box27031_5_gram369_checked : box27031_5_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram363_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram369_run box27031_5_gram369_left_eq box27031_5_gram369_right_eq box27031_5_gram370_checked box27031_5_gram373_checked

def box27031_5_gram363 : Tree 12 := .split 7 0xa12021303210213073a032a0a430 4 7 (-159249262494504) box27031_5_gram364 box27031_5_gram369
private theorem box27031_5_gram363_checked : box27031_5_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram347_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram363_run box27031_5_gram363_left_eq box27031_5_gram363_right_eq box27031_5_gram364_checked box27031_5_gram369_checked

def box27031_5_gram347 : Tree 12 := .split 2 0x90727340 0 10 (31001154100544) box27031_5_gram348 box27031_5_gram363
private theorem box27031_5_gram347_checked : box27031_5_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram346_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram347_run box27031_5_gram347_left_eq box27031_5_gram347_right_eq box27031_5_gram348_checked box27031_5_gram363_checked

private theorem box27031_5_gram378_run : box27031_5_gram346_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram346_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram346_right

private def box27031_5_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram346_right 0 0 0 10 (31001154100544) false).map Grid.toRows)
private def box27031_5_gram378_left : Option (Grid 12) := box27031_5_gram378_leftRows.map Grid.ofRows
private theorem box27031_5_gram378_left_eq : splitChild? row27031Orientation.signs box27031_5_gram346_right 0 0 0 10 (31001154100544) false = box27031_5_gram378_left := by decide +kernel

private def box27031_5_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram346_right 0 0 0 10 (31001154100544) true).map Grid.toRows)
private def box27031_5_gram378_right : Option (Grid 12) := box27031_5_gram378_rightRows.map Grid.ofRows
private theorem box27031_5_gram378_right_eq : splitChild? row27031Orientation.signs box27031_5_gram346_right 0 0 0 10 (31001154100544) true = box27031_5_gram378_right := by decide +kernel

private def box27031_5_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram378_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram379_run0 : Option (Grid 12) := box27031_5_gram379_run0Rows.map Grid.ofRows
private theorem box27031_5_gram379_run0_eq : (box27031_5_gram378_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram379_run0 := by decide +kernel

private theorem box27031_5_gram379_run : box27031_5_gram378_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram379_run0 :=
  box27031_5_gram379_run0_eq

private def box27031_5_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram379_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram379_left : Option (Grid 12) := box27031_5_gram379_leftRows.map Grid.ofRows
private theorem box27031_5_gram379_left_eq : splitChild? row27031Orientation.signs box27031_5_gram379_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram379_left := by decide +kernel

private def box27031_5_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram379_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram379_right : Option (Grid 12) := box27031_5_gram379_rightRows.map Grid.ofRows
private theorem box27031_5_gram379_right_eq : splitChild? row27031Orientation.signs box27031_5_gram379_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram379_right := by decide +kernel

private def box27031_5_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram379_left.bind (run row27031Orientation.signs 3 0x42a7a4977194))).map Grid.toRows)
private def box27031_5_gram380_run0 : Option (Grid 12) := box27031_5_gram380_run0Rows.map Grid.ofRows
private theorem box27031_5_gram380_run0_eq : (box27031_5_gram379_left.bind (run row27031Orientation.signs 3 0x42a7a4977194)) = box27031_5_gram380_run0 := by decide +kernel

private theorem box27031_5_gram380_run : box27031_5_gram379_left.bind (run row27031Orientation.signs 3 0x42a7a4977194) = box27031_5_gram380_run0 :=
  box27031_5_gram380_run0_eq

private def box27031_5_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram380_run0 0 0 0 7 (119927407978056) false).map Grid.toRows)
private def box27031_5_gram380_left : Option (Grid 12) := box27031_5_gram380_leftRows.map Grid.ofRows
private theorem box27031_5_gram380_left_eq : splitChild? row27031Orientation.signs box27031_5_gram380_run0 0 0 0 7 (119927407978056) false = box27031_5_gram380_left := by decide +kernel

private def box27031_5_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram380_run0 0 0 0 7 (119927407978056) true).map Grid.toRows)
private def box27031_5_gram380_right : Option (Grid 12) := box27031_5_gram380_rightRows.map Grid.ofRows
private theorem box27031_5_gram380_right_eq : splitChild? row27031Orientation.signs box27031_5_gram380_run0 0 0 0 7 (119927407978056) true = box27031_5_gram380_right := by decide +kernel

private def box27031_5_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram380_left.bind (run row27031Orientation.signs 3 0x917490727140))).map Grid.toRows)
private def box27031_5_gram381_run0 : Option (Grid 12) := box27031_5_gram381_run0Rows.map Grid.ofRows
private theorem box27031_5_gram381_run0_eq : (box27031_5_gram380_left.bind (run row27031Orientation.signs 3 0x917490727140)) = box27031_5_gram381_run0 := by decide +kernel

private theorem box27031_5_gram381_run : box27031_5_gram380_left.bind (run row27031Orientation.signs 3 0x917490727140) = box27031_5_gram381_run0 :=
  box27031_5_gram381_run0_eq

private def box27031_5_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram381_run0 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram381_left : Option (Grid 12) := box27031_5_gram381_leftRows.map Grid.ofRows
private theorem box27031_5_gram381_left_eq : splitChild? row27031Orientation.signs box27031_5_gram381_run0 0 0 0 10 (7300588832478) false = box27031_5_gram381_left := by decide +kernel

private def box27031_5_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram381_run0 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram381_right : Option (Grid 12) := box27031_5_gram381_rightRows.map Grid.ofRows
private theorem box27031_5_gram381_right_eq : splitChild? row27031Orientation.signs box27031_5_gram381_run0 0 0 0 10 (7300588832478) true = box27031_5_gram381_right := by decide +kernel

private def box27031_5_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram381_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_5_gram382_run0 : Option (Grid 12) := box27031_5_gram382_run0Rows.map Grid.ofRows
private theorem box27031_5_gram382_run0_eq : (box27031_5_gram381_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_5_gram382_run0 := by decide +kernel

private theorem box27031_5_gram382_run : box27031_5_gram381_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_5_gram382_run0 :=
  box27031_5_gram382_run0_eq

private def box27031_5_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram382_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram382_left : Option (Grid 12) := box27031_5_gram382_leftRows.map Grid.ofRows
private theorem box27031_5_gram382_left_eq : splitChild? row27031Orientation.signs box27031_5_gram382_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram382_left := by decide +kernel

private def box27031_5_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram382_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram382_right : Option (Grid 12) := box27031_5_gram382_rightRows.map Grid.ofRows
private theorem box27031_5_gram382_right_eq : splitChild? row27031Orientation.signs box27031_5_gram382_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram382_right := by decide +kernel

private def box27031_5_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram382_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470))).map Grid.toRows)
private def box27031_5_gram383_run0 : Option (Grid 12) := box27031_5_gram383_run0Rows.map Grid.ofRows
private theorem box27031_5_gram383_run0_eq : (box27031_5_gram382_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470)) = box27031_5_gram383_run0 := by decide +kernel

private theorem box27031_5_gram383_run : box27031_5_gram382_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470) = box27031_5_gram383_run0 :=
  box27031_5_gram383_run0_eq

def box27031_5_gram383 : Tree 12 := .close 8 0xa094a974907292a790a7a497a974a470
private theorem box27031_5_gram383_checked : box27031_5_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram382_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram383_run (by decide +kernel)

private def box27031_5_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram382_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_5_gram384_run0 : Option (Grid 12) := box27031_5_gram384_run0Rows.map Grid.ofRows
private theorem box27031_5_gram384_run0_eq : (box27031_5_gram382_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140)) = box27031_5_gram384_run0 := by decide +kernel

private theorem box27031_5_gram384_run : box27031_5_gram382_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140) = box27031_5_gram384_run0 :=
  box27031_5_gram384_run0_eq

def box27031_5_gram384 : Tree 12 := .close 8 0xa970a92092a790a4a9749071a4707140
private theorem box27031_5_gram384_checked : box27031_5_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram382_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram384_run (by decide +kernel)

def box27031_5_gram382 : Tree 12 := .split 1 0xa270 4 7 (-182626880537307) box27031_5_gram383 box27031_5_gram384
private theorem box27031_5_gram382_checked : box27031_5_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram381_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram382_run box27031_5_gram382_left_eq box27031_5_gram382_right_eq box27031_5_gram383_checked box27031_5_gram384_checked

private def box27031_5_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram381_right.bind (run row27031Orientation.signs 3 0x9041a270a430))).map Grid.toRows)
private def box27031_5_gram385_run0 : Option (Grid 12) := box27031_5_gram385_run0Rows.map Grid.ofRows
private theorem box27031_5_gram385_run0_eq : (box27031_5_gram381_right.bind (run row27031Orientation.signs 3 0x9041a270a430)) = box27031_5_gram385_run0 := by decide +kernel

private theorem box27031_5_gram385_run : box27031_5_gram381_right.bind (run row27031Orientation.signs 3 0x9041a270a430) = box27031_5_gram385_run0 :=
  box27031_5_gram385_run0_eq

private def box27031_5_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram385_run0 0 0 4 7 (-182626880537307) false).map Grid.toRows)
private def box27031_5_gram385_left : Option (Grid 12) := box27031_5_gram385_leftRows.map Grid.ofRows
private theorem box27031_5_gram385_left_eq : splitChild? row27031Orientation.signs box27031_5_gram385_run0 0 0 4 7 (-182626880537307) false = box27031_5_gram385_left := by decide +kernel

private def box27031_5_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram385_run0 0 0 4 7 (-182626880537307) true).map Grid.toRows)
private def box27031_5_gram385_right : Option (Grid 12) := box27031_5_gram385_rightRows.map Grid.ofRows
private theorem box27031_5_gram385_right_eq : splitChild? row27031Orientation.signs box27031_5_gram385_run0 0 0 4 7 (-182626880537307) true = box27031_5_gram385_right := by decide +kernel

private def box27031_5_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram385_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_5_gram386_run0 : Option (Grid 12) := box27031_5_gram386_run0Rows.map Grid.ofRows
private theorem box27031_5_gram386_run0_eq : (box27031_5_gram385_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_5_gram386_run0 := by decide +kernel

private theorem box27031_5_gram386_run : box27031_5_gram385_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_5_gram386_run0 :=
  box27031_5_gram386_run0_eq

def box27031_5_gram386 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_5_gram386_checked : box27031_5_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram385_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram386_run (by decide +kernel)

private def box27031_5_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram385_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_5_gram387_run0 : Option (Grid 12) := box27031_5_gram387_run0Rows.map Grid.ofRows
private theorem box27031_5_gram387_run0_eq : (box27031_5_gram385_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_5_gram387_run0 := by decide +kernel

private theorem box27031_5_gram387_run : box27031_5_gram385_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_5_gram387_run0 :=
  box27031_5_gram387_run0_eq

def box27031_5_gram387 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_5_gram387_checked : box27031_5_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram385_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram387_run (by decide +kernel)

def box27031_5_gram385 : Tree 12 := .split 3 0x9041a270a430 4 7 (-182626880537307) box27031_5_gram386 box27031_5_gram387
private theorem box27031_5_gram385_checked : box27031_5_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram381_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram385_run box27031_5_gram385_left_eq box27031_5_gram385_right_eq box27031_5_gram386_checked box27031_5_gram387_checked

def box27031_5_gram381 : Tree 12 := .split 3 0x917490727140 0 10 (7300588832478) box27031_5_gram382 box27031_5_gram385
private theorem box27031_5_gram381_checked : box27031_5_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram380_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram381_run box27031_5_gram381_left_eq box27031_5_gram381_right_eq box27031_5_gram382_checked box27031_5_gram385_checked

private def box27031_5_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram380_right.bind (run row27031Orientation.signs 3 0x70a29072a470))).map Grid.toRows)
private def box27031_5_gram388_run0 : Option (Grid 12) := box27031_5_gram388_run0Rows.map Grid.ofRows
private theorem box27031_5_gram388_run0_eq : (box27031_5_gram380_right.bind (run row27031Orientation.signs 3 0x70a29072a470)) = box27031_5_gram388_run0 := by decide +kernel

private theorem box27031_5_gram388_run : box27031_5_gram380_right.bind (run row27031Orientation.signs 3 0x70a29072a470) = box27031_5_gram388_run0 :=
  box27031_5_gram388_run0_eq

private def box27031_5_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram388_run0 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram388_left : Option (Grid 12) := box27031_5_gram388_leftRows.map Grid.ofRows
private theorem box27031_5_gram388_left_eq : splitChild? row27031Orientation.signs box27031_5_gram388_run0 0 0 0 10 (7300588832478) false = box27031_5_gram388_left := by decide +kernel

private def box27031_5_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram388_run0 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram388_right : Option (Grid 12) := box27031_5_gram388_rightRows.map Grid.ofRows
private theorem box27031_5_gram388_right_eq : splitChild? row27031Orientation.signs box27031_5_gram388_run0 0 0 0 10 (7300588832478) true = box27031_5_gram388_right := by decide +kernel

private def box27031_5_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram388_left.bind (run row27031Orientation.signs 13 0xa094907292a09072924090a4a97442a0a470a27090a7a974a430))).map Grid.toRows)
private def box27031_5_gram389_run0 : Option (Grid 12) := box27031_5_gram389_run0Rows.map Grid.ofRows
private theorem box27031_5_gram389_run0_eq : (box27031_5_gram388_left.bind (run row27031Orientation.signs 13 0xa094907292a09072924090a4a97442a0a470a27090a7a974a430)) = box27031_5_gram389_run0 := by decide +kernel

private theorem box27031_5_gram389_run : box27031_5_gram388_left.bind (run row27031Orientation.signs 13 0xa094907292a09072924090a4a97442a0a470a27090a7a974a430) = box27031_5_gram389_run0 :=
  box27031_5_gram389_run0_eq

def box27031_5_gram389 : Tree 12 := .close 13 0xa094907292a09072924090a4a97442a0a470a27090a7a974a430
private theorem box27031_5_gram389_checked : box27031_5_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram388_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram389_run (by decide +kernel)

private def box27031_5_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram388_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430))).map Grid.toRows)
private def box27031_5_gram390_run0 : Option (Grid 12) := box27031_5_gram390_run0Rows.map Grid.ofRows
private theorem box27031_5_gram390_run0_eq : (box27031_5_gram388_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430)) = box27031_5_gram390_run0 := by decide +kernel

private theorem box27031_5_gram390_run : box27031_5_gram388_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430) = box27031_5_gram390_run0 :=
  box27031_5_gram390_run0_eq

def box27031_5_gram390 : Tree 12 := .close 8 0x907292a790a4a97470a2a470a270a430
private theorem box27031_5_gram390_checked : box27031_5_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram388_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram390_run (by decide +kernel)

def box27031_5_gram388 : Tree 12 := .split 3 0x70a29072a470 0 10 (7300588832478) box27031_5_gram389 box27031_5_gram390
private theorem box27031_5_gram388_checked : box27031_5_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram380_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram388_run box27031_5_gram388_left_eq box27031_5_gram388_right_eq box27031_5_gram389_checked box27031_5_gram390_checked

def box27031_5_gram380 : Tree 12 := .split 3 0x42a7a4977194 0 7 (119927407978056) box27031_5_gram381 box27031_5_gram388
private theorem box27031_5_gram380_checked : box27031_5_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram379_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram380_run box27031_5_gram380_left_eq box27031_5_gram380_right_eq box27031_5_gram381_checked box27031_5_gram388_checked

private theorem box27031_5_gram391_run : box27031_5_gram379_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram379_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram379_right

private def box27031_5_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram379_right 0 0 0 7 (119927407978056) false).map Grid.toRows)
private def box27031_5_gram391_left : Option (Grid 12) := box27031_5_gram391_leftRows.map Grid.ofRows
private theorem box27031_5_gram391_left_eq : splitChild? row27031Orientation.signs box27031_5_gram379_right 0 0 0 7 (119927407978056) false = box27031_5_gram391_left := by decide +kernel

private def box27031_5_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram379_right 0 0 0 7 (119927407978056) true).map Grid.toRows)
private def box27031_5_gram391_right : Option (Grid 12) := box27031_5_gram391_rightRows.map Grid.ofRows
private theorem box27031_5_gram391_right_eq : splitChild? row27031Orientation.signs box27031_5_gram379_right 0 0 0 7 (119927407978056) true = box27031_5_gram391_right := by decide +kernel

private def box27031_5_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram391_left.bind (run row27031Orientation.signs 7 0x9041917471407130907273a07340))).map Grid.toRows)
private def box27031_5_gram392_run0 : Option (Grid 12) := box27031_5_gram392_run0Rows.map Grid.ofRows
private theorem box27031_5_gram392_run0_eq : (box27031_5_gram391_left.bind (run row27031Orientation.signs 7 0x9041917471407130907273a07340)) = box27031_5_gram392_run0 := by decide +kernel

private theorem box27031_5_gram392_run : box27031_5_gram391_left.bind (run row27031Orientation.signs 7 0x9041917471407130907273a07340) = box27031_5_gram392_run0 :=
  box27031_5_gram392_run0_eq

private def box27031_5_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram392_run0 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram392_left : Option (Grid 12) := box27031_5_gram392_leftRows.map Grid.ofRows
private theorem box27031_5_gram392_left_eq : splitChild? row27031Orientation.signs box27031_5_gram392_run0 0 0 0 10 (7300588832478) false = box27031_5_gram392_left := by decide +kernel

private def box27031_5_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram392_run0 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram392_right : Option (Grid 12) := box27031_5_gram392_rightRows.map Grid.ofRows
private theorem box27031_5_gram392_right_eq : splitChild? row27031Orientation.signs box27031_5_gram392_run0 0 0 0 10 (7300588832478) true = box27031_5_gram392_right := by decide +kernel

private def box27031_5_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram392_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_5_gram393_run0 : Option (Grid 12) := box27031_5_gram393_run0Rows.map Grid.ofRows
private theorem box27031_5_gram393_run0_eq : (box27031_5_gram392_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270)) = box27031_5_gram393_run0 := by decide +kernel

private theorem box27031_5_gram393_run : box27031_5_gram392_left.bind (run row27031Orientation.signs 9 0x7420429792a1a97121a0a14042a0a470a270) = box27031_5_gram393_run0 :=
  box27031_5_gram393_run0_eq

def box27031_5_gram393 : Tree 12 := .close 9 0x7420429792a1a97121a0a14042a0a470a270
private theorem box27031_5_gram393_checked : box27031_5_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram392_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram393_run (by decide +kernel)

private def box27031_5_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram392_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_5_gram394_run0 : Option (Grid 12) := box27031_5_gram394_run0Rows.map Grid.ofRows
private theorem box27031_5_gram394_run0_eq : (box27031_5_gram392_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_5_gram394_run0 := by decide +kernel

private theorem box27031_5_gram394_run : box27031_5_gram392_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_5_gram394_run0 :=
  box27031_5_gram394_run0_eq

private def box27031_5_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram394_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram394_left : Option (Grid 12) := box27031_5_gram394_leftRows.map Grid.ofRows
private theorem box27031_5_gram394_left_eq : splitChild? row27031Orientation.signs box27031_5_gram394_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram394_left := by decide +kernel

private def box27031_5_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram394_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram394_right : Option (Grid 12) := box27031_5_gram394_rightRows.map Grid.ofRows
private theorem box27031_5_gram394_right_eq : splitChild? row27031Orientation.signs box27031_5_gram394_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram394_right := by decide +kernel

private def box27031_5_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram394_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_5_gram395_run0 : Option (Grid 12) := box27031_5_gram395_run0Rows.map Grid.ofRows
private theorem box27031_5_gram395_run0_eq : (box27031_5_gram394_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470)) = box27031_5_gram395_run0 := by decide +kernel

private theorem box27031_5_gram395_run : box27031_5_gram394_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470) = box27031_5_gram395_run0 :=
  box27031_5_gram395_run0_eq

def box27031_5_gram395 : Tree 12 := .close 6 0x907292a0a97090a4a974a470
private theorem box27031_5_gram395_checked : box27031_5_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram394_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram395_run (by decide +kernel)

private def box27031_5_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram394_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_5_gram396_run0 : Option (Grid 12) := box27031_5_gram396_run0Rows.map Grid.ofRows
private theorem box27031_5_gram396_run0_eq : (box27031_5_gram394_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_5_gram396_run0 := by decide +kernel

private theorem box27031_5_gram396_run : box27031_5_gram394_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_5_gram396_run0 :=
  box27031_5_gram396_run0_eq

def box27031_5_gram396 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_5_gram396_checked : box27031_5_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram394_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram396_run (by decide +kernel)

def box27031_5_gram394 : Tree 12 := .split 1 0xa270 4 7 (-135871644451701) box27031_5_gram395 box27031_5_gram396
private theorem box27031_5_gram394_checked : box27031_5_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram392_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram394_run box27031_5_gram394_left_eq box27031_5_gram394_right_eq box27031_5_gram395_checked box27031_5_gram396_checked

def box27031_5_gram392 : Tree 12 := .split 7 0x9041917471407130907273a07340 0 10 (7300588832478) box27031_5_gram393 box27031_5_gram394
private theorem box27031_5_gram392_checked : box27031_5_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram391_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram392_run box27031_5_gram392_left_eq box27031_5_gram392_right_eq box27031_5_gram393_checked box27031_5_gram394_checked

private def box27031_5_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram391_right.bind (run row27031Orientation.signs 5 0x42303270734070a273a0))).map Grid.toRows)
private def box27031_5_gram397_run0 : Option (Grid 12) := box27031_5_gram397_run0Rows.map Grid.ofRows
private theorem box27031_5_gram397_run0_eq : (box27031_5_gram391_right.bind (run row27031Orientation.signs 5 0x42303270734070a273a0)) = box27031_5_gram397_run0 := by decide +kernel

private theorem box27031_5_gram397_run : box27031_5_gram391_right.bind (run row27031Orientation.signs 5 0x42303270734070a273a0) = box27031_5_gram397_run0 :=
  box27031_5_gram397_run0_eq

private def box27031_5_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram397_run0 0 0 0 10 (7300588832478) false).map Grid.toRows)
private def box27031_5_gram397_left : Option (Grid 12) := box27031_5_gram397_leftRows.map Grid.ofRows
private theorem box27031_5_gram397_left_eq : splitChild? row27031Orientation.signs box27031_5_gram397_run0 0 0 0 10 (7300588832478) false = box27031_5_gram397_left := by decide +kernel

private def box27031_5_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram397_run0 0 0 0 10 (7300588832478) true).map Grid.toRows)
private def box27031_5_gram397_right : Option (Grid 12) := box27031_5_gram397_rightRows.map Grid.ofRows
private theorem box27031_5_gram397_right_eq : splitChild? row27031Orientation.signs box27031_5_gram397_run0 0 0 0 10 (7300588832478) true = box27031_5_gram397_right := by decide +kernel

private def box27031_5_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram397_left.bind (run row27031Orientation.signs 4 0xa270713070a2a270))).map Grid.toRows)
private def box27031_5_gram398_run0 : Option (Grid 12) := box27031_5_gram398_run0Rows.map Grid.ofRows
private theorem box27031_5_gram398_run0_eq : (box27031_5_gram397_left.bind (run row27031Orientation.signs 4 0xa270713070a2a270)) = box27031_5_gram398_run0 := by decide +kernel

private theorem box27031_5_gram398_run : box27031_5_gram397_left.bind (run row27031Orientation.signs 4 0xa270713070a2a270) = box27031_5_gram398_run0 :=
  box27031_5_gram398_run0_eq

private def box27031_5_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram398_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram398_left : Option (Grid 12) := box27031_5_gram398_leftRows.map Grid.ofRows
private theorem box27031_5_gram398_left_eq : splitChild? row27031Orientation.signs box27031_5_gram398_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram398_left := by decide +kernel

private def box27031_5_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram398_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram398_right : Option (Grid 12) := box27031_5_gram398_rightRows.map Grid.ofRows
private theorem box27031_5_gram398_right_eq : splitChild? row27031Orientation.signs box27031_5_gram398_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram398_right := by decide +kernel

private def box27031_5_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram398_left.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470))).map Grid.toRows)
private def box27031_5_gram399_run0 : Option (Grid 12) := box27031_5_gram399_run0Rows.map Grid.ofRows
private theorem box27031_5_gram399_run0_eq : (box27031_5_gram398_left.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470)) = box27031_5_gram399_run0 := by decide +kernel

private theorem box27031_5_gram399_run : box27031_5_gram398_left.bind (run row27031Orientation.signs 5 0x429792a7a97442a0a470) = box27031_5_gram399_run0 :=
  box27031_5_gram399_run0_eq

def box27031_5_gram399 : Tree 12 := .close 5 0x429792a7a97442a0a470
private theorem box27031_5_gram399_checked : box27031_5_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram398_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram399_run (by decide +kernel)

private def box27031_5_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram398_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_5_gram400_run0 : Option (Grid 12) := box27031_5_gram400_run0Rows.map Grid.ofRows
private theorem box27031_5_gram400_run0_eq : (box27031_5_gram398_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_5_gram400_run0 := by decide +kernel

private theorem box27031_5_gram400_run : box27031_5_gram398_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_5_gram400_run0 :=
  box27031_5_gram400_run0_eq

def box27031_5_gram400 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_5_gram400_checked : box27031_5_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram398_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram400_run (by decide +kernel)

def box27031_5_gram398 : Tree 12 := .split 4 0xa270713070a2a270 4 7 (-135871644451701) box27031_5_gram399 box27031_5_gram400
private theorem box27031_5_gram398_checked : box27031_5_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram397_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram398_run box27031_5_gram398_left_eq box27031_5_gram398_right_eq box27031_5_gram399_checked box27031_5_gram400_checked

private def box27031_5_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram397_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_5_gram401_run0 : Option (Grid 12) := box27031_5_gram401_run0Rows.map Grid.ofRows
private theorem box27031_5_gram401_run0_eq : (box27031_5_gram397_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430)) = box27031_5_gram401_run0 := by decide +kernel

private theorem box27031_5_gram401_run : box27031_5_gram397_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430) = box27031_5_gram401_run0 :=
  box27031_5_gram401_run0_eq

def box27031_5_gram401 : Tree 12 := .close 11 0x72407420429792a7a97442a0a470a27070a2a270a430
private theorem box27031_5_gram401_checked : box27031_5_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram397_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram401_run (by decide +kernel)

def box27031_5_gram397 : Tree 12 := .split 5 0x42303270734070a273a0 0 10 (7300588832478) box27031_5_gram398 box27031_5_gram401
private theorem box27031_5_gram397_checked : box27031_5_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram391_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram397_run box27031_5_gram397_left_eq box27031_5_gram397_right_eq box27031_5_gram398_checked box27031_5_gram401_checked

def box27031_5_gram391 : Tree 12 := .split 0 0x0 0 7 (119927407978056) box27031_5_gram392 box27031_5_gram397
private theorem box27031_5_gram391_checked : box27031_5_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram379_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram391_run box27031_5_gram391_left_eq box27031_5_gram391_right_eq box27031_5_gram392_checked box27031_5_gram397_checked

def box27031_5_gram379 : Tree 12 := .split 1 0xa430 4 7 (-159249262494504) box27031_5_gram380 box27031_5_gram391
private theorem box27031_5_gram379_checked : box27031_5_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram378_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram379_run box27031_5_gram379_left_eq box27031_5_gram379_right_eq box27031_5_gram380_checked box27031_5_gram391_checked

private def box27031_5_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram378_right.bind (run row27031Orientation.signs 7 0x713070a2a270734070a273a0a430))).map Grid.toRows)
private def box27031_5_gram402_run0 : Option (Grid 12) := box27031_5_gram402_run0Rows.map Grid.ofRows
private theorem box27031_5_gram402_run0_eq : (box27031_5_gram378_right.bind (run row27031Orientation.signs 7 0x713070a2a270734070a273a0a430)) = box27031_5_gram402_run0 := by decide +kernel

private theorem box27031_5_gram402_run : box27031_5_gram378_right.bind (run row27031Orientation.signs 7 0x713070a2a270734070a273a0a430) = box27031_5_gram402_run0 :=
  box27031_5_gram402_run0_eq

private def box27031_5_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram402_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram402_left : Option (Grid 12) := box27031_5_gram402_leftRows.map Grid.ofRows
private theorem box27031_5_gram402_left_eq : splitChild? row27031Orientation.signs box27031_5_gram402_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram402_left := by decide +kernel

private def box27031_5_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram402_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram402_right : Option (Grid 12) := box27031_5_gram402_rightRows.map Grid.ofRows
private theorem box27031_5_gram402_right_eq : splitChild? row27031Orientation.signs box27031_5_gram402_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram402_right := by decide +kernel

private def box27031_5_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram402_left.bind (run row27031Orientation.signs 12 0xa497a940907292a790a4a273a34090a7a974a47032707340))).map Grid.toRows)
private def box27031_5_gram403_run0 : Option (Grid 12) := box27031_5_gram403_run0Rows.map Grid.ofRows
private theorem box27031_5_gram403_run0_eq : (box27031_5_gram402_left.bind (run row27031Orientation.signs 12 0xa497a940907292a790a4a273a34090a7a974a47032707340)) = box27031_5_gram403_run0 := by decide +kernel

private theorem box27031_5_gram403_run : box27031_5_gram402_left.bind (run row27031Orientation.signs 12 0xa497a940907292a790a4a273a34090a7a974a47032707340) = box27031_5_gram403_run0 :=
  box27031_5_gram403_run0_eq

def box27031_5_gram403 : Tree 12 := .close 12 0xa497a940907292a790a4a273a34090a7a974a47032707340
private theorem box27031_5_gram403_checked : box27031_5_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram402_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram403_run (by decide +kernel)

private def box27031_5_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram402_right.bind (run row27031Orientation.signs 3 0x904191747140))).map Grid.toRows)
private def box27031_5_gram404_run0 : Option (Grid 12) := box27031_5_gram404_run0Rows.map Grid.ofRows
private theorem box27031_5_gram404_run0_eq : (box27031_5_gram402_right.bind (run row27031Orientation.signs 3 0x904191747140)) = box27031_5_gram404_run0 := by decide +kernel

private theorem box27031_5_gram404_run : box27031_5_gram402_right.bind (run row27031Orientation.signs 3 0x904191747140) = box27031_5_gram404_run0 :=
  box27031_5_gram404_run0_eq

private def box27031_5_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram404_run0 0 0 0 10 (54701719368609) false).map Grid.toRows)
private def box27031_5_gram404_left : Option (Grid 12) := box27031_5_gram404_leftRows.map Grid.ofRows
private theorem box27031_5_gram404_left_eq : splitChild? row27031Orientation.signs box27031_5_gram404_run0 0 0 0 10 (54701719368609) false = box27031_5_gram404_left := by decide +kernel

private def box27031_5_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram404_run0 0 0 0 10 (54701719368609) true).map Grid.toRows)
private def box27031_5_gram404_right : Option (Grid 12) := box27031_5_gram404_rightRows.map Grid.ofRows
private theorem box27031_5_gram404_right_eq : splitChild? row27031Orientation.signs box27031_5_gram404_run0 0 0 0 10 (54701719368609) true = box27031_5_gram404_right := by decide +kernel

private def box27031_5_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram404_left.bind (run row27031Orientation.signs 10 0x9341a4709174a270714070a2a27070a2a270a430))).map Grid.toRows)
private def box27031_5_gram405_run0 : Option (Grid 12) := box27031_5_gram405_run0Rows.map Grid.ofRows
private theorem box27031_5_gram405_run0_eq : (box27031_5_gram404_left.bind (run row27031Orientation.signs 10 0x9341a4709174a270714070a2a27070a2a270a430)) = box27031_5_gram405_run0 := by decide +kernel

private theorem box27031_5_gram405_run : box27031_5_gram404_left.bind (run row27031Orientation.signs 10 0x9341a4709174a270714070a2a27070a2a270a430) = box27031_5_gram405_run0 :=
  box27031_5_gram405_run0_eq

private def box27031_5_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram405_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram405_left : Option (Grid 12) := box27031_5_gram405_leftRows.map Grid.ofRows
private theorem box27031_5_gram405_left_eq : splitChild? row27031Orientation.signs box27031_5_gram405_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram405_left := by decide +kernel

private def box27031_5_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram405_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram405_right : Option (Grid 12) := box27031_5_gram405_rightRows.map Grid.ofRows
private theorem box27031_5_gram405_right_eq : splitChild? row27031Orientation.signs box27031_5_gram405_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram405_right := by decide +kernel

private def box27031_5_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram405_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_5_gram406_run0 : Option (Grid 12) := box27031_5_gram406_run0Rows.map Grid.ofRows
private theorem box27031_5_gram406_run0_eq : (box27031_5_gram405_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_5_gram406_run0 := by decide +kernel

private theorem box27031_5_gram406_run : box27031_5_gram405_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_5_gram406_run0 :=
  box27031_5_gram406_run0_eq

def box27031_5_gram406 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_5_gram406_checked : box27031_5_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram405_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram406_run (by decide +kernel)

private def box27031_5_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram405_right.bind (run row27031Orientation.signs 7 0x90749072903192a790a7a9749174))).map Grid.toRows)
private def box27031_5_gram407_run0 : Option (Grid 12) := box27031_5_gram407_run0Rows.map Grid.ofRows
private theorem box27031_5_gram407_run0_eq : (box27031_5_gram405_right.bind (run row27031Orientation.signs 7 0x90749072903192a790a7a9749174)) = box27031_5_gram407_run0 := by decide +kernel

private theorem box27031_5_gram407_run : box27031_5_gram405_right.bind (run row27031Orientation.signs 7 0x90749072903192a790a7a9749174) = box27031_5_gram407_run0 :=
  box27031_5_gram407_run0_eq

def box27031_5_gram407 : Tree 12 := .close 7 0x90749072903192a790a7a9749174
private theorem box27031_5_gram407_checked : box27031_5_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram405_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram407_run (by decide +kernel)

def box27031_5_gram405 : Tree 12 := .split 10 0x9341a4709174a270714070a2a27070a2a270a430 4 7 (-135871644451701) box27031_5_gram406 box27031_5_gram407
private theorem box27031_5_gram405_checked : box27031_5_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram404_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram405_run box27031_5_gram405_left_eq box27031_5_gram405_right_eq box27031_5_gram406_checked box27031_5_gram407_checked

private def box27031_5_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram404_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430))).map Grid.toRows)
private def box27031_5_gram408_run0 : Option (Grid 12) := box27031_5_gram408_run0Rows.map Grid.ofRows
private theorem box27031_5_gram408_run0_eq : (box27031_5_gram404_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430)) = box27031_5_gram408_run0 := by decide +kernel

private theorem box27031_5_gram408_run : box27031_5_gram404_right.bind (run row27031Orientation.signs 10 0x7094907470a2907292a790a4a974a470a270a430) = box27031_5_gram408_run0 :=
  box27031_5_gram408_run0_eq

def box27031_5_gram408 : Tree 12 := .close 10 0x7094907470a2907292a790a4a974a470a270a430
private theorem box27031_5_gram408_checked : box27031_5_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram404_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram408_run (by decide +kernel)

def box27031_5_gram404 : Tree 12 := .split 3 0x904191747140 0 10 (54701719368609) box27031_5_gram405 box27031_5_gram408
private theorem box27031_5_gram404_checked : box27031_5_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram402_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram404_run box27031_5_gram404_left_eq box27031_5_gram404_right_eq box27031_5_gram405_checked box27031_5_gram408_checked

def box27031_5_gram402 : Tree 12 := .split 7 0x713070a2a270734070a273a0a430 4 7 (-159249262494504) box27031_5_gram403 box27031_5_gram404
private theorem box27031_5_gram402_checked : box27031_5_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram378_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram402_run box27031_5_gram402_left_eq box27031_5_gram402_right_eq box27031_5_gram403_checked box27031_5_gram404_checked

def box27031_5_gram378 : Tree 12 := .split 0 0x0 0 10 (31001154100544) box27031_5_gram379 box27031_5_gram402
private theorem box27031_5_gram378_checked : box27031_5_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram346_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram378_run box27031_5_gram378_left_eq box27031_5_gram378_right_eq box27031_5_gram379_checked box27031_5_gram402_checked

def box27031_5_gram346 : Tree 12 := .split 1 0xa497 0 7 (86737045200005) box27031_5_gram347 box27031_5_gram378
theorem box27031_5_gram346_checked : box27031_5_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram345_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram346_run box27031_5_gram346_left_eq box27031_5_gram346_right_eq box27031_5_gram347_checked box27031_5_gram378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
