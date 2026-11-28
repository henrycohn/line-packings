module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

/-! # Gram checks for row 27031 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram345_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_14_gram346_run0 : Option (Grid 12) := box27031_14_gram346_run0Rows.map Grid.ofRows
private theorem box27031_14_gram346_run0_eq : (box27031_14_gram345_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_14_gram346_run0 := by decide +kernel

private theorem box27031_14_gram346_run : box27031_14_gram345_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_14_gram346_run0 :=
  box27031_14_gram346_run0_eq

private def box27031_14_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram346_run0 0 0 0 7 (93778153427565) false).map Grid.toRows)
private def box27031_14_gram346_left : Option (Grid 12) := box27031_14_gram346_leftRows.map Grid.ofRows
private theorem box27031_14_gram346_left_eq : splitChild? row27031Orientation.signs box27031_14_gram346_run0 0 0 0 7 (93778153427565) false = box27031_14_gram346_left := by decide +kernel

private def box27031_14_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram346_run0 0 0 0 7 (93778153427565) true).map Grid.toRows)
private def box27031_14_gram346_right : Option (Grid 12) := box27031_14_gram346_rightRows.map Grid.ofRows
private theorem box27031_14_gram346_right_eq : splitChild? row27031Orientation.signs box27031_14_gram346_run0 0 0 0 7 (93778153427565) true = box27031_14_gram346_right := by decide +kernel

private def box27031_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram346_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_14_gram347_run0 : Option (Grid 12) := box27031_14_gram347_run0Rows.map Grid.ofRows
private theorem box27031_14_gram347_run0_eq : (box27031_14_gram346_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_14_gram347_run0 := by decide +kernel

private theorem box27031_14_gram347_run : box27031_14_gram346_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_14_gram347_run0 :=
  box27031_14_gram347_run0_eq

private def box27031_14_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram347_run0 0 0 0 10 (22973718288039) false).map Grid.toRows)
private def box27031_14_gram347_left : Option (Grid 12) := box27031_14_gram347_leftRows.map Grid.ofRows
private theorem box27031_14_gram347_left_eq : splitChild? row27031Orientation.signs box27031_14_gram347_run0 0 0 0 10 (22973718288039) false = box27031_14_gram347_left := by decide +kernel

private def box27031_14_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram347_run0 0 0 0 10 (22973718288039) true).map Grid.toRows)
private def box27031_14_gram347_right : Option (Grid 12) := box27031_14_gram347_rightRows.map Grid.ofRows
private theorem box27031_14_gram347_right_eq : splitChild? row27031Orientation.signs box27031_14_gram347_run0 0 0 0 10 (22973718288039) true = box27031_14_gram347_right := by decide +kernel

private def box27031_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram347_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_14_gram348_run0 : Option (Grid 12) := box27031_14_gram348_run0Rows.map Grid.ofRows
private theorem box27031_14_gram348_run0_eq : (box27031_14_gram347_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_14_gram348_run0 := by decide +kernel

private theorem box27031_14_gram348_run : box27031_14_gram347_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_14_gram348_run0 :=
  box27031_14_gram348_run0_eq

private def box27031_14_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram348_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram348_left : Option (Grid 12) := box27031_14_gram348_leftRows.map Grid.ofRows
private theorem box27031_14_gram348_left_eq : splitChild? row27031Orientation.signs box27031_14_gram348_run0 0 0 4 7 (-164191656871557) false = box27031_14_gram348_left := by decide +kernel

private def box27031_14_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram348_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram348_right : Option (Grid 12) := box27031_14_gram348_rightRows.map Grid.ofRows
private theorem box27031_14_gram348_right_eq : splitChild? row27031Orientation.signs box27031_14_gram348_run0 0 0 4 7 (-164191656871557) true = box27031_14_gram348_right := by decide +kernel

private def box27031_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram348_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_14_gram349_run0 : Option (Grid 12) := box27031_14_gram349_run0Rows.map Grid.ofRows
private theorem box27031_14_gram349_run0_eq : (box27031_14_gram348_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_14_gram349_run0 := by decide +kernel

private theorem box27031_14_gram349_run : box27031_14_gram348_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_14_gram349_run0 :=
  box27031_14_gram349_run0_eq

private def box27031_14_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram349_run0 0 0 0 7 (61278257843137) false).map Grid.toRows)
private def box27031_14_gram349_left : Option (Grid 12) := box27031_14_gram349_leftRows.map Grid.ofRows
private theorem box27031_14_gram349_left_eq : splitChild? row27031Orientation.signs box27031_14_gram349_run0 0 0 0 7 (61278257843137) false = box27031_14_gram349_left := by decide +kernel

private def box27031_14_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram349_run0 0 0 0 7 (61278257843137) true).map Grid.toRows)
private def box27031_14_gram349_right : Option (Grid 12) := box27031_14_gram349_rightRows.map Grid.ofRows
private theorem box27031_14_gram349_right_eq : splitChild? row27031Orientation.signs box27031_14_gram349_run0 0 0 0 7 (61278257843137) true = box27031_14_gram349_right := by decide +kernel

private def box27031_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram349_left.bind (run row27031Orientation.signs 7 0x904191747140713090a7a4707340))).map Grid.toRows)
private def box27031_14_gram350_run0 : Option (Grid 12) := box27031_14_gram350_run0Rows.map Grid.ofRows
private theorem box27031_14_gram350_run0_eq : (box27031_14_gram349_left.bind (run row27031Orientation.signs 7 0x904191747140713090a7a4707340)) = box27031_14_gram350_run0 := by decide +kernel

private theorem box27031_14_gram350_run : box27031_14_gram349_left.bind (run row27031Orientation.signs 7 0x904191747140713090a7a4707340) = box27031_14_gram350_run0 :=
  box27031_14_gram350_run0_eq

private def box27031_14_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram350_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram350_left : Option (Grid 12) := box27031_14_gram350_leftRows.map Grid.ofRows
private theorem box27031_14_gram350_left_eq : splitChild? row27031Orientation.signs box27031_14_gram350_run0 0 0 0 10 (-256595715016) false = box27031_14_gram350_left := by decide +kernel

private def box27031_14_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram350_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram350_right : Option (Grid 12) := box27031_14_gram350_rightRows.map Grid.ofRows
private theorem box27031_14_gram350_right_eq : splitChild? row27031Orientation.signs box27031_14_gram350_run0 0 0 0 10 (-256595715016) true = box27031_14_gram350_right := by decide +kernel

private def box27031_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram350_left.bind (run row27031Orientation.signs 7 0xa970a94090a790a4a97474a0a470))).map Grid.toRows)
private def box27031_14_gram351_run0 : Option (Grid 12) := box27031_14_gram351_run0Rows.map Grid.ofRows
private theorem box27031_14_gram351_run0_eq : (box27031_14_gram350_left.bind (run row27031Orientation.signs 7 0xa970a94090a790a4a97474a0a470)) = box27031_14_gram351_run0 := by decide +kernel

private theorem box27031_14_gram351_run : box27031_14_gram350_left.bind (run row27031Orientation.signs 7 0xa970a94090a790a4a97474a0a470) = box27031_14_gram351_run0 :=
  box27031_14_gram351_run0_eq

def box27031_14_gram351 : Tree 12 := .close 7 0xa970a94090a790a4a97474a0a470
private theorem box27031_14_gram351_checked : box27031_14_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram350_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram351_run (by decide +kernel)

private theorem box27031_14_gram352_run : box27031_14_gram350_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram350_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram350_right

private def box27031_14_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram350_right 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram352_left : Option (Grid 12) := box27031_14_gram352_leftRows.map Grid.ofRows
private theorem box27031_14_gram352_left_eq : splitChild? row27031Orientation.signs box27031_14_gram350_right 0 0 4 7 (-186760539307032) false = box27031_14_gram352_left := by decide +kernel

private def box27031_14_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram350_right 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram352_right : Option (Grid 12) := box27031_14_gram352_rightRows.map Grid.ofRows
private theorem box27031_14_gram352_right_eq : splitChild? row27031Orientation.signs box27031_14_gram350_right 0 0 4 7 (-186760539307032) true = box27031_14_gram352_right := by decide +kernel

private def box27031_14_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram352_left.bind (run row27031Orientation.signs 7 0x90a790a4a094a970a49790a4a974))).map Grid.toRows)
private def box27031_14_gram353_run0 : Option (Grid 12) := box27031_14_gram353_run0Rows.map Grid.ofRows
private theorem box27031_14_gram353_run0_eq : (box27031_14_gram352_left.bind (run row27031Orientation.signs 7 0x90a790a4a094a970a49790a4a974)) = box27031_14_gram353_run0 := by decide +kernel

private theorem box27031_14_gram353_run : box27031_14_gram352_left.bind (run row27031Orientation.signs 7 0x90a790a4a094a970a49790a4a974) = box27031_14_gram353_run0 :=
  box27031_14_gram353_run0_eq

def box27031_14_gram353 : Tree 12 := .close 7 0x90a790a4a094a970a49790a4a974
private theorem box27031_14_gram353_checked : box27031_14_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram352_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram353_run (by decide +kernel)

private def box27031_14_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram352_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470))).map Grid.toRows)
private def box27031_14_gram354_run0 : Option (Grid 12) := box27031_14_gram354_run0Rows.map Grid.ofRows
private theorem box27031_14_gram354_run0_eq : (box27031_14_gram352_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470)) = box27031_14_gram354_run0 := by decide +kernel

private theorem box27031_14_gram354_run : box27031_14_gram352_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470) = box27031_14_gram354_run0 :=
  box27031_14_gram354_run0_eq

def box27031_14_gram354 : Tree 12 := .close 5 0xa970a94090a4a974a470
private theorem box27031_14_gram354_checked : box27031_14_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram352_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram354_run (by decide +kernel)

def box27031_14_gram352 : Tree 12 := .split 0 0x0 4 7 (-186760539307032) box27031_14_gram353 box27031_14_gram354
private theorem box27031_14_gram352_checked : box27031_14_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram350_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram352_run box27031_14_gram352_left_eq box27031_14_gram352_right_eq box27031_14_gram353_checked box27031_14_gram354_checked

def box27031_14_gram350 : Tree 12 := .split 7 0x904191747140713090a7a4707340 0 10 (-256595715016) box27031_14_gram351 box27031_14_gram352
private theorem box27031_14_gram350_checked : box27031_14_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram349_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram350_run box27031_14_gram350_left_eq box27031_14_gram350_right_eq box27031_14_gram351_checked box27031_14_gram352_checked

private def box27031_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram349_right.bind (run row27031Orientation.signs 1 0x90a7))).map Grid.toRows)
private def box27031_14_gram355_run0 : Option (Grid 12) := box27031_14_gram355_run0Rows.map Grid.ofRows
private theorem box27031_14_gram355_run0_eq : (box27031_14_gram349_right.bind (run row27031Orientation.signs 1 0x90a7)) = box27031_14_gram355_run0 := by decide +kernel

private theorem box27031_14_gram355_run : box27031_14_gram349_right.bind (run row27031Orientation.signs 1 0x90a7) = box27031_14_gram355_run0 :=
  box27031_14_gram355_run0_eq

private def box27031_14_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram355_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram355_left : Option (Grid 12) := box27031_14_gram355_leftRows.map Grid.ofRows
private theorem box27031_14_gram355_left_eq : splitChild? row27031Orientation.signs box27031_14_gram355_run0 0 0 0 10 (-256595715016) false = box27031_14_gram355_left := by decide +kernel

private def box27031_14_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram355_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram355_right : Option (Grid 12) := box27031_14_gram355_rightRows.map Grid.ofRows
private theorem box27031_14_gram355_right_eq : splitChild? row27031Orientation.signs box27031_14_gram355_run0 0 0 0 10 (-256595715016) true = box27031_14_gram355_right := by decide +kernel

private def box27031_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram355_left.bind (run row27031Orientation.signs 2 0xa470a270))).map Grid.toRows)
private def box27031_14_gram356_run0 : Option (Grid 12) := box27031_14_gram356_run0Rows.map Grid.ofRows
private theorem box27031_14_gram356_run0_eq : (box27031_14_gram355_left.bind (run row27031Orientation.signs 2 0xa470a270)) = box27031_14_gram356_run0 := by decide +kernel

private theorem box27031_14_gram356_run : box27031_14_gram355_left.bind (run row27031Orientation.signs 2 0xa470a270) = box27031_14_gram356_run0 :=
  box27031_14_gram356_run0_eq

private def box27031_14_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram356_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram356_left : Option (Grid 12) := box27031_14_gram356_leftRows.map Grid.ofRows
private theorem box27031_14_gram356_left_eq : splitChild? row27031Orientation.signs box27031_14_gram356_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram356_left := by decide +kernel

private def box27031_14_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram356_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram356_right : Option (Grid 12) := box27031_14_gram356_rightRows.map Grid.ofRows
private theorem box27031_14_gram356_right_eq : splitChild? row27031Orientation.signs box27031_14_gram356_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram356_right := by decide +kernel

private def box27031_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram356_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140))).map Grid.toRows)
private def box27031_14_gram357_run0 : Option (Grid 12) := box27031_14_gram357_run0Rows.map Grid.ofRows
private theorem box27031_14_gram357_run0_eq : (box27031_14_gram356_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140)) = box27031_14_gram357_run0 := by decide +kernel

private theorem box27031_14_gram357_run : box27031_14_gram356_left.bind (run row27031Orientation.signs 8 0x907292a090a4a9749041a49791747140) = box27031_14_gram357_run0 :=
  box27031_14_gram357_run0_eq

def box27031_14_gram357 : Tree 12 := .close 8 0x907292a090a4a9749041a49791747140
private theorem box27031_14_gram357_checked : box27031_14_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram356_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram357_run (by decide +kernel)

private def box27031_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram356_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_14_gram358_run0 : Option (Grid 12) := box27031_14_gram358_run0Rows.map Grid.ofRows
private theorem box27031_14_gram358_run0_eq : (box27031_14_gram356_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_14_gram358_run0 := by decide +kernel

private theorem box27031_14_gram358_run : box27031_14_gram356_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_14_gram358_run0 :=
  box27031_14_gram358_run0_eq

def box27031_14_gram358 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_14_gram358_checked : box27031_14_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram356_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram358_run (by decide +kernel)

def box27031_14_gram356 : Tree 12 := .split 2 0xa470a270 4 7 (-186760539307032) box27031_14_gram357 box27031_14_gram358
private theorem box27031_14_gram356_checked : box27031_14_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram355_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram356_run box27031_14_gram356_left_eq box27031_14_gram356_right_eq box27031_14_gram357_checked box27031_14_gram358_checked

private def box27031_14_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram355_right.bind (run row27031Orientation.signs 7 0x90419174713073a0a270a340a430))).map Grid.toRows)
private def box27031_14_gram359_run0 : Option (Grid 12) := box27031_14_gram359_run0Rows.map Grid.ofRows
private theorem box27031_14_gram359_run0_eq : (box27031_14_gram355_right.bind (run row27031Orientation.signs 7 0x90419174713073a0a270a340a430)) = box27031_14_gram359_run0 := by decide +kernel

private theorem box27031_14_gram359_run : box27031_14_gram355_right.bind (run row27031Orientation.signs 7 0x90419174713073a0a270a340a430) = box27031_14_gram359_run0 :=
  box27031_14_gram359_run0_eq

private def box27031_14_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram359_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram359_left : Option (Grid 12) := box27031_14_gram359_leftRows.map Grid.ofRows
private theorem box27031_14_gram359_left_eq : splitChild? row27031Orientation.signs box27031_14_gram359_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram359_left := by decide +kernel

private def box27031_14_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram359_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram359_right : Option (Grid 12) := box27031_14_gram359_rightRows.map Grid.ofRows
private theorem box27031_14_gram359_right_eq : splitChild? row27031Orientation.signs box27031_14_gram359_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram359_right := by decide +kernel

private def box27031_14_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram359_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_14_gram360_run0 : Option (Grid 12) := box27031_14_gram360_run0Rows.map Grid.ofRows
private theorem box27031_14_gram360_run0_eq : (box27031_14_gram359_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470)) = box27031_14_gram360_run0 := by decide +kernel

private theorem box27031_14_gram360_run : box27031_14_gram359_left.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470) = box27031_14_gram360_run0 :=
  box27031_14_gram360_run0_eq

def box27031_14_gram360 : Tree 12 := .close 6 0x907292a0a97090a4a974a470
private theorem box27031_14_gram360_checked : box27031_14_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram359_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram360_run (by decide +kernel)

private def box27031_14_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram359_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_14_gram361_run0 : Option (Grid 12) := box27031_14_gram361_run0Rows.map Grid.ofRows
private theorem box27031_14_gram361_run0_eq : (box27031_14_gram359_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_14_gram361_run0 := by decide +kernel

private theorem box27031_14_gram361_run : box27031_14_gram359_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_14_gram361_run0 :=
  box27031_14_gram361_run0_eq

def box27031_14_gram361 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_14_gram361_checked : box27031_14_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram359_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram361_run (by decide +kernel)

def box27031_14_gram359 : Tree 12 := .split 7 0x90419174713073a0a270a340a430 4 7 (-186760539307032) box27031_14_gram360 box27031_14_gram361
private theorem box27031_14_gram359_checked : box27031_14_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram355_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram359_run box27031_14_gram359_left_eq box27031_14_gram359_right_eq box27031_14_gram360_checked box27031_14_gram361_checked

def box27031_14_gram355 : Tree 12 := .split 1 0x90a7 0 10 (-256595715016) box27031_14_gram356 box27031_14_gram359
private theorem box27031_14_gram355_checked : box27031_14_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram349_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram355_run box27031_14_gram355_left_eq box27031_14_gram355_right_eq box27031_14_gram356_checked box27031_14_gram359_checked

def box27031_14_gram349 : Tree 12 := .split 1 0xa497 0 7 (61278257843137) box27031_14_gram350 box27031_14_gram355
private theorem box27031_14_gram349_checked : box27031_14_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram348_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram349_run box27031_14_gram349_left_eq box27031_14_gram349_right_eq box27031_14_gram350_checked box27031_14_gram355_checked

private theorem box27031_14_gram362_run : box27031_14_gram348_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram348_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram348_right

private def box27031_14_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram348_right 0 0 0 7 (61278257843137) false).map Grid.toRows)
private def box27031_14_gram362_left : Option (Grid 12) := box27031_14_gram362_leftRows.map Grid.ofRows
private theorem box27031_14_gram362_left_eq : splitChild? row27031Orientation.signs box27031_14_gram348_right 0 0 0 7 (61278257843137) false = box27031_14_gram362_left := by decide +kernel

private def box27031_14_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram348_right 0 0 0 7 (61278257843137) true).map Grid.toRows)
private def box27031_14_gram362_right : Option (Grid 12) := box27031_14_gram362_rightRows.map Grid.ofRows
private theorem box27031_14_gram362_right_eq : splitChild? row27031Orientation.signs box27031_14_gram348_right 0 0 0 7 (61278257843137) true = box27031_14_gram362_right := by decide +kernel

private def box27031_14_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram362_left.bind (run row27031Orientation.signs 32 0x32403210429742319270327073402130321074a990a4a9749041a470327073402130321074a99174a47074a9a47074a9a470213074a990a7a974a4703270734071407130))).map Grid.toRows)
private def box27031_14_gram363_run0 : Option (Grid 12) := box27031_14_gram363_run0Rows.map Grid.ofRows
private theorem box27031_14_gram363_run0_eq : (box27031_14_gram362_left.bind (run row27031Orientation.signs 32 0x32403210429742319270327073402130321074a990a4a9749041a470327073402130321074a99174a47074a9a47074a9a470213074a990a7a974a4703270734071407130)) = box27031_14_gram363_run0 := by decide +kernel

private def box27031_14_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram363_run0.bind (run row27031Orientation.signs 2 0x32403210))).map Grid.toRows)
private def box27031_14_gram363_run32 : Option (Grid 12) := box27031_14_gram363_run32Rows.map Grid.ofRows
private theorem box27031_14_gram363_run32_eq : (box27031_14_gram363_run0.bind (run row27031Orientation.signs 2 0x32403210)) = box27031_14_gram363_run32 := by decide +kernel

private theorem box27031_14_gram363_run : box27031_14_gram362_left.bind (run row27031Orientation.signs 34 0x32403210429742319270327073402130321074a990a4a9749041a470327073402130321074a99174a47074a9a47074a9a470213074a990a7a974a4703270734071407130) = box27031_14_gram363_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x32403210429742319270327073402130321074a990a4a9749041a470327073402130321074a99174a47074a9a47074a9a470213074a990a7a974a4703270734071407130 box27031_14_gram363_run0_eq (box27031_14_gram363_run32_eq)

def box27031_14_gram363 : Tree 12 := .close 34 0x32403210429742319270327073402130321074a990a4a9749041a470327073402130321074a99174a47074a9a47074a9a470213074a990a7a974a4703270734071407130
private theorem box27031_14_gram363_checked : box27031_14_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram362_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram363_run (by decide +kernel)

private def box27031_14_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram362_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0))).map Grid.toRows)
private def box27031_14_gram364_run0 : Option (Grid 12) := box27031_14_gram364_run0Rows.map Grid.ofRows
private theorem box27031_14_gram364_run0_eq : (box27031_14_gram362_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0)) = box27031_14_gram364_run0 := by decide +kernel

private theorem box27031_14_gram364_run : box27031_14_gram362_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0) = box27031_14_gram364_run0 :=
  box27031_14_gram364_run0_eq

private def box27031_14_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram364_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram364_left : Option (Grid 12) := box27031_14_gram364_leftRows.map Grid.ofRows
private theorem box27031_14_gram364_left_eq : splitChild? row27031Orientation.signs box27031_14_gram364_run0 0 0 0 10 (-256595715016) false = box27031_14_gram364_left := by decide +kernel

private def box27031_14_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram364_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram364_right : Option (Grid 12) := box27031_14_gram364_rightRows.map Grid.ofRows
private theorem box27031_14_gram364_right_eq : splitChild? row27031Orientation.signs box27031_14_gram364_run0 0 0 0 10 (-256595715016) true = box27031_14_gram364_right := by decide +kernel

private def box27031_14_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram364_left.bind (run row27031Orientation.signs 13 0xa94090a7a497a940907292a1a97121a0a14021a442a0a470a270))).map Grid.toRows)
private def box27031_14_gram365_run0 : Option (Grid 12) := box27031_14_gram365_run0Rows.map Grid.ofRows
private theorem box27031_14_gram365_run0_eq : (box27031_14_gram364_left.bind (run row27031Orientation.signs 13 0xa94090a7a497a940907292a1a97121a0a14021a442a0a470a270)) = box27031_14_gram365_run0 := by decide +kernel

private theorem box27031_14_gram365_run : box27031_14_gram364_left.bind (run row27031Orientation.signs 13 0xa94090a7a497a940907292a1a97121a0a14021a442a0a470a270) = box27031_14_gram365_run0 :=
  box27031_14_gram365_run0_eq

def box27031_14_gram365 : Tree 12 := .close 13 0xa94090a7a497a940907292a1a97121a0a14021a442a0a470a270
private theorem box27031_14_gram365_checked : box27031_14_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram364_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram365_run (by decide +kernel)

private def box27031_14_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram364_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram366_run0 : Option (Grid 12) := box27031_14_gram366_run0Rows.map Grid.ofRows
private theorem box27031_14_gram366_run0_eq : (box27031_14_gram364_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram366_run0 := by decide +kernel

private theorem box27031_14_gram366_run : box27031_14_gram364_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram366_run0 :=
  box27031_14_gram366_run0_eq

private def box27031_14_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram366_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram366_left : Option (Grid 12) := box27031_14_gram366_leftRows.map Grid.ofRows
private theorem box27031_14_gram366_left_eq : splitChild? row27031Orientation.signs box27031_14_gram366_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram366_left := by decide +kernel

private def box27031_14_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram366_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram366_right : Option (Grid 12) := box27031_14_gram366_rightRows.map Grid.ofRows
private theorem box27031_14_gram366_right_eq : splitChild? row27031Orientation.signs box27031_14_gram366_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram366_right := by decide +kernel

private def box27031_14_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram366_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_14_gram367_run0 : Option (Grid 12) := box27031_14_gram367_run0Rows.map Grid.ofRows
private theorem box27031_14_gram367_run0_eq : (box27031_14_gram366_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_14_gram367_run0 := by decide +kernel

private theorem box27031_14_gram367_run : box27031_14_gram366_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_14_gram367_run0 :=
  box27031_14_gram367_run0_eq

def box27031_14_gram367 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_14_gram367_checked : box27031_14_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram366_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram367_run (by decide +kernel)

private def box27031_14_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram366_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_14_gram368_run0 : Option (Grid 12) := box27031_14_gram368_run0Rows.map Grid.ofRows
private theorem box27031_14_gram368_run0_eq : (box27031_14_gram366_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_14_gram368_run0 := by decide +kernel

private theorem box27031_14_gram368_run : box27031_14_gram366_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_14_gram368_run0 :=
  box27031_14_gram368_run0_eq

def box27031_14_gram368 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_14_gram368_checked : box27031_14_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram366_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram368_run (by decide +kernel)

def box27031_14_gram366 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram367 box27031_14_gram368
private theorem box27031_14_gram366_checked : box27031_14_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram364_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram366_run box27031_14_gram366_left_eq box27031_14_gram366_right_eq box27031_14_gram367_checked box27031_14_gram368_checked

def box27031_14_gram364 : Tree 12 := .split 5 0x904191747140713073a0 0 10 (-256595715016) box27031_14_gram365 box27031_14_gram366
private theorem box27031_14_gram364_checked : box27031_14_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram362_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram364_run box27031_14_gram364_left_eq box27031_14_gram364_right_eq box27031_14_gram365_checked box27031_14_gram366_checked

def box27031_14_gram362 : Tree 12 := .split 0 0x0 0 7 (61278257843137) box27031_14_gram363 box27031_14_gram364
private theorem box27031_14_gram362_checked : box27031_14_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram348_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram362_run box27031_14_gram362_left_eq box27031_14_gram362_right_eq box27031_14_gram363_checked box27031_14_gram364_checked

def box27031_14_gram348 : Tree 12 := .split 2 0x73a0a430 4 7 (-164191656871557) box27031_14_gram349 box27031_14_gram362
private theorem box27031_14_gram348_checked : box27031_14_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram347_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram348_run box27031_14_gram348_left_eq box27031_14_gram348_right_eq box27031_14_gram349_checked box27031_14_gram362_checked

private def box27031_14_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram347_right.bind (run row27031Orientation.signs 4 0x42a773a0a430a230))).map Grid.toRows)
private def box27031_14_gram369_run0 : Option (Grid 12) := box27031_14_gram369_run0Rows.map Grid.ofRows
private theorem box27031_14_gram369_run0_eq : (box27031_14_gram347_right.bind (run row27031Orientation.signs 4 0x42a773a0a430a230)) = box27031_14_gram369_run0 := by decide +kernel

private theorem box27031_14_gram369_run : box27031_14_gram347_right.bind (run row27031Orientation.signs 4 0x42a773a0a430a230) = box27031_14_gram369_run0 :=
  box27031_14_gram369_run0_eq

private def box27031_14_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram369_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram369_left : Option (Grid 12) := box27031_14_gram369_leftRows.map Grid.ofRows
private theorem box27031_14_gram369_left_eq : splitChild? row27031Orientation.signs box27031_14_gram369_run0 0 0 4 7 (-164191656871557) false = box27031_14_gram369_left := by decide +kernel

private def box27031_14_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram369_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram369_right : Option (Grid 12) := box27031_14_gram369_rightRows.map Grid.ofRows
private theorem box27031_14_gram369_right_eq : splitChild? row27031Orientation.signs box27031_14_gram369_run0 0 0 4 7 (-164191656871557) true = box27031_14_gram369_right := by decide +kernel

private def box27031_14_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram369_left.bind (run row27031Orientation.signs 3 0x54a1a140a497))).map Grid.toRows)
private def box27031_14_gram370_run0 : Option (Grid 12) := box27031_14_gram370_run0Rows.map Grid.ofRows
private theorem box27031_14_gram370_run0_eq : (box27031_14_gram369_left.bind (run row27031Orientation.signs 3 0x54a1a140a497)) = box27031_14_gram370_run0 := by decide +kernel

private theorem box27031_14_gram370_run : box27031_14_gram369_left.bind (run row27031Orientation.signs 3 0x54a1a140a497) = box27031_14_gram370_run0 :=
  box27031_14_gram370_run0_eq

private def box27031_14_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram370_run0 0 0 0 7 (61278257843137) false).map Grid.toRows)
private def box27031_14_gram370_left : Option (Grid 12) := box27031_14_gram370_leftRows.map Grid.ofRows
private theorem box27031_14_gram370_left_eq : splitChild? row27031Orientation.signs box27031_14_gram370_run0 0 0 0 7 (61278257843137) false = box27031_14_gram370_left := by decide +kernel

private def box27031_14_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram370_run0 0 0 0 7 (61278257843137) true).map Grid.toRows)
private def box27031_14_gram370_right : Option (Grid 12) := box27031_14_gram370_rightRows.map Grid.ofRows
private theorem box27031_14_gram370_right_eq : splitChild? row27031Orientation.signs box27031_14_gram370_run0 0 0 0 7 (61278257843137) true = box27031_14_gram370_right := by decide +kernel

private def box27031_14_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram370_left.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a4917490727130))).map Grid.toRows)
private def box27031_14_gram371_run0 : Option (Grid 12) := box27031_14_gram371_run0Rows.map Grid.ofRows
private theorem box27031_14_gram371_run0_eq : (box27031_14_gram370_left.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a4917490727130)) = box27031_14_gram371_run0 := by decide +kernel

private theorem box27031_14_gram371_run : box27031_14_gram370_left.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a4917490727130) = box27031_14_gram371_run0 :=
  box27031_14_gram371_run0_eq

private def box27031_14_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram371_run0 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram371_left : Option (Grid 12) := box27031_14_gram371_leftRows.map Grid.ofRows
private theorem box27031_14_gram371_left_eq : splitChild? row27031Orientation.signs box27031_14_gram371_run0 0 0 0 10 (46204032291093) false = box27031_14_gram371_left := by decide +kernel

private def box27031_14_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram371_run0 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram371_right : Option (Grid 12) := box27031_14_gram371_rightRows.map Grid.ofRows
private theorem box27031_14_gram371_right_eq : splitChild? row27031Orientation.signs box27031_14_gram371_run0 0 0 0 10 (46204032291093) true = box27031_14_gram371_right := by decide +kernel

private def box27031_14_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram371_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_14_gram372_run0 : Option (Grid 12) := box27031_14_gram372_run0Rows.map Grid.ofRows
private theorem box27031_14_gram372_run0_eq : (box27031_14_gram371_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_14_gram372_run0 := by decide +kernel

private theorem box27031_14_gram372_run : box27031_14_gram371_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_14_gram372_run0 :=
  box27031_14_gram372_run0_eq

private def box27031_14_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram372_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram372_left : Option (Grid 12) := box27031_14_gram372_leftRows.map Grid.ofRows
private theorem box27031_14_gram372_left_eq : splitChild? row27031Orientation.signs box27031_14_gram372_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram372_left := by decide +kernel

private def box27031_14_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram372_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram372_right : Option (Grid 12) := box27031_14_gram372_rightRows.map Grid.ofRows
private theorem box27031_14_gram372_right_eq : splitChild? row27031Orientation.signs box27031_14_gram372_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram372_right := by decide +kernel

private def box27031_14_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram372_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974))).map Grid.toRows)
private def box27031_14_gram373_run0 : Option (Grid 12) := box27031_14_gram373_run0Rows.map Grid.ofRows
private theorem box27031_14_gram373_run0_eq : (box27031_14_gram372_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974)) = box27031_14_gram373_run0 := by decide +kernel

private theorem box27031_14_gram373_run : box27031_14_gram372_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974) = box27031_14_gram373_run0 :=
  box27031_14_gram373_run0_eq

def box27031_14_gram373 : Tree 12 := .close 5 0xa970a940a49790a4a974
private theorem box27031_14_gram373_checked : box27031_14_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram372_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram373_run (by decide +kernel)

private def box27031_14_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram372_right.bind (run row27031Orientation.signs 4 0x749090a4a974a470))).map Grid.toRows)
private def box27031_14_gram374_run0 : Option (Grid 12) := box27031_14_gram374_run0Rows.map Grid.ofRows
private theorem box27031_14_gram374_run0_eq : (box27031_14_gram372_right.bind (run row27031Orientation.signs 4 0x749090a4a974a470)) = box27031_14_gram374_run0 := by decide +kernel

private theorem box27031_14_gram374_run : box27031_14_gram372_right.bind (run row27031Orientation.signs 4 0x749090a4a974a470) = box27031_14_gram374_run0 :=
  box27031_14_gram374_run0_eq

def box27031_14_gram374 : Tree 12 := .close 4 0x749090a4a974a470
private theorem box27031_14_gram374_checked : box27031_14_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram372_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram374_run (by decide +kernel)

def box27031_14_gram372 : Tree 12 := .split 1 0xa430 4 7 (-186760539307032) box27031_14_gram373 box27031_14_gram374
private theorem box27031_14_gram372_checked : box27031_14_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram371_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram372_run box27031_14_gram372_left_eq box27031_14_gram372_right_eq box27031_14_gram373_checked box27031_14_gram374_checked

private def box27031_14_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram371_right.bind (run row27031Orientation.signs 11 0xa490a970a45090a450a4a974a054504154a0a450a430))).map Grid.toRows)
private def box27031_14_gram375_run0 : Option (Grid 12) := box27031_14_gram375_run0Rows.map Grid.ofRows
private theorem box27031_14_gram375_run0_eq : (box27031_14_gram371_right.bind (run row27031Orientation.signs 11 0xa490a970a45090a450a4a974a054504154a0a450a430)) = box27031_14_gram375_run0 := by decide +kernel

private theorem box27031_14_gram375_run : box27031_14_gram371_right.bind (run row27031Orientation.signs 11 0xa490a970a45090a450a4a974a054504154a0a450a430) = box27031_14_gram375_run0 :=
  box27031_14_gram375_run0_eq

def box27031_14_gram375 : Tree 12 := .close 11 0xa490a970a45090a450a4a974a054504154a0a450a430
private theorem box27031_14_gram375_checked : box27031_14_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram371_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram375_run (by decide +kernel)

def box27031_14_gram371 : Tree 12 := .split 12 0x541050a4541050a4541050a49041541050a4917490727130 0 10 (46204032291093) box27031_14_gram372 box27031_14_gram375
private theorem box27031_14_gram371_checked : box27031_14_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram370_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram371_run box27031_14_gram371_left_eq box27031_14_gram371_right_eq box27031_14_gram372_checked box27031_14_gram375_checked

private def box27031_14_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram370_right.bind (run row27031Orientation.signs 8 0x541050a4541050a4541050a4541050a4))).map Grid.toRows)
private def box27031_14_gram376_run0 : Option (Grid 12) := box27031_14_gram376_run0Rows.map Grid.ofRows
private theorem box27031_14_gram376_run0_eq : (box27031_14_gram370_right.bind (run row27031Orientation.signs 8 0x541050a4541050a4541050a4541050a4)) = box27031_14_gram376_run0 := by decide +kernel

private theorem box27031_14_gram376_run : box27031_14_gram370_right.bind (run row27031Orientation.signs 8 0x541050a4541050a4541050a4541050a4) = box27031_14_gram376_run0 :=
  box27031_14_gram376_run0_eq

private def box27031_14_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram376_run0 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram376_left : Option (Grid 12) := box27031_14_gram376_leftRows.map Grid.ofRows
private theorem box27031_14_gram376_left_eq : splitChild? row27031Orientation.signs box27031_14_gram376_run0 0 0 0 10 (46204032291093) false = box27031_14_gram376_left := by decide +kernel

private def box27031_14_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram376_run0 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram376_right : Option (Grid 12) := box27031_14_gram376_rightRows.map Grid.ofRows
private theorem box27031_14_gram376_right_eq : splitChild? row27031Orientation.signs box27031_14_gram376_run0 0 0 0 10 (46204032291093) true = box27031_14_gram376_right := by decide +kernel

private def box27031_14_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram376_left.bind (run row27031Orientation.signs 5 0x90419174713073a0a270))).map Grid.toRows)
private def box27031_14_gram377_run0 : Option (Grid 12) := box27031_14_gram377_run0Rows.map Grid.ofRows
private theorem box27031_14_gram377_run0_eq : (box27031_14_gram376_left.bind (run row27031Orientation.signs 5 0x90419174713073a0a270)) = box27031_14_gram377_run0 := by decide +kernel

private theorem box27031_14_gram377_run : box27031_14_gram376_left.bind (run row27031Orientation.signs 5 0x90419174713073a0a270) = box27031_14_gram377_run0 :=
  box27031_14_gram377_run0_eq

private def box27031_14_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram377_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram377_left : Option (Grid 12) := box27031_14_gram377_leftRows.map Grid.ofRows
private theorem box27031_14_gram377_left_eq : splitChild? row27031Orientation.signs box27031_14_gram377_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram377_left := by decide +kernel

private def box27031_14_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram377_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram377_right : Option (Grid 12) := box27031_14_gram377_rightRows.map Grid.ofRows
private theorem box27031_14_gram377_right_eq : splitChild? row27031Orientation.signs box27031_14_gram377_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram377_right := by decide +kernel

private def box27031_14_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram377_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470))).map Grid.toRows)
private def box27031_14_gram378_run0 : Option (Grid 12) := box27031_14_gram378_run0Rows.map Grid.ofRows
private theorem box27031_14_gram378_run0_eq : (box27031_14_gram377_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470)) = box27031_14_gram378_run0 := by decide +kernel

private theorem box27031_14_gram378_run : box27031_14_gram377_left.bind (run row27031Orientation.signs 6 0xa420429792a4a97442a0a470) = box27031_14_gram378_run0 :=
  box27031_14_gram378_run0_eq

def box27031_14_gram378 : Tree 12 := .close 6 0xa420429792a4a97442a0a470
private theorem box27031_14_gram378_checked : box27031_14_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram377_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram378_run (by decide +kernel)

private def box27031_14_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram377_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_14_gram379_run0 : Option (Grid 12) := box27031_14_gram379_run0Rows.map Grid.ofRows
private theorem box27031_14_gram379_run0_eq : (box27031_14_gram377_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_14_gram379_run0 := by decide +kernel

private theorem box27031_14_gram379_run : box27031_14_gram377_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_14_gram379_run0 :=
  box27031_14_gram379_run0_eq

def box27031_14_gram379 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_14_gram379_checked : box27031_14_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram377_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram379_run (by decide +kernel)

def box27031_14_gram377 : Tree 12 := .split 5 0x90419174713073a0a270 4 7 (-186760539307032) box27031_14_gram378 box27031_14_gram379
private theorem box27031_14_gram377_checked : box27031_14_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram376_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram377_run box27031_14_gram377_left_eq box27031_14_gram377_right_eq box27031_14_gram378_checked box27031_14_gram379_checked

private def box27031_14_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram376_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a470a270a430))).map Grid.toRows)
private def box27031_14_gram380_run0 : Option (Grid 12) := box27031_14_gram380_run0Rows.map Grid.ofRows
private theorem box27031_14_gram380_run0_eq : (box27031_14_gram376_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a470a270a430)) = box27031_14_gram380_run0 := by decide +kernel

private theorem box27031_14_gram380_run : box27031_14_gram376_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a470a270a430) = box27031_14_gram380_run0 :=
  box27031_14_gram380_run0_eq

def box27031_14_gram380 : Tree 12 := .close 11 0xa42042a992a4a974a05474a054a042a0a470a270a430
private theorem box27031_14_gram380_checked : box27031_14_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram376_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram380_run (by decide +kernel)

def box27031_14_gram376 : Tree 12 := .split 8 0x541050a4541050a4541050a4541050a4 0 10 (46204032291093) box27031_14_gram377 box27031_14_gram380
private theorem box27031_14_gram376_checked : box27031_14_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram370_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram376_run box27031_14_gram376_left_eq box27031_14_gram376_right_eq box27031_14_gram377_checked box27031_14_gram380_checked

def box27031_14_gram370 : Tree 12 := .split 3 0x54a1a140a497 0 7 (61278257843137) box27031_14_gram371 box27031_14_gram376
private theorem box27031_14_gram370_checked : box27031_14_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram369_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram370_run box27031_14_gram370_left_eq box27031_14_gram370_right_eq box27031_14_gram371_checked box27031_14_gram376_checked

private theorem box27031_14_gram381_run : box27031_14_gram369_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram369_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram369_right

private def box27031_14_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram369_right 0 0 0 7 (61278257843137) false).map Grid.toRows)
private def box27031_14_gram381_left : Option (Grid 12) := box27031_14_gram381_leftRows.map Grid.ofRows
private theorem box27031_14_gram381_left_eq : splitChild? row27031Orientation.signs box27031_14_gram369_right 0 0 0 7 (61278257843137) false = box27031_14_gram381_left := by decide +kernel

private def box27031_14_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram369_right 0 0 0 7 (61278257843137) true).map Grid.toRows)
private def box27031_14_gram381_right : Option (Grid 12) := box27031_14_gram381_rightRows.map Grid.ofRows
private theorem box27031_14_gram381_right_eq : splitChild? row27031Orientation.signs box27031_14_gram369_right 0 0 0 7 (61278257843137) true = box27031_14_gram381_right := by decide +kernel

private def box27031_14_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram381_left.bind (run row27031Orientation.signs 5 0x90419174907271407130))).map Grid.toRows)
private def box27031_14_gram382_run0 : Option (Grid 12) := box27031_14_gram382_run0Rows.map Grid.ofRows
private theorem box27031_14_gram382_run0_eq : (box27031_14_gram381_left.bind (run row27031Orientation.signs 5 0x90419174907271407130)) = box27031_14_gram382_run0 := by decide +kernel

private theorem box27031_14_gram382_run : box27031_14_gram381_left.bind (run row27031Orientation.signs 5 0x90419174907271407130) = box27031_14_gram382_run0 :=
  box27031_14_gram382_run0_eq

private def box27031_14_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram382_run0 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram382_left : Option (Grid 12) := box27031_14_gram382_leftRows.map Grid.ofRows
private theorem box27031_14_gram382_left_eq : splitChild? row27031Orientation.signs box27031_14_gram382_run0 0 0 0 10 (46204032291093) false = box27031_14_gram382_left := by decide +kernel

private def box27031_14_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram382_run0 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram382_right : Option (Grid 12) := box27031_14_gram382_rightRows.map Grid.ofRows
private theorem box27031_14_gram382_right_eq : splitChild? row27031Orientation.signs box27031_14_gram382_run0 0 0 0 10 (46204032291093) true = box27031_14_gram382_right := by decide +kernel

private def box27031_14_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram382_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram383_run0 : Option (Grid 12) := box27031_14_gram383_run0Rows.map Grid.ofRows
private theorem box27031_14_gram383_run0_eq : (box27031_14_gram382_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram383_run0 := by decide +kernel

private theorem box27031_14_gram383_run : box27031_14_gram382_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram383_run0 :=
  box27031_14_gram383_run0_eq

private def box27031_14_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram383_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram383_left : Option (Grid 12) := box27031_14_gram383_leftRows.map Grid.ofRows
private theorem box27031_14_gram383_left_eq : splitChild? row27031Orientation.signs box27031_14_gram383_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram383_left := by decide +kernel

private def box27031_14_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram383_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram383_right : Option (Grid 12) := box27031_14_gram383_rightRows.map Grid.ofRows
private theorem box27031_14_gram383_right_eq : splitChild? row27031Orientation.signs box27031_14_gram383_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram383_right := by decide +kernel

private def box27031_14_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram383_left.bind (run row27031Orientation.signs 11 0x90a790a470949072a970a470709490749041a4979174))).map Grid.toRows)
private def box27031_14_gram384_run0 : Option (Grid 12) := box27031_14_gram384_run0Rows.map Grid.ofRows
private theorem box27031_14_gram384_run0_eq : (box27031_14_gram383_left.bind (run row27031Orientation.signs 11 0x90a790a470949072a970a470709490749041a4979174)) = box27031_14_gram384_run0 := by decide +kernel

private theorem box27031_14_gram384_run : box27031_14_gram383_left.bind (run row27031Orientation.signs 11 0x90a790a470949072a970a470709490749041a4979174) = box27031_14_gram384_run0 :=
  box27031_14_gram384_run0_eq

def box27031_14_gram384 : Tree 12 := .close 11 0x90a790a470949072a970a470709490749041a4979174
private theorem box27031_14_gram384_checked : box27031_14_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram383_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram384_run (by decide +kernel)

private def box27031_14_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram383_right.bind (run row27031Orientation.signs 17 0x423032104297329793a492a49341a9709270a340213090a4a97442a0a47032707340))).map Grid.toRows)
private def box27031_14_gram385_run0 : Option (Grid 12) := box27031_14_gram385_run0Rows.map Grid.ofRows
private theorem box27031_14_gram385_run0_eq : (box27031_14_gram383_right.bind (run row27031Orientation.signs 17 0x423032104297329793a492a49341a9709270a340213090a4a97442a0a47032707340)) = box27031_14_gram385_run0 := by decide +kernel

private theorem box27031_14_gram385_run : box27031_14_gram383_right.bind (run row27031Orientation.signs 17 0x423032104297329793a492a49341a9709270a340213090a4a97442a0a47032707340) = box27031_14_gram385_run0 :=
  box27031_14_gram385_run0_eq

def box27031_14_gram385 : Tree 12 := .close 17 0x423032104297329793a492a49341a9709270a340213090a4a97442a0a47032707340
private theorem box27031_14_gram385_checked : box27031_14_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram383_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram385_run (by decide +kernel)

def box27031_14_gram383 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram384 box27031_14_gram385
private theorem box27031_14_gram383_checked : box27031_14_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram382_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram383_run box27031_14_gram383_left_eq box27031_14_gram383_right_eq box27031_14_gram384_checked box27031_14_gram385_checked

private def box27031_14_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram382_right.bind (run row27031Orientation.signs 5 0x4231a2303210213032a0))).map Grid.toRows)
private def box27031_14_gram386_run0 : Option (Grid 12) := box27031_14_gram386_run0Rows.map Grid.ofRows
private theorem box27031_14_gram386_run0_eq : (box27031_14_gram382_right.bind (run row27031Orientation.signs 5 0x4231a2303210213032a0)) = box27031_14_gram386_run0 := by decide +kernel

private theorem box27031_14_gram386_run : box27031_14_gram382_right.bind (run row27031Orientation.signs 5 0x4231a2303210213032a0) = box27031_14_gram386_run0 :=
  box27031_14_gram386_run0_eq

private def box27031_14_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram386_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram386_left : Option (Grid 12) := box27031_14_gram386_leftRows.map Grid.ofRows
private theorem box27031_14_gram386_left_eq : splitChild? row27031Orientation.signs box27031_14_gram386_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram386_left := by decide +kernel

private def box27031_14_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram386_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram386_right : Option (Grid 12) := box27031_14_gram386_rightRows.map Grid.ofRows
private theorem box27031_14_gram386_right_eq : splitChild? row27031Orientation.signs box27031_14_gram386_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram386_right := by decide +kernel

private def box27031_14_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram386_left.bind (run row27031Orientation.signs 10 0x32404230429792a4a9709270a49790a4a974a470))).map Grid.toRows)
private def box27031_14_gram387_run0 : Option (Grid 12) := box27031_14_gram387_run0Rows.map Grid.ofRows
private theorem box27031_14_gram387_run0_eq : (box27031_14_gram386_left.bind (run row27031Orientation.signs 10 0x32404230429792a4a9709270a49790a4a974a470)) = box27031_14_gram387_run0 := by decide +kernel

private theorem box27031_14_gram387_run : box27031_14_gram386_left.bind (run row27031Orientation.signs 10 0x32404230429792a4a9709270a49790a4a974a470) = box27031_14_gram387_run0 :=
  box27031_14_gram387_run0_eq

def box27031_14_gram387 : Tree 12 := .close 10 0x32404230429792a4a9709270a49790a4a974a470
private theorem box27031_14_gram387_checked : box27031_14_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram386_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram387_run (by decide +kernel)

private def box27031_14_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram386_right.bind (run row27031Orientation.signs 10 0x40a5a451504154a0a140541050a45471a4707140))).map Grid.toRows)
private def box27031_14_gram388_run0 : Option (Grid 12) := box27031_14_gram388_run0Rows.map Grid.ofRows
private theorem box27031_14_gram388_run0_eq : (box27031_14_gram386_right.bind (run row27031Orientation.signs 10 0x40a5a451504154a0a140541050a45471a4707140)) = box27031_14_gram388_run0 := by decide +kernel

private theorem box27031_14_gram388_run : box27031_14_gram386_right.bind (run row27031Orientation.signs 10 0x40a5a451504154a0a140541050a45471a4707140) = box27031_14_gram388_run0 :=
  box27031_14_gram388_run0_eq

def box27031_14_gram388 : Tree 12 := .close 10 0x40a5a451504154a0a140541050a45471a4707140
private theorem box27031_14_gram388_checked : box27031_14_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram386_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram388_run (by decide +kernel)

def box27031_14_gram386 : Tree 12 := .split 5 0x4231a2303210213032a0 4 7 (-141622774436083) box27031_14_gram387 box27031_14_gram388
private theorem box27031_14_gram386_checked : box27031_14_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram382_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram386_run box27031_14_gram386_left_eq box27031_14_gram386_right_eq box27031_14_gram387_checked box27031_14_gram388_checked

def box27031_14_gram382 : Tree 12 := .split 5 0x90419174907271407130 0 10 (46204032291093) box27031_14_gram383 box27031_14_gram386
private theorem box27031_14_gram382_checked : box27031_14_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram381_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram382_run box27031_14_gram382_left_eq box27031_14_gram382_right_eq box27031_14_gram383_checked box27031_14_gram386_checked

private def box27031_14_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram381_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_14_gram389_run0 : Option (Grid 12) := box27031_14_gram389_run0Rows.map Grid.ofRows
private theorem box27031_14_gram389_run0_eq : (box27031_14_gram381_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_14_gram389_run0 := by decide +kernel

private theorem box27031_14_gram389_run : box27031_14_gram381_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_14_gram389_run0 :=
  box27031_14_gram389_run0_eq

private def box27031_14_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram389_run0 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram389_left : Option (Grid 12) := box27031_14_gram389_leftRows.map Grid.ofRows
private theorem box27031_14_gram389_left_eq : splitChild? row27031Orientation.signs box27031_14_gram389_run0 0 0 0 10 (46204032291093) false = box27031_14_gram389_left := by decide +kernel

private def box27031_14_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram389_run0 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram389_right : Option (Grid 12) := box27031_14_gram389_rightRows.map Grid.ofRows
private theorem box27031_14_gram389_right_eq : splitChild? row27031Orientation.signs box27031_14_gram389_run0 0 0 0 10 (46204032291093) true = box27031_14_gram389_right := by decide +kernel

private def box27031_14_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram389_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram390_run0 : Option (Grid 12) := box27031_14_gram390_run0Rows.map Grid.ofRows
private theorem box27031_14_gram390_run0_eq : (box27031_14_gram389_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram390_run0 := by decide +kernel

private theorem box27031_14_gram390_run : box27031_14_gram389_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram390_run0 :=
  box27031_14_gram390_run0_eq

private def box27031_14_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram390_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram390_left : Option (Grid 12) := box27031_14_gram390_leftRows.map Grid.ofRows
private theorem box27031_14_gram390_left_eq : splitChild? row27031Orientation.signs box27031_14_gram390_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram390_left := by decide +kernel

private def box27031_14_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram390_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram390_right : Option (Grid 12) := box27031_14_gram390_rightRows.map Grid.ofRows
private theorem box27031_14_gram390_right_eq : splitChild? row27031Orientation.signs box27031_14_gram390_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram390_right := by decide +kernel

private def box27031_14_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram390_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470))).map Grid.toRows)
private def box27031_14_gram391_run0 : Option (Grid 12) := box27031_14_gram391_run0Rows.map Grid.ofRows
private theorem box27031_14_gram391_run0_eq : (box27031_14_gram390_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470)) = box27031_14_gram391_run0 := by decide +kernel

private theorem box27031_14_gram391_run : box27031_14_gram390_left.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470) = box27031_14_gram391_run0 :=
  box27031_14_gram391_run0_eq

def box27031_14_gram391 : Tree 12 := .close 8 0x9074907292a0a97092a790a4a974a470
private theorem box27031_14_gram391_checked : box27031_14_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram390_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram391_run (by decide +kernel)

private def box27031_14_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram390_right.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470))).map Grid.toRows)
private def box27031_14_gram392_run0 : Option (Grid 12) := box27031_14_gram392_run0Rows.map Grid.ofRows
private theorem box27031_14_gram392_run0_eq : (box27031_14_gram390_right.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470)) = box27031_14_gram392_run0 := by decide +kernel

private theorem box27031_14_gram392_run : box27031_14_gram390_right.bind (run row27031Orientation.signs 8 0x9074907292a0a97092a790a4a974a470) = box27031_14_gram392_run0 :=
  box27031_14_gram392_run0_eq

def box27031_14_gram392 : Tree 12 := .close 8 0x9074907292a0a97092a790a4a974a470
private theorem box27031_14_gram392_checked : box27031_14_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram390_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram392_run (by decide +kernel)

def box27031_14_gram390 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram391 box27031_14_gram392
private theorem box27031_14_gram390_checked : box27031_14_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram389_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram390_run box27031_14_gram390_left_eq box27031_14_gram390_right_eq box27031_14_gram391_checked box27031_14_gram392_checked

private def box27031_14_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram389_right.bind (run row27031Orientation.signs 6 0x92a7a97442a0a470a270a430))).map Grid.toRows)
private def box27031_14_gram393_run0 : Option (Grid 12) := box27031_14_gram393_run0Rows.map Grid.ofRows
private theorem box27031_14_gram393_run0_eq : (box27031_14_gram389_right.bind (run row27031Orientation.signs 6 0x92a7a97442a0a470a270a430)) = box27031_14_gram393_run0 := by decide +kernel

private theorem box27031_14_gram393_run : box27031_14_gram389_right.bind (run row27031Orientation.signs 6 0x92a7a97442a0a470a270a430) = box27031_14_gram393_run0 :=
  box27031_14_gram393_run0_eq

private def box27031_14_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram393_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram393_left : Option (Grid 12) := box27031_14_gram393_leftRows.map Grid.ofRows
private theorem box27031_14_gram393_left_eq : splitChild? row27031Orientation.signs box27031_14_gram393_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram393_left := by decide +kernel

private def box27031_14_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram393_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram393_right : Option (Grid 12) := box27031_14_gram393_rightRows.map Grid.ofRows
private theorem box27031_14_gram393_right_eq : splitChild? row27031Orientation.signs box27031_14_gram393_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram393_right := by decide +kernel

private def box27031_14_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram393_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270))).map Grid.toRows)
private def box27031_14_gram394_run0 : Option (Grid 12) := box27031_14_gram394_run0Rows.map Grid.ofRows
private theorem box27031_14_gram394_run0_eq : (box27031_14_gram393_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270)) = box27031_14_gram394_run0 := by decide +kernel

private theorem box27031_14_gram394_run : box27031_14_gram393_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270) = box27031_14_gram394_run0 :=
  box27031_14_gram394_run0_eq

def box27031_14_gram394 : Tree 12 := .close 5 0x429792a4a974a4704270
private theorem box27031_14_gram394_checked : box27031_14_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram393_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram394_run (by decide +kernel)

private def box27031_14_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram393_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974))).map Grid.toRows)
private def box27031_14_gram395_run0 : Option (Grid 12) := box27031_14_gram395_run0Rows.map Grid.ofRows
private theorem box27031_14_gram395_run0_eq : (box27031_14_gram393_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974)) = box27031_14_gram395_run0 := by decide +kernel

private theorem box27031_14_gram395_run : box27031_14_gram393_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974) = box27031_14_gram395_run0 :=
  box27031_14_gram395_run0_eq

def box27031_14_gram395 : Tree 12 := .close 5 0x9074907292a790a4a974
private theorem box27031_14_gram395_checked : box27031_14_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram393_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram395_run (by decide +kernel)

def box27031_14_gram393 : Tree 12 := .split 6 0x92a7a97442a0a470a270a430 4 7 (-141622774436083) box27031_14_gram394 box27031_14_gram395
private theorem box27031_14_gram393_checked : box27031_14_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram389_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram393_run box27031_14_gram393_left_eq box27031_14_gram393_right_eq box27031_14_gram394_checked box27031_14_gram395_checked

def box27031_14_gram389 : Tree 12 := .split 4 0x9041917471407130 0 10 (46204032291093) box27031_14_gram390 box27031_14_gram393
private theorem box27031_14_gram389_checked : box27031_14_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram381_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram389_run box27031_14_gram389_left_eq box27031_14_gram389_right_eq box27031_14_gram390_checked box27031_14_gram393_checked

def box27031_14_gram381 : Tree 12 := .split 0 0x0 0 7 (61278257843137) box27031_14_gram382 box27031_14_gram389
private theorem box27031_14_gram381_checked : box27031_14_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram369_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram381_run box27031_14_gram381_left_eq box27031_14_gram381_right_eq box27031_14_gram382_checked box27031_14_gram389_checked

def box27031_14_gram369 : Tree 12 := .split 4 0x42a773a0a430a230 4 7 (-164191656871557) box27031_14_gram370 box27031_14_gram381
private theorem box27031_14_gram369_checked : box27031_14_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram347_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram369_run box27031_14_gram369_left_eq box27031_14_gram369_right_eq box27031_14_gram370_checked box27031_14_gram381_checked

def box27031_14_gram347 : Tree 12 := .split 2 0x90727340 0 10 (22973718288039) box27031_14_gram348 box27031_14_gram369
private theorem box27031_14_gram347_checked : box27031_14_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram346_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram347_run box27031_14_gram347_left_eq box27031_14_gram347_right_eq box27031_14_gram348_checked box27031_14_gram369_checked

private theorem box27031_14_gram396_run : box27031_14_gram346_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram346_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram346_right

private def box27031_14_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram346_right 0 0 0 10 (22973718288039) false).map Grid.toRows)
private def box27031_14_gram396_left : Option (Grid 12) := box27031_14_gram396_leftRows.map Grid.ofRows
private theorem box27031_14_gram396_left_eq : splitChild? row27031Orientation.signs box27031_14_gram346_right 0 0 0 10 (22973718288039) false = box27031_14_gram396_left := by decide +kernel

private def box27031_14_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram346_right 0 0 0 10 (22973718288039) true).map Grid.toRows)
private def box27031_14_gram396_right : Option (Grid 12) := box27031_14_gram396_rightRows.map Grid.ofRows
private theorem box27031_14_gram396_right_eq : splitChild? row27031Orientation.signs box27031_14_gram346_right 0 0 0 10 (22973718288039) true = box27031_14_gram396_right := by decide +kernel

private def box27031_14_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram396_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_14_gram397_run0 : Option (Grid 12) := box27031_14_gram397_run0Rows.map Grid.ofRows
private theorem box27031_14_gram397_run0_eq : (box27031_14_gram396_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_14_gram397_run0 := by decide +kernel

private theorem box27031_14_gram397_run : box27031_14_gram396_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_14_gram397_run0 :=
  box27031_14_gram397_run0_eq

private def box27031_14_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram397_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram397_left : Option (Grid 12) := box27031_14_gram397_leftRows.map Grid.ofRows
private theorem box27031_14_gram397_left_eq : splitChild? row27031Orientation.signs box27031_14_gram397_run0 0 0 4 7 (-164191656871557) false = box27031_14_gram397_left := by decide +kernel

private def box27031_14_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram397_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram397_right : Option (Grid 12) := box27031_14_gram397_rightRows.map Grid.ofRows
private theorem box27031_14_gram397_right_eq : splitChild? row27031Orientation.signs box27031_14_gram397_run0 0 0 4 7 (-164191656871557) true = box27031_14_gram397_right := by decide +kernel

private def box27031_14_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram397_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_14_gram398_run0 : Option (Grid 12) := box27031_14_gram398_run0Rows.map Grid.ofRows
private theorem box27031_14_gram398_run0_eq : (box27031_14_gram397_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_14_gram398_run0 := by decide +kernel

private theorem box27031_14_gram398_run : box27031_14_gram397_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_14_gram398_run0 :=
  box27031_14_gram398_run0_eq

private def box27031_14_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram398_run0 0 0 0 7 (125737717987946) false).map Grid.toRows)
private def box27031_14_gram398_left : Option (Grid 12) := box27031_14_gram398_leftRows.map Grid.ofRows
private theorem box27031_14_gram398_left_eq : splitChild? row27031Orientation.signs box27031_14_gram398_run0 0 0 0 7 (125737717987946) false = box27031_14_gram398_left := by decide +kernel

private def box27031_14_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram398_run0 0 0 0 7 (125737717987946) true).map Grid.toRows)
private def box27031_14_gram398_right : Option (Grid 12) := box27031_14_gram398_rightRows.map Grid.ofRows
private theorem box27031_14_gram398_right_eq : splitChild? row27031Orientation.signs box27031_14_gram398_run0 0 0 0 7 (125737717987946) true = box27031_14_gram398_right := by decide +kernel

private def box27031_14_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram398_left.bind (run row27031Orientation.signs 3 0x917490727140))).map Grid.toRows)
private def box27031_14_gram399_run0 : Option (Grid 12) := box27031_14_gram399_run0Rows.map Grid.ofRows
private theorem box27031_14_gram399_run0_eq : (box27031_14_gram398_left.bind (run row27031Orientation.signs 3 0x917490727140)) = box27031_14_gram399_run0 := by decide +kernel

private theorem box27031_14_gram399_run : box27031_14_gram398_left.bind (run row27031Orientation.signs 3 0x917490727140) = box27031_14_gram399_run0 :=
  box27031_14_gram399_run0_eq

private def box27031_14_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram399_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram399_left : Option (Grid 12) := box27031_14_gram399_leftRows.map Grid.ofRows
private theorem box27031_14_gram399_left_eq : splitChild? row27031Orientation.signs box27031_14_gram399_run0 0 0 0 10 (-256595715016) false = box27031_14_gram399_left := by decide +kernel

private def box27031_14_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram399_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram399_right : Option (Grid 12) := box27031_14_gram399_rightRows.map Grid.ofRows
private theorem box27031_14_gram399_right_eq : splitChild? row27031Orientation.signs box27031_14_gram399_run0 0 0 0 10 (-256595715016) true = box27031_14_gram399_right := by decide +kernel

private def box27031_14_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram399_left.bind (run row27031Orientation.signs 3 0x90a7a270a430))).map Grid.toRows)
private def box27031_14_gram400_run0 : Option (Grid 12) := box27031_14_gram400_run0Rows.map Grid.ofRows
private theorem box27031_14_gram400_run0_eq : (box27031_14_gram399_left.bind (run row27031Orientation.signs 3 0x90a7a270a430)) = box27031_14_gram400_run0 := by decide +kernel

private theorem box27031_14_gram400_run : box27031_14_gram399_left.bind (run row27031Orientation.signs 3 0x90a7a270a430) = box27031_14_gram400_run0 :=
  box27031_14_gram400_run0_eq

private def box27031_14_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram400_run0 0 0 4 7 (-186760539307032) false).map Grid.toRows)
private def box27031_14_gram400_left : Option (Grid 12) := box27031_14_gram400_leftRows.map Grid.ofRows
private theorem box27031_14_gram400_left_eq : splitChild? row27031Orientation.signs box27031_14_gram400_run0 0 0 4 7 (-186760539307032) false = box27031_14_gram400_left := by decide +kernel

private def box27031_14_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram400_run0 0 0 4 7 (-186760539307032) true).map Grid.toRows)
private def box27031_14_gram400_right : Option (Grid 12) := box27031_14_gram400_rightRows.map Grid.ofRows
private theorem box27031_14_gram400_right_eq : splitChild? row27031Orientation.signs box27031_14_gram400_run0 0 0 4 7 (-186760539307032) true = box27031_14_gram400_right := by decide +kernel

private def box27031_14_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram400_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470))).map Grid.toRows)
private def box27031_14_gram401_run0 : Option (Grid 12) := box27031_14_gram401_run0Rows.map Grid.ofRows
private theorem box27031_14_gram401_run0_eq : (box27031_14_gram400_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470)) = box27031_14_gram401_run0 := by decide +kernel

private theorem box27031_14_gram401_run : box27031_14_gram400_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a470) = box27031_14_gram401_run0 :=
  box27031_14_gram401_run0_eq

def box27031_14_gram401 : Tree 12 := .close 5 0x907292a090a4a974a470
private theorem box27031_14_gram401_checked : box27031_14_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram400_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram401_run (by decide +kernel)

private def box27031_14_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram400_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a97490717140))).map Grid.toRows)
private def box27031_14_gram402_run0 : Option (Grid 12) := box27031_14_gram402_run0Rows.map Grid.ofRows
private theorem box27031_14_gram402_run0_eq : (box27031_14_gram400_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a97490717140)) = box27031_14_gram402_run0 := by decide +kernel

private theorem box27031_14_gram402_run : box27031_14_gram400_right.bind (run row27031Orientation.signs 8 0x9074907292a092a790a4a97490717140) = box27031_14_gram402_run0 :=
  box27031_14_gram402_run0_eq

def box27031_14_gram402 : Tree 12 := .close 8 0x9074907292a092a790a4a97490717140
private theorem box27031_14_gram402_checked : box27031_14_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram400_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram402_run (by decide +kernel)

def box27031_14_gram400 : Tree 12 := .split 3 0x90a7a270a430 4 7 (-186760539307032) box27031_14_gram401 box27031_14_gram402
private theorem box27031_14_gram400_checked : box27031_14_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram399_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram400_run box27031_14_gram400_left_eq box27031_14_gram400_right_eq box27031_14_gram401_checked box27031_14_gram402_checked

private def box27031_14_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram399_right.bind (run row27031Orientation.signs 12 0xa094907292a0a97090a4907292a790a7a974a470a270a430))).map Grid.toRows)
private def box27031_14_gram403_run0 : Option (Grid 12) := box27031_14_gram403_run0Rows.map Grid.ofRows
private theorem box27031_14_gram403_run0_eq : (box27031_14_gram399_right.bind (run row27031Orientation.signs 12 0xa094907292a0a97090a4907292a790a7a974a470a270a430)) = box27031_14_gram403_run0 := by decide +kernel

private theorem box27031_14_gram403_run : box27031_14_gram399_right.bind (run row27031Orientation.signs 12 0xa094907292a0a97090a4907292a790a7a974a470a270a430) = box27031_14_gram403_run0 :=
  box27031_14_gram403_run0_eq

def box27031_14_gram403 : Tree 12 := .close 12 0xa094907292a0a97090a4907292a790a7a974a470a270a430
private theorem box27031_14_gram403_checked : box27031_14_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram399_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram403_run (by decide +kernel)

def box27031_14_gram399 : Tree 12 := .split 3 0x917490727140 0 10 (-256595715016) box27031_14_gram400 box27031_14_gram403
private theorem box27031_14_gram399_checked : box27031_14_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram398_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram399_run box27031_14_gram399_left_eq box27031_14_gram399_right_eq box27031_14_gram400_checked box27031_14_gram403_checked

private def box27031_14_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram398_right.bind (run row27031Orientation.signs 15 0xa094907292a090a4907292a7a974a273a4703270a340734070a273a0a470))).map Grid.toRows)
private def box27031_14_gram404_run0 : Option (Grid 12) := box27031_14_gram404_run0Rows.map Grid.ofRows
private theorem box27031_14_gram404_run0_eq : (box27031_14_gram398_right.bind (run row27031Orientation.signs 15 0xa094907292a090a4907292a7a974a273a4703270a340734070a273a0a470)) = box27031_14_gram404_run0 := by decide +kernel

private theorem box27031_14_gram404_run : box27031_14_gram398_right.bind (run row27031Orientation.signs 15 0xa094907292a090a4907292a7a974a273a4703270a340734070a273a0a470) = box27031_14_gram404_run0 :=
  box27031_14_gram404_run0_eq

def box27031_14_gram404 : Tree 12 := .close 15 0xa094907292a090a4907292a7a974a273a4703270a340734070a273a0a470
private theorem box27031_14_gram404_checked : box27031_14_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram398_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram404_run (by decide +kernel)

def box27031_14_gram398 : Tree 12 := .split 2 0xa4977194 0 7 (125737717987946) box27031_14_gram399 box27031_14_gram404
private theorem box27031_14_gram398_checked : box27031_14_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram397_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram398_run box27031_14_gram398_left_eq box27031_14_gram398_right_eq box27031_14_gram399_checked box27031_14_gram404_checked

private theorem box27031_14_gram405_run : box27031_14_gram397_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram397_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram397_right

private def box27031_14_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram397_right 0 0 0 7 (125737717987946) false).map Grid.toRows)
private def box27031_14_gram405_left : Option (Grid 12) := box27031_14_gram405_leftRows.map Grid.ofRows
private theorem box27031_14_gram405_left_eq : splitChild? row27031Orientation.signs box27031_14_gram397_right 0 0 0 7 (125737717987946) false = box27031_14_gram405_left := by decide +kernel

private def box27031_14_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram397_right 0 0 0 7 (125737717987946) true).map Grid.toRows)
private def box27031_14_gram405_right : Option (Grid 12) := box27031_14_gram405_rightRows.map Grid.ofRows
private theorem box27031_14_gram405_right_eq : splitChild? row27031Orientation.signs box27031_14_gram397_right 0 0 0 7 (125737717987946) true = box27031_14_gram405_right := by decide +kernel

private def box27031_14_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram405_left.bind (run row27031Orientation.signs 3 0x917471307340))).map Grid.toRows)
private def box27031_14_gram406_run0 : Option (Grid 12) := box27031_14_gram406_run0Rows.map Grid.ofRows
private theorem box27031_14_gram406_run0_eq : (box27031_14_gram405_left.bind (run row27031Orientation.signs 3 0x917471307340)) = box27031_14_gram406_run0 := by decide +kernel

private theorem box27031_14_gram406_run : box27031_14_gram405_left.bind (run row27031Orientation.signs 3 0x917471307340) = box27031_14_gram406_run0 :=
  box27031_14_gram406_run0_eq

private def box27031_14_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram406_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram406_left : Option (Grid 12) := box27031_14_gram406_leftRows.map Grid.ofRows
private theorem box27031_14_gram406_left_eq : splitChild? row27031Orientation.signs box27031_14_gram406_run0 0 0 0 10 (-256595715016) false = box27031_14_gram406_left := by decide +kernel

private def box27031_14_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram406_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram406_right : Option (Grid 12) := box27031_14_gram406_rightRows.map Grid.ofRows
private theorem box27031_14_gram406_right_eq : splitChild? row27031Orientation.signs box27031_14_gram406_run0 0 0 0 10 (-256595715016) true = box27031_14_gram406_right := by decide +kernel

private def box27031_14_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram406_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_14_gram407_run0 : Option (Grid 12) := box27031_14_gram407_run0Rows.map Grid.ofRows
private theorem box27031_14_gram407_run0_eq : (box27031_14_gram406_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_14_gram407_run0 := by decide +kernel

private theorem box27031_14_gram407_run : box27031_14_gram406_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_14_gram407_run0 :=
  box27031_14_gram407_run0_eq

private def box27031_14_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram407_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram407_left : Option (Grid 12) := box27031_14_gram407_leftRows.map Grid.ofRows
private theorem box27031_14_gram407_left_eq : splitChild? row27031Orientation.signs box27031_14_gram407_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram407_left := by decide +kernel

private def box27031_14_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram407_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram407_right : Option (Grid 12) := box27031_14_gram407_rightRows.map Grid.ofRows
private theorem box27031_14_gram407_right_eq : splitChild? row27031Orientation.signs box27031_14_gram407_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram407_right := by decide +kernel

private def box27031_14_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram407_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140))).map Grid.toRows)
private def box27031_14_gram408_run0 : Option (Grid 12) := box27031_14_gram408_run0Rows.map Grid.ofRows
private theorem box27031_14_gram408_run0_eq : (box27031_14_gram407_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140)) = box27031_14_gram408_run0 := by decide +kernel

private theorem box27031_14_gram408_run : box27031_14_gram407_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140) = box27031_14_gram408_run0 :=
  box27031_14_gram408_run0_eq

def box27031_14_gram408 : Tree 12 := .close 9 0x90749072924090a4a974907142a0a4707140
private theorem box27031_14_gram408_checked : box27031_14_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram407_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram408_run (by decide +kernel)

private def box27031_14_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram407_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_14_gram409_run0 : Option (Grid 12) := box27031_14_gram409_run0Rows.map Grid.ofRows
private theorem box27031_14_gram409_run0_eq : (box27031_14_gram407_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_14_gram409_run0 := by decide +kernel

private theorem box27031_14_gram409_run : box27031_14_gram407_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_14_gram409_run0 :=
  box27031_14_gram409_run0_eq

def box27031_14_gram409 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_14_gram409_checked : box27031_14_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram407_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram409_run (by decide +kernel)

def box27031_14_gram407 : Tree 12 := .split 1 0xa270 4 7 (-141622774436083) box27031_14_gram408 box27031_14_gram409
private theorem box27031_14_gram407_checked : box27031_14_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram406_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram407_run box27031_14_gram407_left_eq box27031_14_gram407_right_eq box27031_14_gram408_checked box27031_14_gram409_checked

private def box27031_14_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram406_right.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_14_gram410_run0 : Option (Grid 12) := box27031_14_gram410_run0Rows.map Grid.ofRows
private theorem box27031_14_gram410_run0_eq : (box27031_14_gram406_right.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_14_gram410_run0 := by decide +kernel

private theorem box27031_14_gram410_run : box27031_14_gram406_right.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_14_gram410_run0 :=
  box27031_14_gram410_run0_eq

private def box27031_14_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram410_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram410_left : Option (Grid 12) := box27031_14_gram410_leftRows.map Grid.ofRows
private theorem box27031_14_gram410_left_eq : splitChild? row27031Orientation.signs box27031_14_gram410_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram410_left := by decide +kernel

private def box27031_14_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram410_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram410_right : Option (Grid 12) := box27031_14_gram410_rightRows.map Grid.ofRows
private theorem box27031_14_gram410_right_eq : splitChild? row27031Orientation.signs box27031_14_gram410_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram410_right := by decide +kernel

private def box27031_14_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram410_left.bind (run row27031Orientation.signs 10 0x90749072924090a4a974907142a0a47042707140))).map Grid.toRows)
private def box27031_14_gram411_run0 : Option (Grid 12) := box27031_14_gram411_run0Rows.map Grid.ofRows
private theorem box27031_14_gram411_run0_eq : (box27031_14_gram410_left.bind (run row27031Orientation.signs 10 0x90749072924090a4a974907142a0a47042707140)) = box27031_14_gram411_run0 := by decide +kernel

private theorem box27031_14_gram411_run : box27031_14_gram410_left.bind (run row27031Orientation.signs 10 0x90749072924090a4a974907142a0a47042707140) = box27031_14_gram411_run0 :=
  box27031_14_gram411_run0_eq

def box27031_14_gram411 : Tree 12 := .close 10 0x90749072924090a4a974907142a0a47042707140
private theorem box27031_14_gram411_checked : box27031_14_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram410_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram411_run (by decide +kernel)

private def box27031_14_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram410_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_14_gram412_run0 : Option (Grid 12) := box27031_14_gram412_run0Rows.map Grid.ofRows
private theorem box27031_14_gram412_run0_eq : (box27031_14_gram410_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_14_gram412_run0 := by decide +kernel

private theorem box27031_14_gram412_run : box27031_14_gram410_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_14_gram412_run0 :=
  box27031_14_gram412_run0_eq

def box27031_14_gram412 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_14_gram412_checked : box27031_14_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram410_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram412_run (by decide +kernel)

def box27031_14_gram410 : Tree 12 := .split 2 0xa270a430 4 7 (-141622774436083) box27031_14_gram411 box27031_14_gram412
private theorem box27031_14_gram410_checked : box27031_14_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram406_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram410_run box27031_14_gram410_left_eq box27031_14_gram410_right_eq box27031_14_gram411_checked box27031_14_gram412_checked

def box27031_14_gram406 : Tree 12 := .split 3 0x917471307340 0 10 (-256595715016) box27031_14_gram407 box27031_14_gram410
private theorem box27031_14_gram406_checked : box27031_14_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram405_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram406_run box27031_14_gram406_left_eq box27031_14_gram406_right_eq box27031_14_gram407_checked box27031_14_gram410_checked

private def box27031_14_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram405_right.bind (run row27031Orientation.signs 8 0x423090a770a2a2703270734070a273a0))).map Grid.toRows)
private def box27031_14_gram413_run0 : Option (Grid 12) := box27031_14_gram413_run0Rows.map Grid.ofRows
private theorem box27031_14_gram413_run0_eq : (box27031_14_gram405_right.bind (run row27031Orientation.signs 8 0x423090a770a2a2703270734070a273a0)) = box27031_14_gram413_run0 := by decide +kernel

private theorem box27031_14_gram413_run : box27031_14_gram405_right.bind (run row27031Orientation.signs 8 0x423090a770a2a2703270734070a273a0) = box27031_14_gram413_run0 :=
  box27031_14_gram413_run0_eq

private def box27031_14_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram413_run0 0 0 0 10 (-256595715016) false).map Grid.toRows)
private def box27031_14_gram413_left : Option (Grid 12) := box27031_14_gram413_leftRows.map Grid.ofRows
private theorem box27031_14_gram413_left_eq : splitChild? row27031Orientation.signs box27031_14_gram413_run0 0 0 0 10 (-256595715016) false = box27031_14_gram413_left := by decide +kernel

private def box27031_14_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram413_run0 0 0 0 10 (-256595715016) true).map Grid.toRows)
private def box27031_14_gram413_right : Option (Grid 12) := box27031_14_gram413_rightRows.map Grid.ofRows
private theorem box27031_14_gram413_right_eq : splitChild? row27031Orientation.signs box27031_14_gram413_run0 0 0 0 10 (-256595715016) true = box27031_14_gram413_right := by decide +kernel

private def box27031_14_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram413_left.bind (run row27031Orientation.signs 2 0x9072a270))).map Grid.toRows)
private def box27031_14_gram414_run0 : Option (Grid 12) := box27031_14_gram414_run0Rows.map Grid.ofRows
private theorem box27031_14_gram414_run0_eq : (box27031_14_gram413_left.bind (run row27031Orientation.signs 2 0x9072a270)) = box27031_14_gram414_run0 := by decide +kernel

private theorem box27031_14_gram414_run : box27031_14_gram413_left.bind (run row27031Orientation.signs 2 0x9072a270) = box27031_14_gram414_run0 :=
  box27031_14_gram414_run0_eq

private def box27031_14_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram414_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram414_left : Option (Grid 12) := box27031_14_gram414_leftRows.map Grid.ofRows
private theorem box27031_14_gram414_left_eq : splitChild? row27031Orientation.signs box27031_14_gram414_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram414_left := by decide +kernel

private def box27031_14_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram414_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram414_right : Option (Grid 12) := box27031_14_gram414_rightRows.map Grid.ofRows
private theorem box27031_14_gram414_right_eq : splitChild? row27031Orientation.signs box27031_14_gram414_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram414_right := by decide +kernel

private def box27031_14_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram414_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_14_gram415_run0 : Option (Grid 12) := box27031_14_gram415_run0Rows.map Grid.ofRows
private theorem box27031_14_gram415_run0_eq : (box27031_14_gram414_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470)) = box27031_14_gram415_run0 := by decide +kernel

private theorem box27031_14_gram415_run : box27031_14_gram414_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470) = box27031_14_gram415_run0 :=
  box27031_14_gram415_run0_eq

def box27031_14_gram415 : Tree 12 := .close 7 0x9074907292a092a790a4a974a470
private theorem box27031_14_gram415_checked : box27031_14_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram414_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram415_run (by decide +kernel)

private def box27031_14_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram414_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470))).map Grid.toRows)
private def box27031_14_gram416_run0 : Option (Grid 12) := box27031_14_gram416_run0Rows.map Grid.ofRows
private theorem box27031_14_gram416_run0_eq : (box27031_14_gram414_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470)) = box27031_14_gram416_run0 := by decide +kernel

private theorem box27031_14_gram416_run : box27031_14_gram414_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470) = box27031_14_gram416_run0 :=
  box27031_14_gram416_run0_eq

def box27031_14_gram416 : Tree 12 := .close 6 0x7420429792a7a97442a0a470
private theorem box27031_14_gram416_checked : box27031_14_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram414_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram416_run (by decide +kernel)

def box27031_14_gram414 : Tree 12 := .split 2 0x9072a270 4 7 (-141622774436083) box27031_14_gram415 box27031_14_gram416
private theorem box27031_14_gram414_checked : box27031_14_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram413_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram414_run box27031_14_gram414_left_eq box27031_14_gram414_right_eq box27031_14_gram415_checked box27031_14_gram416_checked

private def box27031_14_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram413_right.bind (run row27031Orientation.signs 21 0x974274a092a042a0a4907490a970a9404297907470a29072a270924090a4a97470a242a0a470a270a430))).map Grid.toRows)
private def box27031_14_gram417_run0 : Option (Grid 12) := box27031_14_gram417_run0Rows.map Grid.ofRows
private theorem box27031_14_gram417_run0_eq : (box27031_14_gram413_right.bind (run row27031Orientation.signs 21 0x974274a092a042a0a4907490a970a9404297907470a29072a270924090a4a97470a242a0a470a270a430)) = box27031_14_gram417_run0 := by decide +kernel

private theorem box27031_14_gram417_run : box27031_14_gram413_right.bind (run row27031Orientation.signs 21 0x974274a092a042a0a4907490a970a9404297907470a29072a270924090a4a97470a242a0a470a270a430) = box27031_14_gram417_run0 :=
  box27031_14_gram417_run0_eq

def box27031_14_gram417 : Tree 12 := .close 21 0x974274a092a042a0a4907490a970a9404297907470a29072a270924090a4a97470a242a0a470a270a430
private theorem box27031_14_gram417_checked : box27031_14_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram413_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram417_run (by decide +kernel)

def box27031_14_gram413 : Tree 12 := .split 8 0x423090a770a2a2703270734070a273a0 0 10 (-256595715016) box27031_14_gram414 box27031_14_gram417
private theorem box27031_14_gram413_checked : box27031_14_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram405_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram413_run box27031_14_gram413_left_eq box27031_14_gram413_right_eq box27031_14_gram414_checked box27031_14_gram417_checked

def box27031_14_gram405 : Tree 12 := .split 0 0x0 0 7 (125737717987946) box27031_14_gram406 box27031_14_gram413
private theorem box27031_14_gram405_checked : box27031_14_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram397_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram405_run box27031_14_gram405_left_eq box27031_14_gram405_right_eq box27031_14_gram406_checked box27031_14_gram413_checked

def box27031_14_gram397 : Tree 12 := .split 2 0x73a0a430 4 7 (-164191656871557) box27031_14_gram398 box27031_14_gram405
private theorem box27031_14_gram397_checked : box27031_14_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram396_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram397_run box27031_14_gram397_left_eq box27031_14_gram397_right_eq box27031_14_gram398_checked box27031_14_gram405_checked

private def box27031_14_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram396_right.bind (run row27031Orientation.signs 8 0xa4703270734090a770a273a032a0a430))).map Grid.toRows)
private def box27031_14_gram418_run0 : Option (Grid 12) := box27031_14_gram418_run0Rows.map Grid.ofRows
private theorem box27031_14_gram418_run0_eq : (box27031_14_gram396_right.bind (run row27031Orientation.signs 8 0xa4703270734090a770a273a032a0a430)) = box27031_14_gram418_run0 := by decide +kernel

private theorem box27031_14_gram418_run : box27031_14_gram396_right.bind (run row27031Orientation.signs 8 0xa4703270734090a770a273a032a0a430) = box27031_14_gram418_run0 :=
  box27031_14_gram418_run0_eq

private def box27031_14_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram418_run0 0 0 4 7 (-164191656871557) false).map Grid.toRows)
private def box27031_14_gram418_left : Option (Grid 12) := box27031_14_gram418_leftRows.map Grid.ofRows
private theorem box27031_14_gram418_left_eq : splitChild? row27031Orientation.signs box27031_14_gram418_run0 0 0 4 7 (-164191656871557) false = box27031_14_gram418_left := by decide +kernel

private def box27031_14_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram418_run0 0 0 4 7 (-164191656871557) true).map Grid.toRows)
private def box27031_14_gram418_right : Option (Grid 12) := box27031_14_gram418_rightRows.map Grid.ofRows
private theorem box27031_14_gram418_right_eq : splitChild? row27031Orientation.signs box27031_14_gram418_run0 0 0 4 7 (-164191656871557) true = box27031_14_gram418_right := by decide +kernel

private def box27031_14_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram418_left.bind (run row27031Orientation.signs 17 0xa094a9739072923193a03270a34073409140213090a470a4a974a043a47032707340))).map Grid.toRows)
private def box27031_14_gram419_run0 : Option (Grid 12) := box27031_14_gram419_run0Rows.map Grid.ofRows
private theorem box27031_14_gram419_run0_eq : (box27031_14_gram418_left.bind (run row27031Orientation.signs 17 0xa094a9739072923193a03270a34073409140213090a470a4a974a043a47032707340)) = box27031_14_gram419_run0 := by decide +kernel

private theorem box27031_14_gram419_run : box27031_14_gram418_left.bind (run row27031Orientation.signs 17 0xa094a9739072923193a03270a34073409140213090a470a4a974a043a47032707340) = box27031_14_gram419_run0 :=
  box27031_14_gram419_run0_eq

def box27031_14_gram419 : Tree 12 := .close 17 0xa094a9739072923193a03270a34073409140213090a470a4a974a043a47032707340
private theorem box27031_14_gram419_checked : box27031_14_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram418_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram419_run (by decide +kernel)

private def box27031_14_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram418_right.bind (run row27031Orientation.signs 2 0x90a7a974))).map Grid.toRows)
private def box27031_14_gram420_run0 : Option (Grid 12) := box27031_14_gram420_run0Rows.map Grid.ofRows
private theorem box27031_14_gram420_run0_eq : (box27031_14_gram418_right.bind (run row27031Orientation.signs 2 0x90a7a974)) = box27031_14_gram420_run0 := by decide +kernel

private theorem box27031_14_gram420_run : box27031_14_gram418_right.bind (run row27031Orientation.signs 2 0x90a7a974) = box27031_14_gram420_run0 :=
  box27031_14_gram420_run0_eq

private def box27031_14_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram420_run0 0 0 0 10 (46204032291093) false).map Grid.toRows)
private def box27031_14_gram420_left : Option (Grid 12) := box27031_14_gram420_leftRows.map Grid.ofRows
private theorem box27031_14_gram420_left_eq : splitChild? row27031Orientation.signs box27031_14_gram420_run0 0 0 0 10 (46204032291093) false = box27031_14_gram420_left := by decide +kernel

private def box27031_14_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram420_run0 0 0 0 10 (46204032291093) true).map Grid.toRows)
private def box27031_14_gram420_right : Option (Grid 12) := box27031_14_gram420_rightRows.map Grid.ofRows
private theorem box27031_14_gram420_right_eq : splitChild? row27031Orientation.signs box27031_14_gram420_run0 0 0 0 10 (46204032291093) true = box27031_14_gram420_right := by decide +kernel

private def box27031_14_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram420_left.bind (run row27031Orientation.signs 12 0x42a0429790a492a7a270427070a2a270a97470a2a270a430))).map Grid.toRows)
private def box27031_14_gram421_run0 : Option (Grid 12) := box27031_14_gram421_run0Rows.map Grid.ofRows
private theorem box27031_14_gram421_run0_eq : (box27031_14_gram420_left.bind (run row27031Orientation.signs 12 0x42a0429790a492a7a270427070a2a270a97470a2a270a430)) = box27031_14_gram421_run0 := by decide +kernel

private theorem box27031_14_gram421_run : box27031_14_gram420_left.bind (run row27031Orientation.signs 12 0x42a0429790a492a7a270427070a2a270a97470a2a270a430) = box27031_14_gram421_run0 :=
  box27031_14_gram421_run0_eq

private def box27031_14_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram421_run0 0 0 4 7 (-141622774436083) false).map Grid.toRows)
private def box27031_14_gram421_left : Option (Grid 12) := box27031_14_gram421_leftRows.map Grid.ofRows
private theorem box27031_14_gram421_left_eq : splitChild? row27031Orientation.signs box27031_14_gram421_run0 0 0 4 7 (-141622774436083) false = box27031_14_gram421_left := by decide +kernel

private def box27031_14_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram421_run0 0 0 4 7 (-141622774436083) true).map Grid.toRows)
private def box27031_14_gram421_right : Option (Grid 12) := box27031_14_gram421_rightRows.map Grid.ofRows
private theorem box27031_14_gram421_right_eq : splitChild? row27031Orientation.signs box27031_14_gram421_run0 0 0 4 7 (-141622774436083) true = box27031_14_gram421_right := by decide +kernel

private def box27031_14_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram421_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270))).map Grid.toRows)
private def box27031_14_gram422_run0 : Option (Grid 12) := box27031_14_gram422_run0Rows.map Grid.ofRows
private theorem box27031_14_gram422_run0_eq : (box27031_14_gram421_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270)) = box27031_14_gram422_run0 := by decide +kernel

private theorem box27031_14_gram422_run : box27031_14_gram421_left.bind (run row27031Orientation.signs 5 0x429792a4a974a4704270) = box27031_14_gram422_run0 :=
  box27031_14_gram422_run0_eq

def box27031_14_gram422 : Tree 12 := .close 5 0x429792a4a974a4704270
private theorem box27031_14_gram422_checked : box27031_14_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram421_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram422_run (by decide +kernel)

private def box27031_14_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram421_right.bind (run row27031Orientation.signs 3 0x907292409074))).map Grid.toRows)
private def box27031_14_gram423_run0 : Option (Grid 12) := box27031_14_gram423_run0Rows.map Grid.ofRows
private theorem box27031_14_gram423_run0_eq : (box27031_14_gram421_right.bind (run row27031Orientation.signs 3 0x907292409074)) = box27031_14_gram423_run0 := by decide +kernel

private theorem box27031_14_gram423_run : box27031_14_gram421_right.bind (run row27031Orientation.signs 3 0x907292409074) = box27031_14_gram423_run0 :=
  box27031_14_gram423_run0_eq

def box27031_14_gram423 : Tree 12 := .close 3 0x907292409074
private theorem box27031_14_gram423_checked : box27031_14_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram421_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram423_run (by decide +kernel)

def box27031_14_gram421 : Tree 12 := .split 12 0x42a0429790a492a7a270427070a2a270a97470a2a270a430 4 7 (-141622774436083) box27031_14_gram422 box27031_14_gram423
private theorem box27031_14_gram421_checked : box27031_14_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram420_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram421_run box27031_14_gram421_left_eq box27031_14_gram421_right_eq box27031_14_gram422_checked box27031_14_gram423_checked

private def box27031_14_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram420_right.bind (run row27031Orientation.signs 14 0x709470a29072a27092a790a4a974a27370a273a0a470a340a430a230))).map Grid.toRows)
private def box27031_14_gram424_run0 : Option (Grid 12) := box27031_14_gram424_run0Rows.map Grid.ofRows
private theorem box27031_14_gram424_run0_eq : (box27031_14_gram420_right.bind (run row27031Orientation.signs 14 0x709470a29072a27092a790a4a974a27370a273a0a470a340a430a230)) = box27031_14_gram424_run0 := by decide +kernel

private theorem box27031_14_gram424_run : box27031_14_gram420_right.bind (run row27031Orientation.signs 14 0x709470a29072a27092a790a4a974a27370a273a0a470a340a430a230) = box27031_14_gram424_run0 :=
  box27031_14_gram424_run0_eq

def box27031_14_gram424 : Tree 12 := .close 14 0x709470a29072a27092a790a4a974a27370a273a0a470a340a430a230
private theorem box27031_14_gram424_checked : box27031_14_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram424_run (by decide +kernel)

def box27031_14_gram420 : Tree 12 := .split 2 0x90a7a974 0 10 (46204032291093) box27031_14_gram421 box27031_14_gram424
private theorem box27031_14_gram420_checked : box27031_14_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram418_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram420_run box27031_14_gram420_left_eq box27031_14_gram420_right_eq box27031_14_gram421_checked box27031_14_gram424_checked

def box27031_14_gram418 : Tree 12 := .split 8 0xa4703270734090a770a273a032a0a430 4 7 (-164191656871557) box27031_14_gram419 box27031_14_gram420
private theorem box27031_14_gram418_checked : box27031_14_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram396_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram418_run box27031_14_gram418_left_eq box27031_14_gram418_right_eq box27031_14_gram419_checked box27031_14_gram420_checked

def box27031_14_gram396 : Tree 12 := .split 0 0x0 0 10 (22973718288039) box27031_14_gram397 box27031_14_gram418
private theorem box27031_14_gram396_checked : box27031_14_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram346_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram396_run box27031_14_gram396_left_eq box27031_14_gram396_right_eq box27031_14_gram397_checked box27031_14_gram418_checked

def box27031_14_gram346 : Tree 12 := .split 1 0xa497 0 7 (93778153427565) box27031_14_gram347 box27031_14_gram396
theorem box27031_14_gram346_checked : box27031_14_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram345_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram346_run box27031_14_gram346_left_eq box27031_14_gram346_right_eq box27031_14_gram347_checked box27031_14_gram396_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
