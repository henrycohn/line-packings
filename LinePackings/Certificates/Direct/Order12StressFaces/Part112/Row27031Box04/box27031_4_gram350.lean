module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box04.Bounds

/-! # Gram checks for row 27031 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_4_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram349_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_4_gram350_run0 : Option (Grid 12) := box27031_4_gram350_run0Rows.map Grid.ofRows
private theorem box27031_4_gram350_run0_eq : (box27031_4_gram349_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_4_gram350_run0 := by decide +kernel

private theorem box27031_4_gram350_run : box27031_4_gram349_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_4_gram350_run0 :=
  box27031_4_gram350_run0_eq

private def box27031_4_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram350_run0 0 0 0 7 (85958733782075) false).map Grid.toRows)
private def box27031_4_gram350_left : Option (Grid 12) := box27031_4_gram350_leftRows.map Grid.ofRows
private theorem box27031_4_gram350_left_eq : splitChild? row27031Orientation.signs box27031_4_gram350_run0 0 0 0 7 (85958733782075) false = box27031_4_gram350_left := by decide +kernel

private def box27031_4_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram350_run0 0 0 0 7 (85958733782075) true).map Grid.toRows)
private def box27031_4_gram350_right : Option (Grid 12) := box27031_4_gram350_rightRows.map Grid.ofRows
private theorem box27031_4_gram350_right_eq : splitChild? row27031Orientation.signs box27031_4_gram350_run0 0 0 0 7 (85958733782075) true = box27031_4_gram350_right := by decide +kernel

private def box27031_4_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram350_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_4_gram351_run0 : Option (Grid 12) := box27031_4_gram351_run0Rows.map Grid.ofRows
private theorem box27031_4_gram351_run0_eq : (box27031_4_gram350_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_4_gram351_run0 := by decide +kernel

private theorem box27031_4_gram351_run : box27031_4_gram350_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_4_gram351_run0 :=
  box27031_4_gram351_run0_eq

private def box27031_4_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram351_run0 0 0 0 10 (31864332070738) false).map Grid.toRows)
private def box27031_4_gram351_left : Option (Grid 12) := box27031_4_gram351_leftRows.map Grid.ofRows
private theorem box27031_4_gram351_left_eq : splitChild? row27031Orientation.signs box27031_4_gram351_run0 0 0 0 10 (31864332070738) false = box27031_4_gram351_left := by decide +kernel

private def box27031_4_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram351_run0 0 0 0 10 (31864332070738) true).map Grid.toRows)
private def box27031_4_gram351_right : Option (Grid 12) := box27031_4_gram351_rightRows.map Grid.ofRows
private theorem box27031_4_gram351_right_eq : splitChild? row27031Orientation.signs box27031_4_gram351_run0 0 0 0 10 (31864332070738) true = box27031_4_gram351_right := by decide +kernel

private def box27031_4_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram351_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_4_gram352_run0 : Option (Grid 12) := box27031_4_gram352_run0Rows.map Grid.ofRows
private theorem box27031_4_gram352_run0_eq : (box27031_4_gram351_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_4_gram352_run0 := by decide +kernel

private theorem box27031_4_gram352_run : box27031_4_gram351_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_4_gram352_run0 :=
  box27031_4_gram352_run0_eq

private def box27031_4_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram352_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram352_left : Option (Grid 12) := box27031_4_gram352_leftRows.map Grid.ofRows
private theorem box27031_4_gram352_left_eq : splitChild? row27031Orientation.signs box27031_4_gram352_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram352_left := by decide +kernel

private def box27031_4_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram352_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram352_right : Option (Grid 12) := box27031_4_gram352_rightRows.map Grid.ofRows
private theorem box27031_4_gram352_right_eq : splitChild? row27031Orientation.signs box27031_4_gram352_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram352_right := by decide +kernel

private def box27031_4_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram352_left.bind (run row27031Orientation.signs 2 0xa497a470))).map Grid.toRows)
private def box27031_4_gram353_run0 : Option (Grid 12) := box27031_4_gram353_run0Rows.map Grid.ofRows
private theorem box27031_4_gram353_run0_eq : (box27031_4_gram352_left.bind (run row27031Orientation.signs 2 0xa497a470)) = box27031_4_gram353_run0 := by decide +kernel

private theorem box27031_4_gram353_run : box27031_4_gram352_left.bind (run row27031Orientation.signs 2 0xa497a470) = box27031_4_gram353_run0 :=
  box27031_4_gram353_run0_eq

private def box27031_4_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram353_run0 0 0 0 7 (51931836854992) false).map Grid.toRows)
private def box27031_4_gram353_left : Option (Grid 12) := box27031_4_gram353_leftRows.map Grid.ofRows
private theorem box27031_4_gram353_left_eq : splitChild? row27031Orientation.signs box27031_4_gram353_run0 0 0 0 7 (51931836854992) false = box27031_4_gram353_left := by decide +kernel

private def box27031_4_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram353_run0 0 0 0 7 (51931836854992) true).map Grid.toRows)
private def box27031_4_gram353_right : Option (Grid 12) := box27031_4_gram353_rightRows.map Grid.ofRows
private theorem box27031_4_gram353_right_eq : splitChild? row27031Orientation.signs box27031_4_gram353_run0 0 0 0 7 (51931836854992) true = box27031_4_gram353_right := by decide +kernel

private def box27031_4_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram353_left.bind (run row27031Orientation.signs 12 0xa09790a4a974904174a0a94090a7a497917474a0a4707130))).map Grid.toRows)
private def box27031_4_gram354_run0 : Option (Grid 12) := box27031_4_gram354_run0Rows.map Grid.ofRows
private theorem box27031_4_gram354_run0_eq : (box27031_4_gram353_left.bind (run row27031Orientation.signs 12 0xa09790a4a974904174a0a94090a7a497917474a0a4707130)) = box27031_4_gram354_run0 := by decide +kernel

private theorem box27031_4_gram354_run : box27031_4_gram353_left.bind (run row27031Orientation.signs 12 0xa09790a4a974904174a0a94090a7a497917474a0a4707130) = box27031_4_gram354_run0 :=
  box27031_4_gram354_run0_eq

def box27031_4_gram354 : Tree 12 := .close 12 0xa09790a4a974904174a0a94090a7a497917474a0a4707130
private theorem box27031_4_gram354_checked : box27031_4_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram353_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram354_run (by decide +kernel)

private def box27031_4_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram353_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_4_gram355_run0 : Option (Grid 12) := box27031_4_gram355_run0Rows.map Grid.ofRows
private theorem box27031_4_gram355_run0_eq : (box27031_4_gram353_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_4_gram355_run0 := by decide +kernel

private theorem box27031_4_gram355_run : box27031_4_gram353_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_4_gram355_run0 :=
  box27031_4_gram355_run0_eq

private def box27031_4_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram355_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram355_left : Option (Grid 12) := box27031_4_gram355_leftRows.map Grid.ofRows
private theorem box27031_4_gram355_left_eq : splitChild? row27031Orientation.signs box27031_4_gram355_run0 0 0 0 10 (8114392596346) false = box27031_4_gram355_left := by decide +kernel

private def box27031_4_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram355_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram355_right : Option (Grid 12) := box27031_4_gram355_rightRows.map Grid.ofRows
private theorem box27031_4_gram355_right_eq : splitChild? row27031Orientation.signs box27031_4_gram355_run0 0 0 0 10 (8114392596346) true = box27031_4_gram355_right := by decide +kernel

private def box27031_4_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram355_left.bind (run row27031Orientation.signs 7 0x904191747140713073a0a340a470))).map Grid.toRows)
private def box27031_4_gram356_run0 : Option (Grid 12) := box27031_4_gram356_run0Rows.map Grid.ofRows
private theorem box27031_4_gram356_run0_eq : (box27031_4_gram355_left.bind (run row27031Orientation.signs 7 0x904191747140713073a0a340a470)) = box27031_4_gram356_run0 := by decide +kernel

private theorem box27031_4_gram356_run : box27031_4_gram355_left.bind (run row27031Orientation.signs 7 0x904191747140713073a0a340a470) = box27031_4_gram356_run0 :=
  box27031_4_gram356_run0_eq

private def box27031_4_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram356_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram356_left : Option (Grid 12) := box27031_4_gram356_leftRows.map Grid.ofRows
private theorem box27031_4_gram356_left_eq : splitChild? row27031Orientation.signs box27031_4_gram356_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram356_left := by decide +kernel

private def box27031_4_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram356_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram356_right : Option (Grid 12) := box27031_4_gram356_rightRows.map Grid.ofRows
private theorem box27031_4_gram356_right_eq : splitChild? row27031Orientation.signs box27031_4_gram356_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram356_right := by decide +kernel

private def box27031_4_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram356_left.bind (run row27031Orientation.signs 3 0x974090a4a974))).map Grid.toRows)
private def box27031_4_gram357_run0 : Option (Grid 12) := box27031_4_gram357_run0Rows.map Grid.ofRows
private theorem box27031_4_gram357_run0_eq : (box27031_4_gram356_left.bind (run row27031Orientation.signs 3 0x974090a4a974)) = box27031_4_gram357_run0 := by decide +kernel

private theorem box27031_4_gram357_run : box27031_4_gram356_left.bind (run row27031Orientation.signs 3 0x974090a4a974) = box27031_4_gram357_run0 :=
  box27031_4_gram357_run0_eq

def box27031_4_gram357 : Tree 12 := .close 3 0x974090a4a974
private theorem box27031_4_gram357_checked : box27031_4_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram356_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram357_run (by decide +kernel)

private def box27031_4_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram356_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_4_gram358_run0 : Option (Grid 12) := box27031_4_gram358_run0Rows.map Grid.ofRows
private theorem box27031_4_gram358_run0_eq : (box27031_4_gram356_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_4_gram358_run0 := by decide +kernel

private theorem box27031_4_gram358_run : box27031_4_gram356_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_4_gram358_run0 :=
  box27031_4_gram358_run0_eq

def box27031_4_gram358 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_4_gram358_checked : box27031_4_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram356_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram358_run (by decide +kernel)

def box27031_4_gram356 : Tree 12 := .split 7 0x904191747140713073a0a340a470 4 7 (-182168797330019) box27031_4_gram357 box27031_4_gram358
private theorem box27031_4_gram356_checked : box27031_4_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram355_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram356_run box27031_4_gram356_left_eq box27031_4_gram356_right_eq box27031_4_gram357_checked box27031_4_gram358_checked

private def box27031_4_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram355_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a270))).map Grid.toRows)
private def box27031_4_gram359_run0 : Option (Grid 12) := box27031_4_gram359_run0Rows.map Grid.ofRows
private theorem box27031_4_gram359_run0_eq : (box27031_4_gram355_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a270)) = box27031_4_gram359_run0 := by decide +kernel

private theorem box27031_4_gram359_run : box27031_4_gram355_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a270) = box27031_4_gram359_run0 :=
  box27031_4_gram359_run0_eq

private def box27031_4_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram359_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram359_left : Option (Grid 12) := box27031_4_gram359_leftRows.map Grid.ofRows
private theorem box27031_4_gram359_left_eq : splitChild? row27031Orientation.signs box27031_4_gram359_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram359_left := by decide +kernel

private def box27031_4_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram359_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram359_right : Option (Grid 12) := box27031_4_gram359_rightRows.map Grid.ofRows
private theorem box27031_4_gram359_right_eq : splitChild? row27031Orientation.signs box27031_4_gram359_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram359_right := by decide +kernel

private def box27031_4_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram359_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974))).map Grid.toRows)
private def box27031_4_gram360_run0 : Option (Grid 12) := box27031_4_gram360_run0Rows.map Grid.ofRows
private theorem box27031_4_gram360_run0_eq : (box27031_4_gram359_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974)) = box27031_4_gram360_run0 := by decide +kernel

private theorem box27031_4_gram360_run : box27031_4_gram359_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974) = box27031_4_gram360_run0 :=
  box27031_4_gram360_run0_eq

def box27031_4_gram360 : Tree 12 := .close 6 0x9074907292a0a97090a4a974
private theorem box27031_4_gram360_checked : box27031_4_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram359_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram360_run (by decide +kernel)

private def box27031_4_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram359_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_4_gram361_run0 : Option (Grid 12) := box27031_4_gram361_run0Rows.map Grid.ofRows
private theorem box27031_4_gram361_run0_eq : (box27031_4_gram359_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_4_gram361_run0 := by decide +kernel

private theorem box27031_4_gram361_run : box27031_4_gram359_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_4_gram361_run0 :=
  box27031_4_gram361_run0_eq

def box27031_4_gram361 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_4_gram361_checked : box27031_4_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram359_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram361_run (by decide +kernel)

def box27031_4_gram359 : Tree 12 := .split 6 0x904191747140713073a0a270 4 7 (-182168797330019) box27031_4_gram360 box27031_4_gram361
private theorem box27031_4_gram359_checked : box27031_4_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram355_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram359_run box27031_4_gram359_left_eq box27031_4_gram359_right_eq box27031_4_gram360_checked box27031_4_gram361_checked

def box27031_4_gram355 : Tree 12 := .split 1 0x7340 0 10 (8114392596346) box27031_4_gram356 box27031_4_gram359
private theorem box27031_4_gram355_checked : box27031_4_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram353_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram355_run box27031_4_gram355_left_eq box27031_4_gram355_right_eq box27031_4_gram356_checked box27031_4_gram359_checked

def box27031_4_gram353 : Tree 12 := .split 2 0xa497a470 0 7 (51931836854992) box27031_4_gram354 box27031_4_gram355
private theorem box27031_4_gram353_checked : box27031_4_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram352_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram353_run box27031_4_gram353_left_eq box27031_4_gram353_right_eq box27031_4_gram354_checked box27031_4_gram355_checked

private def box27031_4_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram352_right.bind (run row27031Orientation.signs 8 0x804384a0804384a080a373a0a340a470))).map Grid.toRows)
private def box27031_4_gram362_run0 : Option (Grid 12) := box27031_4_gram362_run0Rows.map Grid.ofRows
private theorem box27031_4_gram362_run0_eq : (box27031_4_gram352_right.bind (run row27031Orientation.signs 8 0x804384a0804384a080a373a0a340a470)) = box27031_4_gram362_run0 := by decide +kernel

private theorem box27031_4_gram362_run : box27031_4_gram352_right.bind (run row27031Orientation.signs 8 0x804384a0804384a080a373a0a340a470) = box27031_4_gram362_run0 :=
  box27031_4_gram362_run0_eq

private def box27031_4_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram362_run0 0 0 0 7 (51931836854992) false).map Grid.toRows)
private def box27031_4_gram362_left : Option (Grid 12) := box27031_4_gram362_leftRows.map Grid.ofRows
private theorem box27031_4_gram362_left_eq : splitChild? row27031Orientation.signs box27031_4_gram362_run0 0 0 0 7 (51931836854992) false = box27031_4_gram362_left := by decide +kernel

private def box27031_4_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram362_run0 0 0 0 7 (51931836854992) true).map Grid.toRows)
private def box27031_4_gram362_right : Option (Grid 12) := box27031_4_gram362_rightRows.map Grid.ofRows
private theorem box27031_4_gram362_right_eq : splitChild? row27031Orientation.signs box27031_4_gram362_run0 0 0 0 7 (51931836854992) true = box27031_4_gram362_right := by decide +kernel

private def box27031_4_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram362_left.bind (run row27031Orientation.signs 11 0xa09790a4a974a470a94074a990a7a497a97474a0a470))).map Grid.toRows)
private def box27031_4_gram363_run0 : Option (Grid 12) := box27031_4_gram363_run0Rows.map Grid.ofRows
private theorem box27031_4_gram363_run0_eq : (box27031_4_gram362_left.bind (run row27031Orientation.signs 11 0xa09790a4a974a470a94074a990a7a497a97474a0a470)) = box27031_4_gram363_run0 := by decide +kernel

private theorem box27031_4_gram363_run : box27031_4_gram362_left.bind (run row27031Orientation.signs 11 0xa09790a4a974a470a94074a990a7a497a97474a0a470) = box27031_4_gram363_run0 :=
  box27031_4_gram363_run0_eq

def box27031_4_gram363 : Tree 12 := .close 11 0xa09790a4a974a470a94074a990a7a497a97474a0a470
private theorem box27031_4_gram363_checked : box27031_4_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram362_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram363_run (by decide +kernel)

private def box27031_4_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram362_right.bind (run row27031Orientation.signs 20 0x87a0804384a082a0804384a0804384a0804384a0804384a0804384a09174804384a0a27071407130))).map Grid.toRows)
private def box27031_4_gram364_run0 : Option (Grid 12) := box27031_4_gram364_run0Rows.map Grid.ofRows
private theorem box27031_4_gram364_run0_eq : (box27031_4_gram362_right.bind (run row27031Orientation.signs 20 0x87a0804384a082a0804384a0804384a0804384a0804384a0804384a09174804384a0a27071407130)) = box27031_4_gram364_run0 := by decide +kernel

private theorem box27031_4_gram364_run : box27031_4_gram362_right.bind (run row27031Orientation.signs 20 0x87a0804384a082a0804384a0804384a0804384a0804384a0804384a09174804384a0a27071407130) = box27031_4_gram364_run0 :=
  box27031_4_gram364_run0_eq

private def box27031_4_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram364_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram364_left : Option (Grid 12) := box27031_4_gram364_leftRows.map Grid.ofRows
private theorem box27031_4_gram364_left_eq : splitChild? row27031Orientation.signs box27031_4_gram364_run0 0 0 0 10 (8114392596346) false = box27031_4_gram364_left := by decide +kernel

private def box27031_4_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram364_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram364_right : Option (Grid 12) := box27031_4_gram364_rightRows.map Grid.ofRows
private theorem box27031_4_gram364_right_eq : splitChild? row27031Orientation.signs box27031_4_gram364_run0 0 0 0 10 (8114392596346) true = box27031_4_gram364_right := by decide +kernel

private def box27031_4_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram364_left.bind (run row27031Orientation.signs 8 0x74204297928182a042a021a0a270a140))).map Grid.toRows)
private def box27031_4_gram365_run0 : Option (Grid 12) := box27031_4_gram365_run0Rows.map Grid.ofRows
private theorem box27031_4_gram365_run0_eq : (box27031_4_gram364_left.bind (run row27031Orientation.signs 8 0x74204297928182a042a021a0a270a140)) = box27031_4_gram365_run0 := by decide +kernel

private theorem box27031_4_gram365_run : box27031_4_gram364_left.bind (run row27031Orientation.signs 8 0x74204297928182a042a021a0a270a140) = box27031_4_gram365_run0 :=
  box27031_4_gram365_run0_eq

def box27031_4_gram365 : Tree 12 := .close 8 0x74204297928182a042a021a0a270a140
private theorem box27031_4_gram365_checked : box27031_4_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram364_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram365_run (by decide +kernel)

private def box27031_4_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram364_right.bind (run row27031Orientation.signs 9 0x74204297928182a042a021a0a2708270a140))).map Grid.toRows)
private def box27031_4_gram366_run0 : Option (Grid 12) := box27031_4_gram366_run0Rows.map Grid.ofRows
private theorem box27031_4_gram366_run0_eq : (box27031_4_gram364_right.bind (run row27031Orientation.signs 9 0x74204297928182a042a021a0a2708270a140)) = box27031_4_gram366_run0 := by decide +kernel

private theorem box27031_4_gram366_run : box27031_4_gram364_right.bind (run row27031Orientation.signs 9 0x74204297928182a042a021a0a2708270a140) = box27031_4_gram366_run0 :=
  box27031_4_gram366_run0_eq

def box27031_4_gram366 : Tree 12 := .close 9 0x74204297928182a042a021a0a2708270a140
private theorem box27031_4_gram366_checked : box27031_4_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram364_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram366_run (by decide +kernel)

def box27031_4_gram364 : Tree 12 := .split 20 0x87a0804384a082a0804384a0804384a0804384a0804384a0804384a09174804384a0a27071407130 0 10 (8114392596346) box27031_4_gram365 box27031_4_gram366
private theorem box27031_4_gram364_checked : box27031_4_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram362_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram364_run box27031_4_gram364_left_eq box27031_4_gram364_right_eq box27031_4_gram365_checked box27031_4_gram366_checked

def box27031_4_gram362 : Tree 12 := .split 8 0x804384a0804384a080a373a0a340a470 0 7 (51931836854992) box27031_4_gram363 box27031_4_gram364
private theorem box27031_4_gram362_checked : box27031_4_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram352_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram362_run box27031_4_gram362_left_eq box27031_4_gram362_right_eq box27031_4_gram363_checked box27031_4_gram364_checked

def box27031_4_gram352 : Tree 12 := .split 2 0x73a0a430 4 7 (-158702531986861) box27031_4_gram353 box27031_4_gram362
private theorem box27031_4_gram352_checked : box27031_4_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram351_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram352_run box27031_4_gram352_left_eq box27031_4_gram352_right_eq box27031_4_gram353_checked box27031_4_gram362_checked

private def box27031_4_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram351_right.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_4_gram367_run0 : Option (Grid 12) := box27031_4_gram367_run0Rows.map Grid.ofRows
private theorem box27031_4_gram367_run0_eq : (box27031_4_gram351_right.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_4_gram367_run0 := by decide +kernel

private theorem box27031_4_gram367_run : box27031_4_gram351_right.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_4_gram367_run0 :=
  box27031_4_gram367_run0_eq

private def box27031_4_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram367_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram367_left : Option (Grid 12) := box27031_4_gram367_leftRows.map Grid.ofRows
private theorem box27031_4_gram367_left_eq : splitChild? row27031Orientation.signs box27031_4_gram367_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram367_left := by decide +kernel

private def box27031_4_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram367_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram367_right : Option (Grid 12) := box27031_4_gram367_rightRows.map Grid.ofRows
private theorem box27031_4_gram367_right_eq : splitChild? row27031Orientation.signs box27031_4_gram367_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram367_right := by decide +kernel

private def box27031_4_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram367_left.bind (run row27031Orientation.signs 11 0x50a4541050a4541050a454a1a140a130a340a4974297))).map Grid.toRows)
private def box27031_4_gram368_run0 : Option (Grid 12) := box27031_4_gram368_run0Rows.map Grid.ofRows
private theorem box27031_4_gram368_run0_eq : (box27031_4_gram367_left.bind (run row27031Orientation.signs 11 0x50a4541050a4541050a454a1a140a130a340a4974297)) = box27031_4_gram368_run0 := by decide +kernel

private theorem box27031_4_gram368_run : box27031_4_gram367_left.bind (run row27031Orientation.signs 11 0x50a4541050a4541050a454a1a140a130a340a4974297) = box27031_4_gram368_run0 :=
  box27031_4_gram368_run0_eq

private def box27031_4_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram368_run0 0 0 0 7 (51931836854992) false).map Grid.toRows)
private def box27031_4_gram368_left : Option (Grid 12) := box27031_4_gram368_leftRows.map Grid.ofRows
private theorem box27031_4_gram368_left_eq : splitChild? row27031Orientation.signs box27031_4_gram368_run0 0 0 0 7 (51931836854992) false = box27031_4_gram368_left := by decide +kernel

private def box27031_4_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram368_run0 0 0 0 7 (51931836854992) true).map Grid.toRows)
private def box27031_4_gram368_right : Option (Grid 12) := box27031_4_gram368_rightRows.map Grid.ofRows
private theorem box27031_4_gram368_right_eq : splitChild? row27031Orientation.signs box27031_4_gram368_run0 0 0 0 7 (51931836854992) true = box27031_4_gram368_right := by decide +kernel

private def box27031_4_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram368_left.bind (run row27031Orientation.signs 18 0xa970a94090a4a974a0549041a470a450541050a49174a0549072a470a450714071305410))).map Grid.toRows)
private def box27031_4_gram369_run0 : Option (Grid 12) := box27031_4_gram369_run0Rows.map Grid.ofRows
private theorem box27031_4_gram369_run0_eq : (box27031_4_gram368_left.bind (run row27031Orientation.signs 18 0xa970a94090a4a974a0549041a470a450541050a49174a0549072a470a450714071305410)) = box27031_4_gram369_run0 := by decide +kernel

private theorem box27031_4_gram369_run : box27031_4_gram368_left.bind (run row27031Orientation.signs 18 0xa970a94090a4a974a0549041a470a450541050a49174a0549072a470a450714071305410) = box27031_4_gram369_run0 :=
  box27031_4_gram369_run0_eq

def box27031_4_gram369 : Tree 12 := .close 18 0xa970a94090a4a974a0549041a470a450541050a49174a0549072a470a450714071305410
private theorem box27031_4_gram369_checked : box27031_4_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram368_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram369_run (by decide +kernel)

private def box27031_4_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram368_right.bind (run row27031Orientation.signs 32 0x97407420429792a490a492a3423142a032a0a970a270213090a4a974a05493419041423132a0a450a340a4302130541050a49174a05432a03270a45073407140a4307130541050a4a05473a073405410))).map Grid.toRows)
private def box27031_4_gram370_run0 : Option (Grid 12) := box27031_4_gram370_run0Rows.map Grid.ofRows
private theorem box27031_4_gram370_run0_eq : (box27031_4_gram368_right.bind (run row27031Orientation.signs 32 0x97407420429792a490a492a3423142a032a0a970a270213090a4a974a05493419041423132a0a450a340a4302130541050a49174a05432a03270a45073407140a4307130541050a4a05473a073405410)) = box27031_4_gram370_run0 := by decide +kernel

private def box27031_4_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram370_run0.bind (run row27031Orientation.signs 8 0x97407420429792a490a492a3423142a0))).map Grid.toRows)
private def box27031_4_gram370_run32 : Option (Grid 12) := box27031_4_gram370_run32Rows.map Grid.ofRows
private theorem box27031_4_gram370_run32_eq : (box27031_4_gram370_run0.bind (run row27031Orientation.signs 8 0x97407420429792a490a492a3423142a0)) = box27031_4_gram370_run32 := by decide +kernel

private theorem box27031_4_gram370_run : box27031_4_gram368_right.bind (run row27031Orientation.signs 40 0x97407420429792a490a492a3423142a032a0a970a270213090a4a974a05493419041423132a0a450a340a4302130541050a49174a05432a03270a45073407140a4307130541050a4a05473a073405410) = box27031_4_gram370_run32 :=
  run_from_eq row27031Orientation.signs 32 8 0x97407420429792a490a492a3423142a032a0a970a270213090a4a974a05493419041423132a0a450a340a4302130541050a49174a05432a03270a45073407140a4307130541050a4a05473a073405410 box27031_4_gram370_run0_eq (box27031_4_gram370_run32_eq)

def box27031_4_gram370 : Tree 12 := .close 40 0x97407420429792a490a492a3423142a032a0a970a270213090a4a974a05493419041423132a0a450a340a4302130541050a49174a05432a03270a45073407140a4307130541050a4a05473a073405410
private theorem box27031_4_gram370_checked : box27031_4_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram368_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram370_run (by decide +kernel)

def box27031_4_gram368 : Tree 12 := .split 11 0x50a4541050a4541050a454a1a140a130a340a4974297 0 7 (51931836854992) box27031_4_gram369 box27031_4_gram370
private theorem box27031_4_gram368_checked : box27031_4_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram367_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram368_run box27031_4_gram368_left_eq box27031_4_gram368_right_eq box27031_4_gram369_checked box27031_4_gram370_checked

private theorem box27031_4_gram371_run : box27031_4_gram367_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram367_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram367_right

private def box27031_4_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram367_right 0 0 0 7 (51931836854992) false).map Grid.toRows)
private def box27031_4_gram371_left : Option (Grid 12) := box27031_4_gram371_leftRows.map Grid.ofRows
private theorem box27031_4_gram371_left_eq : splitChild? row27031Orientation.signs box27031_4_gram367_right 0 0 0 7 (51931836854992) false = box27031_4_gram371_left := by decide +kernel

private def box27031_4_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram367_right 0 0 0 7 (51931836854992) true).map Grid.toRows)
private def box27031_4_gram371_right : Option (Grid 12) := box27031_4_gram371_rightRows.map Grid.ofRows
private theorem box27031_4_gram371_right_eq : splitChild? row27031Orientation.signs box27031_4_gram367_right 0 0 0 7 (51931836854992) true = box27031_4_gram371_right := by decide +kernel

private def box27031_4_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram371_left.bind (run row27031Orientation.signs 20 0x40a5a470541050a4a054541050a4541050a4541050a4541050a4541050a454a1a1405073a4707340))).map Grid.toRows)
private def box27031_4_gram372_run0 : Option (Grid 12) := box27031_4_gram372_run0Rows.map Grid.ofRows
private theorem box27031_4_gram372_run0_eq : (box27031_4_gram371_left.bind (run row27031Orientation.signs 20 0x40a5a470541050a4a054541050a4541050a4541050a4541050a4541050a454a1a1405073a4707340)) = box27031_4_gram372_run0 := by decide +kernel

private theorem box27031_4_gram372_run : box27031_4_gram371_left.bind (run row27031Orientation.signs 20 0x40a5a470541050a4a054541050a4541050a4541050a4541050a4541050a454a1a1405073a4707340) = box27031_4_gram372_run0 :=
  box27031_4_gram372_run0_eq

def box27031_4_gram372 : Tree 12 := .close 20 0x40a5a470541050a4a054541050a4541050a4541050a4541050a4541050a454a1a1405073a4707340
private theorem box27031_4_gram372_checked : box27031_4_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram371_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram372_run (by decide +kernel)

private def box27031_4_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram371_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_4_gram373_run0 : Option (Grid 12) := box27031_4_gram373_run0Rows.map Grid.ofRows
private theorem box27031_4_gram373_run0_eq : (box27031_4_gram371_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_4_gram373_run0 := by decide +kernel

private theorem box27031_4_gram373_run : box27031_4_gram371_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_4_gram373_run0 :=
  box27031_4_gram373_run0_eq

private def box27031_4_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram373_run0 0 0 0 10 (55614271545129) false).map Grid.toRows)
private def box27031_4_gram373_left : Option (Grid 12) := box27031_4_gram373_leftRows.map Grid.ofRows
private theorem box27031_4_gram373_left_eq : splitChild? row27031Orientation.signs box27031_4_gram373_run0 0 0 0 10 (55614271545129) false = box27031_4_gram373_left := by decide +kernel

private def box27031_4_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram373_run0 0 0 0 10 (55614271545129) true).map Grid.toRows)
private def box27031_4_gram373_right : Option (Grid 12) := box27031_4_gram373_rightRows.map Grid.ofRows
private theorem box27031_4_gram373_right_eq : splitChild? row27031Orientation.signs box27031_4_gram373_run0 0 0 0 10 (55614271545129) true = box27031_4_gram373_right := by decide +kernel

private def box27031_4_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram373_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_4_gram374_run0 : Option (Grid 12) := box27031_4_gram374_run0Rows.map Grid.ofRows
private theorem box27031_4_gram374_run0_eq : (box27031_4_gram373_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_4_gram374_run0 := by decide +kernel

private theorem box27031_4_gram374_run : box27031_4_gram373_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_4_gram374_run0 :=
  box27031_4_gram374_run0_eq

private def box27031_4_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram374_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram374_left : Option (Grid 12) := box27031_4_gram374_leftRows.map Grid.ofRows
private theorem box27031_4_gram374_left_eq : splitChild? row27031Orientation.signs box27031_4_gram374_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram374_left := by decide +kernel

private def box27031_4_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram374_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram374_right : Option (Grid 12) := box27031_4_gram374_rightRows.map Grid.ofRows
private theorem box27031_4_gram374_right_eq : splitChild? row27031Orientation.signs box27031_4_gram374_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram374_right := by decide +kernel

private def box27031_4_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram374_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_4_gram375_run0 : Option (Grid 12) := box27031_4_gram375_run0Rows.map Grid.ofRows
private theorem box27031_4_gram375_run0_eq : (box27031_4_gram374_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_4_gram375_run0 := by decide +kernel

private theorem box27031_4_gram375_run : box27031_4_gram374_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_4_gram375_run0 :=
  box27031_4_gram375_run0_eq

def box27031_4_gram375 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_4_gram375_checked : box27031_4_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram374_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram375_run (by decide +kernel)

private def box27031_4_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_4_gram376_run0 : Option (Grid 12) := box27031_4_gram376_run0Rows.map Grid.ofRows
private theorem box27031_4_gram376_run0_eq : (box27031_4_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_4_gram376_run0 := by decide +kernel

private theorem box27031_4_gram376_run : box27031_4_gram374_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_4_gram376_run0 :=
  box27031_4_gram376_run0_eq

def box27031_4_gram376 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_4_gram376_checked : box27031_4_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram374_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram376_run (by decide +kernel)

def box27031_4_gram374 : Tree 12 := .split 1 0xa270 4 7 (-135236266643703) box27031_4_gram375 box27031_4_gram376
private theorem box27031_4_gram374_checked : box27031_4_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram373_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram374_run box27031_4_gram374_left_eq box27031_4_gram374_right_eq box27031_4_gram375_checked box27031_4_gram376_checked

private def box27031_4_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram373_right.bind (run row27031Orientation.signs 21 0x409790a4a9749072a451a940a14092a7a9749072a451a14092a7a974a451a140a451a270a140a430a130))).map Grid.toRows)
private def box27031_4_gram377_run0 : Option (Grid 12) := box27031_4_gram377_run0Rows.map Grid.ofRows
private theorem box27031_4_gram377_run0_eq : (box27031_4_gram373_right.bind (run row27031Orientation.signs 21 0x409790a4a9749072a451a940a14092a7a9749072a451a14092a7a974a451a140a451a270a140a430a130)) = box27031_4_gram377_run0 := by decide +kernel

private theorem box27031_4_gram377_run : box27031_4_gram373_right.bind (run row27031Orientation.signs 21 0x409790a4a9749072a451a940a14092a7a9749072a451a14092a7a974a451a140a451a270a140a430a130) = box27031_4_gram377_run0 :=
  box27031_4_gram377_run0_eq

def box27031_4_gram377 : Tree 12 := .close 21 0x409790a4a9749072a451a940a14092a7a9749072a451a14092a7a974a451a140a451a270a140a430a130
private theorem box27031_4_gram377_checked : box27031_4_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram373_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram377_run (by decide +kernel)

def box27031_4_gram373 : Tree 12 := .split 4 0x9041917471407130 0 10 (55614271545129) box27031_4_gram374 box27031_4_gram377
private theorem box27031_4_gram373_checked : box27031_4_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram371_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram373_run box27031_4_gram373_left_eq box27031_4_gram373_right_eq box27031_4_gram374_checked box27031_4_gram377_checked

def box27031_4_gram371 : Tree 12 := .split 0 0x0 0 7 (51931836854992) box27031_4_gram372 box27031_4_gram373
private theorem box27031_4_gram371_checked : box27031_4_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram367_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram371_run box27031_4_gram371_left_eq box27031_4_gram371_right_eq box27031_4_gram372_checked box27031_4_gram373_checked

def box27031_4_gram367 : Tree 12 := .split 2 0x73a0a430 4 7 (-158702531986861) box27031_4_gram368 box27031_4_gram371
private theorem box27031_4_gram367_checked : box27031_4_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram351_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram367_run box27031_4_gram367_left_eq box27031_4_gram367_right_eq box27031_4_gram368_checked box27031_4_gram371_checked

def box27031_4_gram351 : Tree 12 := .split 2 0x90727340 0 10 (31864332070738) box27031_4_gram352 box27031_4_gram367
private theorem box27031_4_gram351_checked : box27031_4_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram350_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram351_run box27031_4_gram351_left_eq box27031_4_gram351_right_eq box27031_4_gram352_checked box27031_4_gram367_checked

private theorem box27031_4_gram378_run : box27031_4_gram350_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram350_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram350_right

private def box27031_4_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram350_right 0 0 0 10 (31864332070738) false).map Grid.toRows)
private def box27031_4_gram378_left : Option (Grid 12) := box27031_4_gram378_leftRows.map Grid.ofRows
private theorem box27031_4_gram378_left_eq : splitChild? row27031Orientation.signs box27031_4_gram350_right 0 0 0 10 (31864332070738) false = box27031_4_gram378_left := by decide +kernel

private def box27031_4_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram350_right 0 0 0 10 (31864332070738) true).map Grid.toRows)
private def box27031_4_gram378_right : Option (Grid 12) := box27031_4_gram378_rightRows.map Grid.ofRows
private theorem box27031_4_gram378_right_eq : splitChild? row27031Orientation.signs box27031_4_gram350_right 0 0 0 10 (31864332070738) true = box27031_4_gram378_right := by decide +kernel

private def box27031_4_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram378_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_4_gram379_run0 : Option (Grid 12) := box27031_4_gram379_run0Rows.map Grid.ofRows
private theorem box27031_4_gram379_run0_eq : (box27031_4_gram378_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_4_gram379_run0 := by decide +kernel

private theorem box27031_4_gram379_run : box27031_4_gram378_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_4_gram379_run0 :=
  box27031_4_gram379_run0_eq

private def box27031_4_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram379_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram379_left : Option (Grid 12) := box27031_4_gram379_leftRows.map Grid.ofRows
private theorem box27031_4_gram379_left_eq : splitChild? row27031Orientation.signs box27031_4_gram379_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram379_left := by decide +kernel

private def box27031_4_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram379_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram379_right : Option (Grid 12) := box27031_4_gram379_rightRows.map Grid.ofRows
private theorem box27031_4_gram379_right_eq : splitChild? row27031Orientation.signs box27031_4_gram379_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram379_right := by decide +kernel

private def box27031_4_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram379_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_4_gram380_run0 : Option (Grid 12) := box27031_4_gram380_run0Rows.map Grid.ofRows
private theorem box27031_4_gram380_run0_eq : (box27031_4_gram379_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_4_gram380_run0 := by decide +kernel

private theorem box27031_4_gram380_run : box27031_4_gram379_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_4_gram380_run0 :=
  box27031_4_gram380_run0_eq

private def box27031_4_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram380_run0 0 0 0 7 (119286636049816) false).map Grid.toRows)
private def box27031_4_gram380_left : Option (Grid 12) := box27031_4_gram380_leftRows.map Grid.ofRows
private theorem box27031_4_gram380_left_eq : splitChild? row27031Orientation.signs box27031_4_gram380_run0 0 0 0 7 (119286636049816) false = box27031_4_gram380_left := by decide +kernel

private def box27031_4_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram380_run0 0 0 0 7 (119286636049816) true).map Grid.toRows)
private def box27031_4_gram380_right : Option (Grid 12) := box27031_4_gram380_rightRows.map Grid.ofRows
private theorem box27031_4_gram380_right_eq : splitChild? row27031Orientation.signs box27031_4_gram380_run0 0 0 0 7 (119286636049816) true = box27031_4_gram380_right := by decide +kernel

private def box27031_4_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram380_left.bind (run row27031Orientation.signs 3 0x917490727140))).map Grid.toRows)
private def box27031_4_gram381_run0 : Option (Grid 12) := box27031_4_gram381_run0Rows.map Grid.ofRows
private theorem box27031_4_gram381_run0_eq : (box27031_4_gram380_left.bind (run row27031Orientation.signs 3 0x917490727140)) = box27031_4_gram381_run0 := by decide +kernel

private theorem box27031_4_gram381_run : box27031_4_gram380_left.bind (run row27031Orientation.signs 3 0x917490727140) = box27031_4_gram381_run0 :=
  box27031_4_gram381_run0_eq

private def box27031_4_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram381_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram381_left : Option (Grid 12) := box27031_4_gram381_leftRows.map Grid.ofRows
private theorem box27031_4_gram381_left_eq : splitChild? row27031Orientation.signs box27031_4_gram381_run0 0 0 0 10 (8114392596346) false = box27031_4_gram381_left := by decide +kernel

private def box27031_4_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram381_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram381_right : Option (Grid 12) := box27031_4_gram381_rightRows.map Grid.ofRows
private theorem box27031_4_gram381_right_eq : splitChild? row27031Orientation.signs box27031_4_gram381_run0 0 0 0 10 (8114392596346) true = box27031_4_gram381_right := by decide +kernel

private def box27031_4_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram381_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_4_gram382_run0 : Option (Grid 12) := box27031_4_gram382_run0Rows.map Grid.ofRows
private theorem box27031_4_gram382_run0_eq : (box27031_4_gram381_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_4_gram382_run0 := by decide +kernel

private theorem box27031_4_gram382_run : box27031_4_gram381_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_4_gram382_run0 :=
  box27031_4_gram382_run0_eq

private def box27031_4_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram382_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram382_left : Option (Grid 12) := box27031_4_gram382_leftRows.map Grid.ofRows
private theorem box27031_4_gram382_left_eq : splitChild? row27031Orientation.signs box27031_4_gram382_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram382_left := by decide +kernel

private def box27031_4_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram382_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram382_right : Option (Grid 12) := box27031_4_gram382_rightRows.map Grid.ofRows
private theorem box27031_4_gram382_right_eq : splitChild? row27031Orientation.signs box27031_4_gram382_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram382_right := by decide +kernel

private def box27031_4_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram382_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470))).map Grid.toRows)
private def box27031_4_gram383_run0 : Option (Grid 12) := box27031_4_gram383_run0Rows.map Grid.ofRows
private theorem box27031_4_gram383_run0_eq : (box27031_4_gram382_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470)) = box27031_4_gram383_run0 := by decide +kernel

private theorem box27031_4_gram383_run : box27031_4_gram382_left.bind (run row27031Orientation.signs 8 0xa094a974907292a790a7a497a974a470) = box27031_4_gram383_run0 :=
  box27031_4_gram383_run0_eq

def box27031_4_gram383 : Tree 12 := .close 8 0xa094a974907292a790a7a497a974a470
private theorem box27031_4_gram383_checked : box27031_4_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram382_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram383_run (by decide +kernel)

private def box27031_4_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram382_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_4_gram384_run0 : Option (Grid 12) := box27031_4_gram384_run0Rows.map Grid.ofRows
private theorem box27031_4_gram384_run0_eq : (box27031_4_gram382_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140)) = box27031_4_gram384_run0 := by decide +kernel

private theorem box27031_4_gram384_run : box27031_4_gram382_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140) = box27031_4_gram384_run0 :=
  box27031_4_gram384_run0_eq

def box27031_4_gram384 : Tree 12 := .close 8 0xa970a92092a790a4a9749071a4707140
private theorem box27031_4_gram384_checked : box27031_4_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram382_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram384_run (by decide +kernel)

def box27031_4_gram382 : Tree 12 := .split 1 0xa270 4 7 (-182168797330019) box27031_4_gram383 box27031_4_gram384
private theorem box27031_4_gram382_checked : box27031_4_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram381_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram382_run box27031_4_gram382_left_eq box27031_4_gram382_right_eq box27031_4_gram383_checked box27031_4_gram384_checked

private def box27031_4_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram381_right.bind (run row27031Orientation.signs 3 0x9041a270a430))).map Grid.toRows)
private def box27031_4_gram385_run0 : Option (Grid 12) := box27031_4_gram385_run0Rows.map Grid.ofRows
private theorem box27031_4_gram385_run0_eq : (box27031_4_gram381_right.bind (run row27031Orientation.signs 3 0x9041a270a430)) = box27031_4_gram385_run0 := by decide +kernel

private theorem box27031_4_gram385_run : box27031_4_gram381_right.bind (run row27031Orientation.signs 3 0x9041a270a430) = box27031_4_gram385_run0 :=
  box27031_4_gram385_run0_eq

private def box27031_4_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram385_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram385_left : Option (Grid 12) := box27031_4_gram385_leftRows.map Grid.ofRows
private theorem box27031_4_gram385_left_eq : splitChild? row27031Orientation.signs box27031_4_gram385_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram385_left := by decide +kernel

private def box27031_4_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram385_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram385_right : Option (Grid 12) := box27031_4_gram385_rightRows.map Grid.ofRows
private theorem box27031_4_gram385_right_eq : splitChild? row27031Orientation.signs box27031_4_gram385_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram385_right := by decide +kernel

private def box27031_4_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram385_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_4_gram386_run0 : Option (Grid 12) := box27031_4_gram386_run0Rows.map Grid.ofRows
private theorem box27031_4_gram386_run0_eq : (box27031_4_gram385_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_4_gram386_run0 := by decide +kernel

private theorem box27031_4_gram386_run : box27031_4_gram385_left.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_4_gram386_run0 :=
  box27031_4_gram386_run0_eq

def box27031_4_gram386 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_4_gram386_checked : box27031_4_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram385_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram386_run (by decide +kernel)

private def box27031_4_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram385_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_4_gram387_run0 : Option (Grid 12) := box27031_4_gram387_run0Rows.map Grid.ofRows
private theorem box27031_4_gram387_run0_eq : (box27031_4_gram385_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_4_gram387_run0 := by decide +kernel

private theorem box27031_4_gram387_run : box27031_4_gram385_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_4_gram387_run0 :=
  box27031_4_gram387_run0_eq

def box27031_4_gram387 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_4_gram387_checked : box27031_4_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram385_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram387_run (by decide +kernel)

def box27031_4_gram385 : Tree 12 := .split 3 0x9041a270a430 4 7 (-182168797330019) box27031_4_gram386 box27031_4_gram387
private theorem box27031_4_gram385_checked : box27031_4_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram381_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram385_run box27031_4_gram385_left_eq box27031_4_gram385_right_eq box27031_4_gram386_checked box27031_4_gram387_checked

def box27031_4_gram381 : Tree 12 := .split 3 0x917490727140 0 10 (8114392596346) box27031_4_gram382 box27031_4_gram385
private theorem box27031_4_gram381_checked : box27031_4_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram380_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram381_run box27031_4_gram381_left_eq box27031_4_gram381_right_eq box27031_4_gram382_checked box27031_4_gram385_checked

private def box27031_4_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram380_right.bind (run row27031Orientation.signs 2 0x70a29072))).map Grid.toRows)
private def box27031_4_gram388_run0 : Option (Grid 12) := box27031_4_gram388_run0Rows.map Grid.ofRows
private theorem box27031_4_gram388_run0_eq : (box27031_4_gram380_right.bind (run row27031Orientation.signs 2 0x70a29072)) = box27031_4_gram388_run0 := by decide +kernel

private theorem box27031_4_gram388_run : box27031_4_gram380_right.bind (run row27031Orientation.signs 2 0x70a29072) = box27031_4_gram388_run0 :=
  box27031_4_gram388_run0_eq

private def box27031_4_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram388_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram388_left : Option (Grid 12) := box27031_4_gram388_leftRows.map Grid.ofRows
private theorem box27031_4_gram388_left_eq : splitChild? row27031Orientation.signs box27031_4_gram388_run0 0 0 0 10 (8114392596346) false = box27031_4_gram388_left := by decide +kernel

private def box27031_4_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram388_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram388_right : Option (Grid 12) := box27031_4_gram388_rightRows.map Grid.ofRows
private theorem box27031_4_gram388_right_eq : splitChild? row27031Orientation.signs box27031_4_gram388_run0 0 0 0 10 (8114392596346) true = box27031_4_gram388_right := by decide +kernel

private def box27031_4_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram388_left.bind (run row27031Orientation.signs 4 0x9072a470a27090a7))).map Grid.toRows)
private def box27031_4_gram389_run0 : Option (Grid 12) := box27031_4_gram389_run0Rows.map Grid.ofRows
private theorem box27031_4_gram389_run0_eq : (box27031_4_gram388_left.bind (run row27031Orientation.signs 4 0x9072a470a27090a7)) = box27031_4_gram389_run0 := by decide +kernel

private theorem box27031_4_gram389_run : box27031_4_gram388_left.bind (run row27031Orientation.signs 4 0x9072a470a27090a7) = box27031_4_gram389_run0 :=
  box27031_4_gram389_run0_eq

private def box27031_4_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram389_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box27031_4_gram389_left : Option (Grid 12) := box27031_4_gram389_leftRows.map Grid.ofRows
private theorem box27031_4_gram389_left_eq : splitChild? row27031Orientation.signs box27031_4_gram389_run0 0 0 4 7 (-182168797330019) false = box27031_4_gram389_left := by decide +kernel

private def box27031_4_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram389_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box27031_4_gram389_right : Option (Grid 12) := box27031_4_gram389_rightRows.map Grid.ofRows
private theorem box27031_4_gram389_right_eq : splitChild? row27031Orientation.signs box27031_4_gram389_run0 0 0 4 7 (-182168797330019) true = box27031_4_gram389_right := by decide +kernel

private def box27031_4_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram389_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470))).map Grid.toRows)
private def box27031_4_gram390_run0 : Option (Grid 12) := box27031_4_gram390_run0Rows.map Grid.ofRows
private theorem box27031_4_gram390_run0_eq : (box27031_4_gram389_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470)) = box27031_4_gram390_run0 := by decide +kernel

private theorem box27031_4_gram390_run : box27031_4_gram389_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470) = box27031_4_gram390_run0 :=
  box27031_4_gram390_run0_eq

def box27031_4_gram390 : Tree 12 := .close 5 0x907292a790a4a974a470
private theorem box27031_4_gram390_checked : box27031_4_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram389_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram390_run (by decide +kernel)

private def box27031_4_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram389_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_4_gram391_run0 : Option (Grid 12) := box27031_4_gram391_run0Rows.map Grid.ofRows
private theorem box27031_4_gram391_run0_eq : (box27031_4_gram389_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_4_gram391_run0 := by decide +kernel

private theorem box27031_4_gram391_run : box27031_4_gram389_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_4_gram391_run0 :=
  box27031_4_gram391_run0_eq

def box27031_4_gram391 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_4_gram391_checked : box27031_4_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram389_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram391_run (by decide +kernel)

def box27031_4_gram389 : Tree 12 := .split 4 0x9072a470a27090a7 4 7 (-182168797330019) box27031_4_gram390 box27031_4_gram391
private theorem box27031_4_gram389_checked : box27031_4_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram388_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram389_run box27031_4_gram389_left_eq box27031_4_gram389_right_eq box27031_4_gram390_checked box27031_4_gram391_checked

private def box27031_4_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram388_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430))).map Grid.toRows)
private def box27031_4_gram392_run0 : Option (Grid 12) := box27031_4_gram392_run0Rows.map Grid.ofRows
private theorem box27031_4_gram392_run0_eq : (box27031_4_gram388_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430)) = box27031_4_gram392_run0 := by decide +kernel

private theorem box27031_4_gram392_run : box27031_4_gram388_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430) = box27031_4_gram392_run0 :=
  box27031_4_gram392_run0_eq

def box27031_4_gram392 : Tree 12 := .close 8 0x907292a790a4a97470a2a470a270a430
private theorem box27031_4_gram392_checked : box27031_4_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram388_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram392_run (by decide +kernel)

def box27031_4_gram388 : Tree 12 := .split 2 0x70a29072 0 10 (8114392596346) box27031_4_gram389 box27031_4_gram392
private theorem box27031_4_gram388_checked : box27031_4_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram380_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram388_run box27031_4_gram388_left_eq box27031_4_gram388_right_eq box27031_4_gram389_checked box27031_4_gram392_checked

def box27031_4_gram380 : Tree 12 := .split 2 0xa4977194 0 7 (119286636049816) box27031_4_gram381 box27031_4_gram388
private theorem box27031_4_gram380_checked : box27031_4_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram379_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram380_run box27031_4_gram380_left_eq box27031_4_gram380_right_eq box27031_4_gram381_checked box27031_4_gram388_checked

private theorem box27031_4_gram393_run : box27031_4_gram379_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram379_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram379_right

private def box27031_4_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram379_right 0 0 0 7 (119286636049816) false).map Grid.toRows)
private def box27031_4_gram393_left : Option (Grid 12) := box27031_4_gram393_leftRows.map Grid.ofRows
private theorem box27031_4_gram393_left_eq : splitChild? row27031Orientation.signs box27031_4_gram379_right 0 0 0 7 (119286636049816) false = box27031_4_gram393_left := by decide +kernel

private def box27031_4_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram379_right 0 0 0 7 (119286636049816) true).map Grid.toRows)
private def box27031_4_gram393_right : Option (Grid 12) := box27031_4_gram393_rightRows.map Grid.ofRows
private theorem box27031_4_gram393_right_eq : splitChild? row27031Orientation.signs box27031_4_gram379_right 0 0 0 7 (119286636049816) true = box27031_4_gram393_right := by decide +kernel

private def box27031_4_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram393_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340))).map Grid.toRows)
private def box27031_4_gram394_run0 : Option (Grid 12) := box27031_4_gram394_run0Rows.map Grid.ofRows
private theorem box27031_4_gram394_run0_eq : (box27031_4_gram393_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340)) = box27031_4_gram394_run0 := by decide +kernel

private theorem box27031_4_gram394_run : box27031_4_gram393_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340) = box27031_4_gram394_run0 :=
  box27031_4_gram394_run0_eq

private def box27031_4_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram394_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram394_left : Option (Grid 12) := box27031_4_gram394_leftRows.map Grid.ofRows
private theorem box27031_4_gram394_left_eq : splitChild? row27031Orientation.signs box27031_4_gram394_run0 0 0 0 10 (8114392596346) false = box27031_4_gram394_left := by decide +kernel

private def box27031_4_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram394_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram394_right : Option (Grid 12) := box27031_4_gram394_rightRows.map Grid.ofRows
private theorem box27031_4_gram394_right_eq : splitChild? row27031Orientation.signs box27031_4_gram394_run0 0 0 0 10 (8114392596346) true = box27031_4_gram394_right := by decide +kernel

private def box27031_4_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram394_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_4_gram395_run0 : Option (Grid 12) := box27031_4_gram395_run0Rows.map Grid.ofRows
private theorem box27031_4_gram395_run0_eq : (box27031_4_gram394_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270)) = box27031_4_gram395_run0 := by decide +kernel

private theorem box27031_4_gram395_run : box27031_4_gram394_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270) = box27031_4_gram395_run0 :=
  box27031_4_gram395_run0_eq

def box27031_4_gram395 : Tree 12 := .close 8 0x429792a1a97121a0a14042a0a470a270
private theorem box27031_4_gram395_checked : box27031_4_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram394_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram395_run (by decide +kernel)

private def box27031_4_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram394_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_4_gram396_run0 : Option (Grid 12) := box27031_4_gram396_run0Rows.map Grid.ofRows
private theorem box27031_4_gram396_run0_eq : (box27031_4_gram394_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_4_gram396_run0 := by decide +kernel

private theorem box27031_4_gram396_run : box27031_4_gram394_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_4_gram396_run0 :=
  box27031_4_gram396_run0_eq

private def box27031_4_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram396_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram396_left : Option (Grid 12) := box27031_4_gram396_leftRows.map Grid.ofRows
private theorem box27031_4_gram396_left_eq : splitChild? row27031Orientation.signs box27031_4_gram396_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram396_left := by decide +kernel

private def box27031_4_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram396_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram396_right : Option (Grid 12) := box27031_4_gram396_rightRows.map Grid.ofRows
private theorem box27031_4_gram396_right_eq : splitChild? row27031Orientation.signs box27031_4_gram396_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram396_right := by decide +kernel

private def box27031_4_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram396_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470))).map Grid.toRows)
private def box27031_4_gram397_run0 : Option (Grid 12) := box27031_4_gram397_run0Rows.map Grid.ofRows
private theorem box27031_4_gram397_run0_eq : (box27031_4_gram396_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470)) = box27031_4_gram397_run0 := by decide +kernel

private theorem box27031_4_gram397_run : box27031_4_gram396_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470) = box27031_4_gram397_run0 :=
  box27031_4_gram397_run0_eq

def box27031_4_gram397 : Tree 12 := .close 8 0x907292a0a970924090a4a97442a0a470
private theorem box27031_4_gram397_checked : box27031_4_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram396_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram397_run (by decide +kernel)

private def box27031_4_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram396_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_4_gram398_run0 : Option (Grid 12) := box27031_4_gram398_run0Rows.map Grid.ofRows
private theorem box27031_4_gram398_run0_eq : (box27031_4_gram396_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_4_gram398_run0 := by decide +kernel

private theorem box27031_4_gram398_run : box27031_4_gram396_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_4_gram398_run0 :=
  box27031_4_gram398_run0_eq

def box27031_4_gram398 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_4_gram398_checked : box27031_4_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram396_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram398_run (by decide +kernel)

def box27031_4_gram396 : Tree 12 := .split 1 0xa270 4 7 (-135236266643703) box27031_4_gram397 box27031_4_gram398
private theorem box27031_4_gram396_checked : box27031_4_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram394_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram396_run box27031_4_gram396_left_eq box27031_4_gram396_right_eq box27031_4_gram397_checked box27031_4_gram398_checked

def box27031_4_gram394 : Tree 12 := .split 6 0x904191747140713073a07340 0 10 (8114392596346) box27031_4_gram395 box27031_4_gram396
private theorem box27031_4_gram394_checked : box27031_4_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram393_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram394_run box27031_4_gram394_left_eq box27031_4_gram394_right_eq box27031_4_gram395_checked box27031_4_gram396_checked

private def box27031_4_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram393_right.bind (run row27031Orientation.signs 1 0x70a2))).map Grid.toRows)
private def box27031_4_gram399_run0 : Option (Grid 12) := box27031_4_gram399_run0Rows.map Grid.ofRows
private theorem box27031_4_gram399_run0_eq : (box27031_4_gram393_right.bind (run row27031Orientation.signs 1 0x70a2)) = box27031_4_gram399_run0 := by decide +kernel

private theorem box27031_4_gram399_run : box27031_4_gram393_right.bind (run row27031Orientation.signs 1 0x70a2) = box27031_4_gram399_run0 :=
  box27031_4_gram399_run0_eq

private def box27031_4_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram399_run0 0 0 0 10 (8114392596346) false).map Grid.toRows)
private def box27031_4_gram399_left : Option (Grid 12) := box27031_4_gram399_leftRows.map Grid.ofRows
private theorem box27031_4_gram399_left_eq : splitChild? row27031Orientation.signs box27031_4_gram399_run0 0 0 0 10 (8114392596346) false = box27031_4_gram399_left := by decide +kernel

private def box27031_4_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram399_run0 0 0 0 10 (8114392596346) true).map Grid.toRows)
private def box27031_4_gram399_right : Option (Grid 12) := box27031_4_gram399_rightRows.map Grid.ofRows
private theorem box27031_4_gram399_right_eq : splitChild? row27031Orientation.signs box27031_4_gram399_run0 0 0 0 10 (8114392596346) true = box27031_4_gram399_right := by decide +kernel

private def box27031_4_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram399_left.bind (run row27031Orientation.signs 6 0xa270713070a273a0a2707340))).map Grid.toRows)
private def box27031_4_gram400_run0 : Option (Grid 12) := box27031_4_gram400_run0Rows.map Grid.ofRows
private theorem box27031_4_gram400_run0_eq : (box27031_4_gram399_left.bind (run row27031Orientation.signs 6 0xa270713070a273a0a2707340)) = box27031_4_gram400_run0 := by decide +kernel

private theorem box27031_4_gram400_run : box27031_4_gram399_left.bind (run row27031Orientation.signs 6 0xa270713070a273a0a2707340) = box27031_4_gram400_run0 :=
  box27031_4_gram400_run0_eq

private def box27031_4_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram400_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram400_left : Option (Grid 12) := box27031_4_gram400_leftRows.map Grid.ofRows
private theorem box27031_4_gram400_left_eq : splitChild? row27031Orientation.signs box27031_4_gram400_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram400_left := by decide +kernel

private def box27031_4_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram400_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram400_right : Option (Grid 12) := box27031_4_gram400_rightRows.map Grid.ofRows
private theorem box27031_4_gram400_right_eq : splitChild? row27031Orientation.signs box27031_4_gram400_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram400_right := by decide +kernel

private def box27031_4_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram400_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470))).map Grid.toRows)
private def box27031_4_gram401_run0 : Option (Grid 12) := box27031_4_gram401_run0Rows.map Grid.ofRows
private theorem box27031_4_gram401_run0_eq : (box27031_4_gram400_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470)) = box27031_4_gram401_run0 := by decide +kernel

private theorem box27031_4_gram401_run : box27031_4_gram400_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470) = box27031_4_gram401_run0 :=
  box27031_4_gram401_run0_eq

def box27031_4_gram401 : Tree 12 := .close 6 0xa0949074907292a7a974a470
private theorem box27031_4_gram401_checked : box27031_4_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram400_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram401_run (by decide +kernel)

private def box27031_4_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram400_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_4_gram402_run0 : Option (Grid 12) := box27031_4_gram402_run0Rows.map Grid.ofRows
private theorem box27031_4_gram402_run0_eq : (box27031_4_gram400_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_4_gram402_run0 := by decide +kernel

private theorem box27031_4_gram402_run : box27031_4_gram400_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_4_gram402_run0 :=
  box27031_4_gram402_run0_eq

def box27031_4_gram402 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_4_gram402_checked : box27031_4_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram400_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram402_run (by decide +kernel)

def box27031_4_gram400 : Tree 12 := .split 6 0xa270713070a273a0a2707340 4 7 (-135236266643703) box27031_4_gram401 box27031_4_gram402
private theorem box27031_4_gram400_checked : box27031_4_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram399_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram400_run box27031_4_gram400_left_eq box27031_4_gram400_right_eq box27031_4_gram401_checked box27031_4_gram402_checked

private def box27031_4_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram399_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_4_gram403_run0 : Option (Grid 12) := box27031_4_gram403_run0Rows.map Grid.ofRows
private theorem box27031_4_gram403_run0_eq : (box27031_4_gram399_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430)) = box27031_4_gram403_run0 := by decide +kernel

private theorem box27031_4_gram403_run : box27031_4_gram399_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430) = box27031_4_gram403_run0 :=
  box27031_4_gram403_run0_eq

def box27031_4_gram403 : Tree 12 := .close 11 0x72407420429792a7a97442a0a470a27070a2a270a430
private theorem box27031_4_gram403_checked : box27031_4_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram399_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram403_run (by decide +kernel)

def box27031_4_gram399 : Tree 12 := .split 1 0x70a2 0 10 (8114392596346) box27031_4_gram400 box27031_4_gram403
private theorem box27031_4_gram399_checked : box27031_4_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram393_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram399_run box27031_4_gram399_left_eq box27031_4_gram399_right_eq box27031_4_gram400_checked box27031_4_gram403_checked

def box27031_4_gram393 : Tree 12 := .split 0 0x0 0 7 (119286636049816) box27031_4_gram394 box27031_4_gram399
private theorem box27031_4_gram393_checked : box27031_4_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram379_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram393_run box27031_4_gram393_left_eq box27031_4_gram393_right_eq box27031_4_gram394_checked box27031_4_gram399_checked

def box27031_4_gram379 : Tree 12 := .split 1 0xa430 4 7 (-158702531986861) box27031_4_gram380 box27031_4_gram393
private theorem box27031_4_gram379_checked : box27031_4_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram378_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram379_run box27031_4_gram379_left_eq box27031_4_gram379_right_eq box27031_4_gram380_checked box27031_4_gram393_checked

private def box27031_4_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram378_right.bind (run row27031Orientation.signs 8 0x713070a2a470a270734070a273a0a430))).map Grid.toRows)
private def box27031_4_gram404_run0 : Option (Grid 12) := box27031_4_gram404_run0Rows.map Grid.ofRows
private theorem box27031_4_gram404_run0_eq : (box27031_4_gram378_right.bind (run row27031Orientation.signs 8 0x713070a2a470a270734070a273a0a430)) = box27031_4_gram404_run0 := by decide +kernel

private theorem box27031_4_gram404_run : box27031_4_gram378_right.bind (run row27031Orientation.signs 8 0x713070a2a470a270734070a273a0a430) = box27031_4_gram404_run0 :=
  box27031_4_gram404_run0_eq

private def box27031_4_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram404_run0 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box27031_4_gram404_left : Option (Grid 12) := box27031_4_gram404_leftRows.map Grid.ofRows
private theorem box27031_4_gram404_left_eq : splitChild? row27031Orientation.signs box27031_4_gram404_run0 0 0 4 7 (-158702531986861) false = box27031_4_gram404_left := by decide +kernel

private def box27031_4_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram404_run0 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box27031_4_gram404_right : Option (Grid 12) := box27031_4_gram404_rightRows.map Grid.ofRows
private theorem box27031_4_gram404_right_eq : splitChild? row27031Orientation.signs box27031_4_gram404_run0 0 0 4 7 (-158702531986861) true = box27031_4_gram404_right := by decide +kernel

private def box27031_4_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram404_left.bind (run row27031Orientation.signs 15 0xa497a940907292a790a4a273327070a2a273a34090a7a974a47032707340))).map Grid.toRows)
private def box27031_4_gram405_run0 : Option (Grid 12) := box27031_4_gram405_run0Rows.map Grid.ofRows
private theorem box27031_4_gram405_run0_eq : (box27031_4_gram404_left.bind (run row27031Orientation.signs 15 0xa497a940907292a790a4a273327070a2a273a34090a7a974a47032707340)) = box27031_4_gram405_run0 := by decide +kernel

private theorem box27031_4_gram405_run : box27031_4_gram404_left.bind (run row27031Orientation.signs 15 0xa497a940907292a790a4a273327070a2a273a34090a7a974a47032707340) = box27031_4_gram405_run0 :=
  box27031_4_gram405_run0_eq

def box27031_4_gram405 : Tree 12 := .close 15 0xa497a940907292a790a4a273327070a2a273a34090a7a974a47032707340
private theorem box27031_4_gram405_checked : box27031_4_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram404_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram405_run (by decide +kernel)

private theorem box27031_4_gram406_run : box27031_4_gram404_right.bind (run row27031Orientation.signs 0 0x0) = box27031_4_gram404_right :=
  run_from_zero row27031Orientation.signs 0 box27031_4_gram404_right

private def box27031_4_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram404_right 0 0 0 10 (55614271545129) false).map Grid.toRows)
private def box27031_4_gram406_left : Option (Grid 12) := box27031_4_gram406_leftRows.map Grid.ofRows
private theorem box27031_4_gram406_left_eq : splitChild? row27031Orientation.signs box27031_4_gram404_right 0 0 0 10 (55614271545129) false = box27031_4_gram406_left := by decide +kernel

private def box27031_4_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram404_right 0 0 0 10 (55614271545129) true).map Grid.toRows)
private def box27031_4_gram406_right : Option (Grid 12) := box27031_4_gram406_rightRows.map Grid.ofRows
private theorem box27031_4_gram406_right_eq : splitChild? row27031Orientation.signs box27031_4_gram404_right 0 0 0 10 (55614271545129) true = box27031_4_gram406_right := by decide +kernel

private def box27031_4_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram406_left.bind (run row27031Orientation.signs 10 0x70a293419041a470a2709174714070a2a270a430))).map Grid.toRows)
private def box27031_4_gram407_run0 : Option (Grid 12) := box27031_4_gram407_run0Rows.map Grid.ofRows
private theorem box27031_4_gram407_run0_eq : (box27031_4_gram406_left.bind (run row27031Orientation.signs 10 0x70a293419041a470a2709174714070a2a270a430)) = box27031_4_gram407_run0 := by decide +kernel

private theorem box27031_4_gram407_run : box27031_4_gram406_left.bind (run row27031Orientation.signs 10 0x70a293419041a470a2709174714070a2a270a430) = box27031_4_gram407_run0 :=
  box27031_4_gram407_run0_eq

private def box27031_4_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram407_run0 0 0 4 7 (-135236266643703) false).map Grid.toRows)
private def box27031_4_gram407_left : Option (Grid 12) := box27031_4_gram407_leftRows.map Grid.ofRows
private theorem box27031_4_gram407_left_eq : splitChild? row27031Orientation.signs box27031_4_gram407_run0 0 0 4 7 (-135236266643703) false = box27031_4_gram407_left := by decide +kernel

private def box27031_4_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_4_gram407_run0 0 0 4 7 (-135236266643703) true).map Grid.toRows)
private def box27031_4_gram407_right : Option (Grid 12) := box27031_4_gram407_rightRows.map Grid.ofRows
private theorem box27031_4_gram407_right_eq : splitChild? row27031Orientation.signs box27031_4_gram407_run0 0 0 4 7 (-135236266643703) true = box27031_4_gram407_right := by decide +kernel

private def box27031_4_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram407_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_4_gram408_run0 : Option (Grid 12) := box27031_4_gram408_run0Rows.map Grid.ofRows
private theorem box27031_4_gram408_run0_eq : (box27031_4_gram407_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_4_gram408_run0 := by decide +kernel

private theorem box27031_4_gram408_run : box27031_4_gram407_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_4_gram408_run0 :=
  box27031_4_gram408_run0_eq

def box27031_4_gram408 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_4_gram408_checked : box27031_4_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram407_left = true :=
  Tree.checkToFrom_close_eq box27031_4_gram408_run (by decide +kernel)

private def box27031_4_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram407_right.bind (run row27031Orientation.signs 8 0x90749072903192a790a7a97491747140))).map Grid.toRows)
private def box27031_4_gram409_run0 : Option (Grid 12) := box27031_4_gram409_run0Rows.map Grid.ofRows
private theorem box27031_4_gram409_run0_eq : (box27031_4_gram407_right.bind (run row27031Orientation.signs 8 0x90749072903192a790a7a97491747140)) = box27031_4_gram409_run0 := by decide +kernel

private theorem box27031_4_gram409_run : box27031_4_gram407_right.bind (run row27031Orientation.signs 8 0x90749072903192a790a7a97491747140) = box27031_4_gram409_run0 :=
  box27031_4_gram409_run0_eq

def box27031_4_gram409 : Tree 12 := .close 8 0x90749072903192a790a7a97491747140
private theorem box27031_4_gram409_checked : box27031_4_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram407_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram409_run (by decide +kernel)

def box27031_4_gram407 : Tree 12 := .split 10 0x70a293419041a470a2709174714070a2a270a430 4 7 (-135236266643703) box27031_4_gram408 box27031_4_gram409
private theorem box27031_4_gram407_checked : box27031_4_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram406_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram407_run box27031_4_gram407_left_eq box27031_4_gram407_right_eq box27031_4_gram408_checked box27031_4_gram409_checked

private def box27031_4_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_4_gram406_right.bind (run row27031Orientation.signs 8 0x504154a050a454a1a470a140a430a130))).map Grid.toRows)
private def box27031_4_gram410_run0 : Option (Grid 12) := box27031_4_gram410_run0Rows.map Grid.ofRows
private theorem box27031_4_gram410_run0_eq : (box27031_4_gram406_right.bind (run row27031Orientation.signs 8 0x504154a050a454a1a470a140a430a130)) = box27031_4_gram410_run0 := by decide +kernel

private theorem box27031_4_gram410_run : box27031_4_gram406_right.bind (run row27031Orientation.signs 8 0x504154a050a454a1a470a140a430a130) = box27031_4_gram410_run0 :=
  box27031_4_gram410_run0_eq

def box27031_4_gram410 : Tree 12 := .close 8 0x504154a050a454a1a470a140a430a130
private theorem box27031_4_gram410_checked : box27031_4_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram406_right = true :=
  Tree.checkToFrom_close_eq box27031_4_gram410_run (by decide +kernel)

def box27031_4_gram406 : Tree 12 := .split 0 0x0 0 10 (55614271545129) box27031_4_gram407 box27031_4_gram410
private theorem box27031_4_gram406_checked : box27031_4_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram404_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram406_run box27031_4_gram406_left_eq box27031_4_gram406_right_eq box27031_4_gram407_checked box27031_4_gram410_checked

def box27031_4_gram404 : Tree 12 := .split 8 0x713070a2a470a270734070a273a0a430 4 7 (-158702531986861) box27031_4_gram405 box27031_4_gram406
private theorem box27031_4_gram404_checked : box27031_4_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram378_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram404_run box27031_4_gram404_left_eq box27031_4_gram404_right_eq box27031_4_gram405_checked box27031_4_gram406_checked

def box27031_4_gram378 : Tree 12 := .split 0 0x0 0 10 (31864332070738) box27031_4_gram379 box27031_4_gram404
private theorem box27031_4_gram378_checked : box27031_4_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram350_right = true :=
  Tree.checkToFrom_split_eq box27031_4_gram378_run box27031_4_gram378_left_eq box27031_4_gram378_right_eq box27031_4_gram379_checked box27031_4_gram404_checked

def box27031_4_gram350 : Tree 12 := .split 1 0xa497 0 7 (85958733782075) box27031_4_gram351 box27031_4_gram378
theorem box27031_4_gram350_checked : box27031_4_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_4_gram349_left = true :=
  Tree.checkToFrom_split_eq box27031_4_gram350_run box27031_4_gram350_left_eq box27031_4_gram350_right_eq box27031_4_gram351_checked box27031_4_gram378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
