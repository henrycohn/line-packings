module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_3_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram347_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_3_gram348_run0 : Option (Grid 12) := box27031_3_gram348_run0Rows.map Grid.ofRows
private theorem box27031_3_gram348_run0_eq : (box27031_3_gram347_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_3_gram348_run0 := by decide +kernel

private theorem box27031_3_gram348_run : box27031_3_gram347_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_3_gram348_run0 :=
  box27031_3_gram348_run0_eq

private def box27031_3_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram348_run0 0 0 0 7 (85181993922612) false).map Grid.toRows)
private def box27031_3_gram348_left : Option (Grid 12) := box27031_3_gram348_leftRows.map Grid.ofRows
private theorem box27031_3_gram348_left_eq : splitChild? row27031Orientation.signs box27031_3_gram348_run0 0 0 0 7 (85181993922612) false = box27031_3_gram348_left := by decide +kernel

private def box27031_3_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram348_run0 0 0 0 7 (85181993922612) true).map Grid.toRows)
private def box27031_3_gram348_right : Option (Grid 12) := box27031_3_gram348_rightRows.map Grid.ofRows
private theorem box27031_3_gram348_right_eq : splitChild? row27031Orientation.signs box27031_3_gram348_run0 0 0 0 7 (85181993922612) true = box27031_3_gram348_right := by decide +kernel

private def box27031_3_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram348_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_3_gram349_run0 : Option (Grid 12) := box27031_3_gram349_run0Rows.map Grid.ofRows
private theorem box27031_3_gram349_run0_eq : (box27031_3_gram348_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_3_gram349_run0 := by decide +kernel

private theorem box27031_3_gram349_run : box27031_3_gram348_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_3_gram349_run0 :=
  box27031_3_gram349_run0_eq

private def box27031_3_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram349_run0 0 0 0 10 (32721792207815) false).map Grid.toRows)
private def box27031_3_gram349_left : Option (Grid 12) := box27031_3_gram349_leftRows.map Grid.ofRows
private theorem box27031_3_gram349_left_eq : splitChild? row27031Orientation.signs box27031_3_gram349_run0 0 0 0 10 (32721792207815) false = box27031_3_gram349_left := by decide +kernel

private def box27031_3_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram349_run0 0 0 0 10 (32721792207815) true).map Grid.toRows)
private def box27031_3_gram349_right : Option (Grid 12) := box27031_3_gram349_rightRows.map Grid.ofRows
private theorem box27031_3_gram349_right_eq : splitChild? row27031Orientation.signs box27031_3_gram349_run0 0 0 0 10 (32721792207815) true = box27031_3_gram349_right := by decide +kernel

private def box27031_3_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram349_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram350_run0 : Option (Grid 12) := box27031_3_gram350_run0Rows.map Grid.ofRows
private theorem box27031_3_gram350_run0_eq : (box27031_3_gram349_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram350_run0 := by decide +kernel

private theorem box27031_3_gram350_run : box27031_3_gram349_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram350_run0 :=
  box27031_3_gram350_run0_eq

private def box27031_3_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram350_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram350_left : Option (Grid 12) := box27031_3_gram350_leftRows.map Grid.ofRows
private theorem box27031_3_gram350_left_eq : splitChild? row27031Orientation.signs box27031_3_gram350_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram350_left := by decide +kernel

private def box27031_3_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram350_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram350_right : Option (Grid 12) := box27031_3_gram350_rightRows.map Grid.ofRows
private theorem box27031_3_gram350_right_eq : splitChild? row27031Orientation.signs box27031_3_gram350_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram350_right := by decide +kernel

private def box27031_3_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram350_left.bind (run row27031Orientation.signs 2 0xa497a470))).map Grid.toRows)
private def box27031_3_gram351_run0 : Option (Grid 12) := box27031_3_gram351_run0Rows.map Grid.ofRows
private theorem box27031_3_gram351_run0_eq : (box27031_3_gram350_left.bind (run row27031Orientation.signs 2 0xa497a470)) = box27031_3_gram351_run0 := by decide +kernel

private theorem box27031_3_gram351_run : box27031_3_gram350_left.bind (run row27031Orientation.signs 2 0xa497a470) = box27031_3_gram351_run0 :=
  box27031_3_gram351_run0_eq

private def box27031_3_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram351_run0 0 0 0 7 (51005129539627) false).map Grid.toRows)
private def box27031_3_gram351_left : Option (Grid 12) := box27031_3_gram351_leftRows.map Grid.ofRows
private theorem box27031_3_gram351_left_eq : splitChild? row27031Orientation.signs box27031_3_gram351_run0 0 0 0 7 (51005129539627) false = box27031_3_gram351_left := by decide +kernel

private def box27031_3_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram351_run0 0 0 0 7 (51005129539627) true).map Grid.toRows)
private def box27031_3_gram351_right : Option (Grid 12) := box27031_3_gram351_rightRows.map Grid.ofRows
private theorem box27031_3_gram351_right_eq : splitChild? row27031Orientation.signs box27031_3_gram351_run0 0 0 0 7 (51005129539627) true = box27031_3_gram351_right := by decide +kernel

private def box27031_3_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram351_left.bind (run row27031Orientation.signs 10 0xa09790a4a97474a0a94090a7a497a97474a0a470))).map Grid.toRows)
private def box27031_3_gram352_run0 : Option (Grid 12) := box27031_3_gram352_run0Rows.map Grid.ofRows
private theorem box27031_3_gram352_run0_eq : (box27031_3_gram351_left.bind (run row27031Orientation.signs 10 0xa09790a4a97474a0a94090a7a497a97474a0a470)) = box27031_3_gram352_run0 := by decide +kernel

private theorem box27031_3_gram352_run : box27031_3_gram351_left.bind (run row27031Orientation.signs 10 0xa09790a4a97474a0a94090a7a497a97474a0a470) = box27031_3_gram352_run0 :=
  box27031_3_gram352_run0_eq

def box27031_3_gram352 : Tree 12 := .close 10 0xa09790a4a97474a0a94090a7a497a97474a0a470
private theorem box27031_3_gram352_checked : box27031_3_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram351_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram352_run (by decide +kernel)

private def box27031_3_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram351_right.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_3_gram353_run0 : Option (Grid 12) := box27031_3_gram353_run0Rows.map Grid.ofRows
private theorem box27031_3_gram353_run0_eq : (box27031_3_gram351_right.bind (run row27031Orientation.signs 1 0x7340)) = box27031_3_gram353_run0 := by decide +kernel

private theorem box27031_3_gram353_run : box27031_3_gram351_right.bind (run row27031Orientation.signs 1 0x7340) = box27031_3_gram353_run0 :=
  box27031_3_gram353_run0_eq

private def box27031_3_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram353_run0 0 0 0 10 (8923050310409) false).map Grid.toRows)
private def box27031_3_gram353_left : Option (Grid 12) := box27031_3_gram353_leftRows.map Grid.ofRows
private theorem box27031_3_gram353_left_eq : splitChild? row27031Orientation.signs box27031_3_gram353_run0 0 0 0 10 (8923050310409) false = box27031_3_gram353_left := by decide +kernel

private def box27031_3_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram353_run0 0 0 0 10 (8923050310409) true).map Grid.toRows)
private def box27031_3_gram353_right : Option (Grid 12) := box27031_3_gram353_rightRows.map Grid.ofRows
private theorem box27031_3_gram353_right_eq : splitChild? row27031Orientation.signs box27031_3_gram353_run0 0 0 0 10 (8923050310409) true = box27031_3_gram353_right := by decide +kernel

private def box27031_3_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram353_left.bind (run row27031Orientation.signs 7 0x904191747140713073a0a340a470))).map Grid.toRows)
private def box27031_3_gram354_run0 : Option (Grid 12) := box27031_3_gram354_run0Rows.map Grid.ofRows
private theorem box27031_3_gram354_run0_eq : (box27031_3_gram353_left.bind (run row27031Orientation.signs 7 0x904191747140713073a0a340a470)) = box27031_3_gram354_run0 := by decide +kernel

private theorem box27031_3_gram354_run : box27031_3_gram353_left.bind (run row27031Orientation.signs 7 0x904191747140713073a0a340a470) = box27031_3_gram354_run0 :=
  box27031_3_gram354_run0_eq

private def box27031_3_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram354_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram354_left : Option (Grid 12) := box27031_3_gram354_leftRows.map Grid.ofRows
private theorem box27031_3_gram354_left_eq : splitChild? row27031Orientation.signs box27031_3_gram354_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram354_left := by decide +kernel

private def box27031_3_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram354_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram354_right : Option (Grid 12) := box27031_3_gram354_rightRows.map Grid.ofRows
private theorem box27031_3_gram354_right_eq : splitChild? row27031Orientation.signs box27031_3_gram354_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram354_right := by decide +kernel

private def box27031_3_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram354_left.bind (run row27031Orientation.signs 3 0x974090a4a974))).map Grid.toRows)
private def box27031_3_gram355_run0 : Option (Grid 12) := box27031_3_gram355_run0Rows.map Grid.ofRows
private theorem box27031_3_gram355_run0_eq : (box27031_3_gram354_left.bind (run row27031Orientation.signs 3 0x974090a4a974)) = box27031_3_gram355_run0 := by decide +kernel

private theorem box27031_3_gram355_run : box27031_3_gram354_left.bind (run row27031Orientation.signs 3 0x974090a4a974) = box27031_3_gram355_run0 :=
  box27031_3_gram355_run0_eq

def box27031_3_gram355 : Tree 12 := .close 3 0x974090a4a974
private theorem box27031_3_gram355_checked : box27031_3_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram354_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram355_run (by decide +kernel)

private def box27031_3_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram354_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_3_gram356_run0 : Option (Grid 12) := box27031_3_gram356_run0Rows.map Grid.ofRows
private theorem box27031_3_gram356_run0_eq : (box27031_3_gram354_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_3_gram356_run0 := by decide +kernel

private theorem box27031_3_gram356_run : box27031_3_gram354_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_3_gram356_run0 :=
  box27031_3_gram356_run0_eq

def box27031_3_gram356 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_3_gram356_checked : box27031_3_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram354_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram356_run (by decide +kernel)

def box27031_3_gram354 : Tree 12 := .split 7 0x904191747140713073a0a340a470 4 7 (-181710956565045) box27031_3_gram355 box27031_3_gram356
private theorem box27031_3_gram354_checked : box27031_3_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram353_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram354_run box27031_3_gram354_left_eq box27031_3_gram354_right_eq box27031_3_gram355_checked box27031_3_gram356_checked

private def box27031_3_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram353_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a270))).map Grid.toRows)
private def box27031_3_gram357_run0 : Option (Grid 12) := box27031_3_gram357_run0Rows.map Grid.ofRows
private theorem box27031_3_gram357_run0_eq : (box27031_3_gram353_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a270)) = box27031_3_gram357_run0 := by decide +kernel

private theorem box27031_3_gram357_run : box27031_3_gram353_right.bind (run row27031Orientation.signs 6 0x904191747140713073a0a270) = box27031_3_gram357_run0 :=
  box27031_3_gram357_run0_eq

private def box27031_3_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram357_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram357_left : Option (Grid 12) := box27031_3_gram357_leftRows.map Grid.ofRows
private theorem box27031_3_gram357_left_eq : splitChild? row27031Orientation.signs box27031_3_gram357_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram357_left := by decide +kernel

private def box27031_3_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram357_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram357_right : Option (Grid 12) := box27031_3_gram357_rightRows.map Grid.ofRows
private theorem box27031_3_gram357_right_eq : splitChild? row27031Orientation.signs box27031_3_gram357_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram357_right := by decide +kernel

private def box27031_3_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram357_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974))).map Grid.toRows)
private def box27031_3_gram358_run0 : Option (Grid 12) := box27031_3_gram358_run0Rows.map Grid.ofRows
private theorem box27031_3_gram358_run0_eq : (box27031_3_gram357_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974)) = box27031_3_gram358_run0 := by decide +kernel

private theorem box27031_3_gram358_run : box27031_3_gram357_left.bind (run row27031Orientation.signs 6 0x9074907292a0a97090a4a974) = box27031_3_gram358_run0 :=
  box27031_3_gram358_run0_eq

def box27031_3_gram358 : Tree 12 := .close 6 0x9074907292a0a97090a4a974
private theorem box27031_3_gram358_checked : box27031_3_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram357_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram358_run (by decide +kernel)

private def box27031_3_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram357_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram359_run0 : Option (Grid 12) := box27031_3_gram359_run0Rows.map Grid.ofRows
private theorem box27031_3_gram359_run0_eq : (box27031_3_gram357_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470)) = box27031_3_gram359_run0 := by decide +kernel

private theorem box27031_3_gram359_run : box27031_3_gram357_right.bind (run row27031Orientation.signs 5 0xa92092a790a4a974a470) = box27031_3_gram359_run0 :=
  box27031_3_gram359_run0_eq

def box27031_3_gram359 : Tree 12 := .close 5 0xa92092a790a4a974a470
private theorem box27031_3_gram359_checked : box27031_3_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram357_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram359_run (by decide +kernel)

def box27031_3_gram357 : Tree 12 := .split 6 0x904191747140713073a0a270 4 7 (-181710956565045) box27031_3_gram358 box27031_3_gram359
private theorem box27031_3_gram357_checked : box27031_3_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram353_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram357_run box27031_3_gram357_left_eq box27031_3_gram357_right_eq box27031_3_gram358_checked box27031_3_gram359_checked

def box27031_3_gram353 : Tree 12 := .split 1 0x7340 0 10 (8923050310409) box27031_3_gram354 box27031_3_gram357
private theorem box27031_3_gram353_checked : box27031_3_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram351_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram353_run box27031_3_gram353_left_eq box27031_3_gram353_right_eq box27031_3_gram354_checked box27031_3_gram357_checked

def box27031_3_gram351 : Tree 12 := .split 2 0xa497a470 0 7 (51005129539627) box27031_3_gram352 box27031_3_gram353
private theorem box27031_3_gram351_checked : box27031_3_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram350_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram351_run box27031_3_gram351_left_eq box27031_3_gram351_right_eq box27031_3_gram352_checked box27031_3_gram353_checked

private def box27031_3_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram350_right.bind (run row27031Orientation.signs 8 0xa97474a0a940a497a940a497a940a470))).map Grid.toRows)
private def box27031_3_gram360_run0 : Option (Grid 12) := box27031_3_gram360_run0Rows.map Grid.ofRows
private theorem box27031_3_gram360_run0_eq : (box27031_3_gram350_right.bind (run row27031Orientation.signs 8 0xa97474a0a940a497a940a497a940a470)) = box27031_3_gram360_run0 := by decide +kernel

private theorem box27031_3_gram360_run : box27031_3_gram350_right.bind (run row27031Orientation.signs 8 0xa97474a0a940a497a940a497a940a470) = box27031_3_gram360_run0 :=
  box27031_3_gram360_run0_eq

def box27031_3_gram360 : Tree 12 := .close 8 0xa97474a0a940a497a940a497a940a470
private theorem box27031_3_gram360_checked : box27031_3_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram350_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram360_run (by decide +kernel)

def box27031_3_gram350 : Tree 12 := .split 1 0xa430 4 7 (-158156286363845) box27031_3_gram351 box27031_3_gram360
private theorem box27031_3_gram350_checked : box27031_3_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram349_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram350_run box27031_3_gram350_left_eq box27031_3_gram350_right_eq box27031_3_gram351_checked box27031_3_gram360_checked

private def box27031_3_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram349_right.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_3_gram361_run0 : Option (Grid 12) := box27031_3_gram361_run0Rows.map Grid.ofRows
private theorem box27031_3_gram361_run0_eq : (box27031_3_gram349_right.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_3_gram361_run0 := by decide +kernel

private theorem box27031_3_gram361_run : box27031_3_gram349_right.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_3_gram361_run0 :=
  box27031_3_gram361_run0_eq

private def box27031_3_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram361_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram361_left : Option (Grid 12) := box27031_3_gram361_leftRows.map Grid.ofRows
private theorem box27031_3_gram361_left_eq : splitChild? row27031Orientation.signs box27031_3_gram361_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram361_left := by decide +kernel

private def box27031_3_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram361_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram361_right : Option (Grid 12) := box27031_3_gram361_rightRows.map Grid.ofRows
private theorem box27031_3_gram361_right_eq : splitChild? row27031Orientation.signs box27031_3_gram361_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram361_right := by decide +kernel

private def box27031_3_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram361_left.bind (run row27031Orientation.signs 32 0x90a49051957475a373a0a34095a475a4a054a450a430541050a4a974a054a430a054a450a430541050a4a054a430541050a4a054a450541050a4a450541050a4541050a454a1a140a1309174a340a49771947340))).map Grid.toRows)
private def box27031_3_gram362_run0 : Option (Grid 12) := box27031_3_gram362_run0Rows.map Grid.ofRows
private theorem box27031_3_gram362_run0_eq : (box27031_3_gram361_left.bind (run row27031Orientation.signs 32 0x90a49051957475a373a0a34095a475a4a054a450a430541050a4a974a054a430a054a450a430541050a4a054a430541050a4a054a450541050a4a450541050a4541050a454a1a140a1309174a340a49771947340)) = box27031_3_gram362_run0 := by decide +kernel

private def box27031_3_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram362_run0.bind (run row27031Orientation.signs 10 0x90a49051957475a373a0a34095a475a4a054a450))).map Grid.toRows)
private def box27031_3_gram362_run32 : Option (Grid 12) := box27031_3_gram362_run32Rows.map Grid.ofRows
private theorem box27031_3_gram362_run32_eq : (box27031_3_gram362_run0.bind (run row27031Orientation.signs 10 0x90a49051957475a373a0a34095a475a4a054a450)) = box27031_3_gram362_run32 := by decide +kernel

private theorem box27031_3_gram362_run : box27031_3_gram361_left.bind (run row27031Orientation.signs 42 0x90a49051957475a373a0a34095a475a4a054a450a430541050a4a974a054a430a054a450a430541050a4a054a430541050a4a054a450541050a4a450541050a4541050a454a1a140a1309174a340a49771947340) = box27031_3_gram362_run32 :=
  run_from_eq row27031Orientation.signs 32 10 0x90a49051957475a373a0a34095a475a4a054a450a430541050a4a974a054a430a054a450a430541050a4a054a430541050a4a054a450541050a4a450541050a4541050a454a1a140a1309174a340a49771947340 box27031_3_gram362_run0_eq (box27031_3_gram362_run32_eq)

private def box27031_3_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram362_run32 0 0 0 7 (51005129539627) false).map Grid.toRows)
private def box27031_3_gram362_left : Option (Grid 12) := box27031_3_gram362_leftRows.map Grid.ofRows
private theorem box27031_3_gram362_left_eq : splitChild? row27031Orientation.signs box27031_3_gram362_run32 0 0 0 7 (51005129539627) false = box27031_3_gram362_left := by decide +kernel

private def box27031_3_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram362_run32 0 0 0 7 (51005129539627) true).map Grid.toRows)
private def box27031_3_gram362_right : Option (Grid 12) := box27031_3_gram362_rightRows.map Grid.ofRows
private theorem box27031_3_gram362_right_eq : splitChild? row27031Orientation.signs box27031_3_gram362_run32 0 0 0 7 (51005129539627) true = box27031_3_gram362_right := by decide +kernel

private def box27031_3_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram362_left.bind (run row27031Orientation.signs 5 0xa05454a0a490a970a940))).map Grid.toRows)
private def box27031_3_gram363_run0 : Option (Grid 12) := box27031_3_gram363_run0Rows.map Grid.ofRows
private theorem box27031_3_gram363_run0_eq : (box27031_3_gram362_left.bind (run row27031Orientation.signs 5 0xa05454a0a490a970a940)) = box27031_3_gram363_run0 := by decide +kernel

private theorem box27031_3_gram363_run : box27031_3_gram362_left.bind (run row27031Orientation.signs 5 0xa05454a0a490a970a940) = box27031_3_gram363_run0 :=
  box27031_3_gram363_run0_eq

def box27031_3_gram363 : Tree 12 := .close 5 0xa05454a0a490a970a940
private theorem box27031_3_gram363_checked : box27031_3_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram362_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram363_run (by decide +kernel)

private def box27031_3_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram362_right.bind (run row27031Orientation.signs 3 0x709490729270))).map Grid.toRows)
private def box27031_3_gram364_run0 : Option (Grid 12) := box27031_3_gram364_run0Rows.map Grid.ofRows
private theorem box27031_3_gram364_run0_eq : (box27031_3_gram362_right.bind (run row27031Orientation.signs 3 0x709490729270)) = box27031_3_gram364_run0 := by decide +kernel

private theorem box27031_3_gram364_run : box27031_3_gram362_right.bind (run row27031Orientation.signs 3 0x709490729270) = box27031_3_gram364_run0 :=
  box27031_3_gram364_run0_eq

def box27031_3_gram364 : Tree 12 := .close 3 0x709490729270
private theorem box27031_3_gram364_checked : box27031_3_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram362_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram364_run (by decide +kernel)

def box27031_3_gram362 : Tree 12 := .split 42 0x90a49051957475a373a0a34095a475a4a054a450a430541050a4a974a054a430a054a450a430541050a4a054a430541050a4a054a450541050a4a450541050a4541050a454a1a140a1309174a340a49771947340 0 7 (51005129539627) box27031_3_gram363 box27031_3_gram364
private theorem box27031_3_gram362_checked : box27031_3_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram361_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram362_run box27031_3_gram362_left_eq box27031_3_gram362_right_eq box27031_3_gram363_checked box27031_3_gram364_checked

private def box27031_3_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram361_right.bind (run row27031Orientation.signs 2 0xa140a470))).map Grid.toRows)
private def box27031_3_gram365_run0 : Option (Grid 12) := box27031_3_gram365_run0Rows.map Grid.ofRows
private theorem box27031_3_gram365_run0_eq : (box27031_3_gram361_right.bind (run row27031Orientation.signs 2 0xa140a470)) = box27031_3_gram365_run0 := by decide +kernel

private theorem box27031_3_gram365_run : box27031_3_gram361_right.bind (run row27031Orientation.signs 2 0xa140a470) = box27031_3_gram365_run0 :=
  box27031_3_gram365_run0_eq

private def box27031_3_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram365_run0 0 0 0 7 (51005129539627) false).map Grid.toRows)
private def box27031_3_gram365_left : Option (Grid 12) := box27031_3_gram365_leftRows.map Grid.ofRows
private theorem box27031_3_gram365_left_eq : splitChild? row27031Orientation.signs box27031_3_gram365_run0 0 0 0 7 (51005129539627) false = box27031_3_gram365_left := by decide +kernel

private def box27031_3_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram365_run0 0 0 0 7 (51005129539627) true).map Grid.toRows)
private def box27031_3_gram365_right : Option (Grid 12) := box27031_3_gram365_rightRows.map Grid.ofRows
private theorem box27031_3_gram365_right_eq : splitChild? row27031Orientation.signs box27031_3_gram365_run0 0 0 0 7 (51005129539627) true = box27031_3_gram365_right := by decide +kernel

private def box27031_3_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram365_left.bind (run row27031Orientation.signs 17 0x40a550a4a054541050a4541050a4541050a4541050a4541050a4507354a1a4707340))).map Grid.toRows)
private def box27031_3_gram366_run0 : Option (Grid 12) := box27031_3_gram366_run0Rows.map Grid.ofRows
private theorem box27031_3_gram366_run0_eq : (box27031_3_gram365_left.bind (run row27031Orientation.signs 17 0x40a550a4a054541050a4541050a4541050a4541050a4541050a4507354a1a4707340)) = box27031_3_gram366_run0 := by decide +kernel

private theorem box27031_3_gram366_run : box27031_3_gram365_left.bind (run row27031Orientation.signs 17 0x40a550a4a054541050a4541050a4541050a4541050a4541050a4507354a1a4707340) = box27031_3_gram366_run0 :=
  box27031_3_gram366_run0_eq

def box27031_3_gram366 : Tree 12 := .close 17 0x40a550a4a054541050a4541050a4541050a4541050a4541050a4507354a1a4707340
private theorem box27031_3_gram366_checked : box27031_3_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram365_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram366_run (by decide +kernel)

private def box27031_3_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram365_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_3_gram367_run0 : Option (Grid 12) := box27031_3_gram367_run0Rows.map Grid.ofRows
private theorem box27031_3_gram367_run0_eq : (box27031_3_gram365_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_3_gram367_run0 := by decide +kernel

private theorem box27031_3_gram367_run : box27031_3_gram365_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_3_gram367_run0 :=
  box27031_3_gram367_run0_eq

private def box27031_3_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram367_run0 0 0 0 10 (56520534105221) false).map Grid.toRows)
private def box27031_3_gram367_left : Option (Grid 12) := box27031_3_gram367_leftRows.map Grid.ofRows
private theorem box27031_3_gram367_left_eq : splitChild? row27031Orientation.signs box27031_3_gram367_run0 0 0 0 10 (56520534105221) false = box27031_3_gram367_left := by decide +kernel

private def box27031_3_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram367_run0 0 0 0 10 (56520534105221) true).map Grid.toRows)
private def box27031_3_gram367_right : Option (Grid 12) := box27031_3_gram367_rightRows.map Grid.ofRows
private theorem box27031_3_gram367_right_eq : splitChild? row27031Orientation.signs box27031_3_gram367_run0 0 0 0 10 (56520534105221) true = box27031_3_gram367_right := by decide +kernel

private def box27031_3_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram367_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_3_gram368_run0 : Option (Grid 12) := box27031_3_gram368_run0Rows.map Grid.ofRows
private theorem box27031_3_gram368_run0_eq : (box27031_3_gram367_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_3_gram368_run0 := by decide +kernel

private theorem box27031_3_gram368_run : box27031_3_gram367_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_3_gram368_run0 :=
  box27031_3_gram368_run0_eq

private def box27031_3_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram368_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram368_left : Option (Grid 12) := box27031_3_gram368_leftRows.map Grid.ofRows
private theorem box27031_3_gram368_left_eq : splitChild? row27031Orientation.signs box27031_3_gram368_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram368_left := by decide +kernel

private def box27031_3_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram368_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram368_right : Option (Grid 12) := box27031_3_gram368_rightRows.map Grid.ofRows
private theorem box27031_3_gram368_right_eq : splitChild? row27031Orientation.signs box27031_3_gram368_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram368_right := by decide +kernel

private def box27031_3_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram368_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram369_run0 : Option (Grid 12) := box27031_3_gram369_run0Rows.map Grid.ofRows
private theorem box27031_3_gram369_run0_eq : (box27031_3_gram368_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_3_gram369_run0 := by decide +kernel

private theorem box27031_3_gram369_run : box27031_3_gram368_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_3_gram369_run0 :=
  box27031_3_gram369_run0_eq

def box27031_3_gram369 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_3_gram369_checked : box27031_3_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram368_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram369_run (by decide +kernel)

private def box27031_3_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram368_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram370_run0 : Option (Grid 12) := box27031_3_gram370_run0Rows.map Grid.ofRows
private theorem box27031_3_gram370_run0_eq : (box27031_3_gram368_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_3_gram370_run0 := by decide +kernel

private theorem box27031_3_gram370_run : box27031_3_gram368_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_3_gram370_run0 :=
  box27031_3_gram370_run0_eq

def box27031_3_gram370 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_3_gram370_checked : box27031_3_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram368_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram370_run (by decide +kernel)

def box27031_3_gram368 : Tree 12 := .split 1 0xa270 4 7 (-134601616162645) box27031_3_gram369 box27031_3_gram370
private theorem box27031_3_gram368_checked : box27031_3_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram367_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram368_run box27031_3_gram368_left_eq box27031_3_gram368_right_eq box27031_3_gram369_checked box27031_3_gram370_checked

private def box27031_3_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram367_right.bind (run row27031Orientation.signs 18 0xa051504154a050a454a1a4515021a14021303210a451a1402130a45132a0a140a430a130))).map Grid.toRows)
private def box27031_3_gram371_run0 : Option (Grid 12) := box27031_3_gram371_run0Rows.map Grid.ofRows
private theorem box27031_3_gram371_run0_eq : (box27031_3_gram367_right.bind (run row27031Orientation.signs 18 0xa051504154a050a454a1a4515021a14021303210a451a1402130a45132a0a140a430a130)) = box27031_3_gram371_run0 := by decide +kernel

private theorem box27031_3_gram371_run : box27031_3_gram367_right.bind (run row27031Orientation.signs 18 0xa051504154a050a454a1a4515021a14021303210a451a1402130a45132a0a140a430a130) = box27031_3_gram371_run0 :=
  box27031_3_gram371_run0_eq

def box27031_3_gram371 : Tree 12 := .close 18 0xa051504154a050a454a1a4515021a14021303210a451a1402130a45132a0a140a430a130
private theorem box27031_3_gram371_checked : box27031_3_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram367_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram371_run (by decide +kernel)

def box27031_3_gram367 : Tree 12 := .split 4 0x9041917471407130 0 10 (56520534105221) box27031_3_gram368 box27031_3_gram371
private theorem box27031_3_gram367_checked : box27031_3_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram365_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram367_run box27031_3_gram367_left_eq box27031_3_gram367_right_eq box27031_3_gram368_checked box27031_3_gram371_checked

def box27031_3_gram365 : Tree 12 := .split 2 0xa140a470 0 7 (51005129539627) box27031_3_gram366 box27031_3_gram367
private theorem box27031_3_gram365_checked : box27031_3_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram361_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram365_run box27031_3_gram365_left_eq box27031_3_gram365_right_eq box27031_3_gram366_checked box27031_3_gram367_checked

def box27031_3_gram361 : Tree 12 := .split 2 0x73a0a430 4 7 (-158156286363845) box27031_3_gram362 box27031_3_gram365
private theorem box27031_3_gram361_checked : box27031_3_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram349_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram361_run box27031_3_gram361_left_eq box27031_3_gram361_right_eq box27031_3_gram362_checked box27031_3_gram365_checked

def box27031_3_gram349 : Tree 12 := .split 2 0x90727340 0 10 (32721792207815) box27031_3_gram350 box27031_3_gram361
private theorem box27031_3_gram349_checked : box27031_3_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram348_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram349_run box27031_3_gram349_left_eq box27031_3_gram349_right_eq box27031_3_gram350_checked box27031_3_gram361_checked

private theorem box27031_3_gram372_run : box27031_3_gram348_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram348_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram348_right

private def box27031_3_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram348_right 0 0 0 10 (32721792207815) false).map Grid.toRows)
private def box27031_3_gram372_left : Option (Grid 12) := box27031_3_gram372_leftRows.map Grid.ofRows
private theorem box27031_3_gram372_left_eq : splitChild? row27031Orientation.signs box27031_3_gram348_right 0 0 0 10 (32721792207815) false = box27031_3_gram372_left := by decide +kernel

private def box27031_3_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram348_right 0 0 0 10 (32721792207815) true).map Grid.toRows)
private def box27031_3_gram372_right : Option (Grid 12) := box27031_3_gram372_rightRows.map Grid.ofRows
private theorem box27031_3_gram372_right_eq : splitChild? row27031Orientation.signs box27031_3_gram348_right 0 0 0 10 (32721792207815) true = box27031_3_gram372_right := by decide +kernel

private def box27031_3_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram372_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_3_gram373_run0 : Option (Grid 12) := box27031_3_gram373_run0Rows.map Grid.ofRows
private theorem box27031_3_gram373_run0_eq : (box27031_3_gram372_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_3_gram373_run0 := by decide +kernel

private theorem box27031_3_gram373_run : box27031_3_gram372_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_3_gram373_run0 :=
  box27031_3_gram373_run0_eq

private def box27031_3_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram373_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram373_left : Option (Grid 12) := box27031_3_gram373_leftRows.map Grid.ofRows
private theorem box27031_3_gram373_left_eq : splitChild? row27031Orientation.signs box27031_3_gram373_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram373_left := by decide +kernel

private def box27031_3_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram373_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram373_right : Option (Grid 12) := box27031_3_gram373_rightRows.map Grid.ofRows
private theorem box27031_3_gram373_right_eq : splitChild? row27031Orientation.signs box27031_3_gram373_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram373_right := by decide +kernel

private def box27031_3_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram373_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_3_gram374_run0 : Option (Grid 12) := box27031_3_gram374_run0Rows.map Grid.ofRows
private theorem box27031_3_gram374_run0_eq : (box27031_3_gram373_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_3_gram374_run0 := by decide +kernel

private theorem box27031_3_gram374_run : box27031_3_gram373_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_3_gram374_run0 :=
  box27031_3_gram374_run0_eq

private def box27031_3_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram374_run0 0 0 0 7 (118647205940265) false).map Grid.toRows)
private def box27031_3_gram374_left : Option (Grid 12) := box27031_3_gram374_leftRows.map Grid.ofRows
private theorem box27031_3_gram374_left_eq : splitChild? row27031Orientation.signs box27031_3_gram374_run0 0 0 0 7 (118647205940265) false = box27031_3_gram374_left := by decide +kernel

private def box27031_3_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram374_run0 0 0 0 7 (118647205940265) true).map Grid.toRows)
private def box27031_3_gram374_right : Option (Grid 12) := box27031_3_gram374_rightRows.map Grid.ofRows
private theorem box27031_3_gram374_right_eq : splitChild? row27031Orientation.signs box27031_3_gram374_run0 0 0 0 7 (118647205940265) true = box27031_3_gram374_right := by decide +kernel

private def box27031_3_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram374_left.bind (run row27031Orientation.signs 3 0x917490727140))).map Grid.toRows)
private def box27031_3_gram375_run0 : Option (Grid 12) := box27031_3_gram375_run0Rows.map Grid.ofRows
private theorem box27031_3_gram375_run0_eq : (box27031_3_gram374_left.bind (run row27031Orientation.signs 3 0x917490727140)) = box27031_3_gram375_run0 := by decide +kernel

private theorem box27031_3_gram375_run : box27031_3_gram374_left.bind (run row27031Orientation.signs 3 0x917490727140) = box27031_3_gram375_run0 :=
  box27031_3_gram375_run0_eq

private def box27031_3_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram375_run0 0 0 0 10 (8923050310409) false).map Grid.toRows)
private def box27031_3_gram375_left : Option (Grid 12) := box27031_3_gram375_leftRows.map Grid.ofRows
private theorem box27031_3_gram375_left_eq : splitChild? row27031Orientation.signs box27031_3_gram375_run0 0 0 0 10 (8923050310409) false = box27031_3_gram375_left := by decide +kernel

private def box27031_3_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram375_run0 0 0 0 10 (8923050310409) true).map Grid.toRows)
private def box27031_3_gram375_right : Option (Grid 12) := box27031_3_gram375_rightRows.map Grid.ofRows
private theorem box27031_3_gram375_right_eq : splitChild? row27031Orientation.signs box27031_3_gram375_run0 0 0 0 10 (8923050310409) true = box27031_3_gram375_right := by decide +kernel

private def box27031_3_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram375_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_3_gram376_run0 : Option (Grid 12) := box27031_3_gram376_run0Rows.map Grid.ofRows
private theorem box27031_3_gram376_run0_eq : (box27031_3_gram375_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_3_gram376_run0 := by decide +kernel

private theorem box27031_3_gram376_run : box27031_3_gram375_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_3_gram376_run0 :=
  box27031_3_gram376_run0_eq

private def box27031_3_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram376_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram376_left : Option (Grid 12) := box27031_3_gram376_leftRows.map Grid.ofRows
private theorem box27031_3_gram376_left_eq : splitChild? row27031Orientation.signs box27031_3_gram376_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram376_left := by decide +kernel

private def box27031_3_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram376_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram376_right : Option (Grid 12) := box27031_3_gram376_rightRows.map Grid.ofRows
private theorem box27031_3_gram376_right_eq : splitChild? row27031Orientation.signs box27031_3_gram376_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram376_right := by decide +kernel

private def box27031_3_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram376_left.bind (run row27031Orientation.signs 7 0xa094907292a790a7a497a974a470))).map Grid.toRows)
private def box27031_3_gram377_run0 : Option (Grid 12) := box27031_3_gram377_run0Rows.map Grid.ofRows
private theorem box27031_3_gram377_run0_eq : (box27031_3_gram376_left.bind (run row27031Orientation.signs 7 0xa094907292a790a7a497a974a470)) = box27031_3_gram377_run0 := by decide +kernel

private theorem box27031_3_gram377_run : box27031_3_gram376_left.bind (run row27031Orientation.signs 7 0xa094907292a790a7a497a974a470) = box27031_3_gram377_run0 :=
  box27031_3_gram377_run0_eq

def box27031_3_gram377 : Tree 12 := .close 7 0xa094907292a790a7a497a974a470
private theorem box27031_3_gram377_checked : box27031_3_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram376_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram377_run (by decide +kernel)

private def box27031_3_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram376_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_3_gram378_run0 : Option (Grid 12) := box27031_3_gram378_run0Rows.map Grid.ofRows
private theorem box27031_3_gram378_run0_eq : (box27031_3_gram376_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140)) = box27031_3_gram378_run0 := by decide +kernel

private theorem box27031_3_gram378_run : box27031_3_gram376_right.bind (run row27031Orientation.signs 8 0xa970a92092a790a4a9749071a4707140) = box27031_3_gram378_run0 :=
  box27031_3_gram378_run0_eq

def box27031_3_gram378 : Tree 12 := .close 8 0xa970a92092a790a4a9749071a4707140
private theorem box27031_3_gram378_checked : box27031_3_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram376_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram378_run (by decide +kernel)

def box27031_3_gram376 : Tree 12 := .split 2 0xa270a430 4 7 (-181710956565045) box27031_3_gram377 box27031_3_gram378
private theorem box27031_3_gram376_checked : box27031_3_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram375_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram376_run box27031_3_gram376_left_eq box27031_3_gram376_right_eq box27031_3_gram377_checked box27031_3_gram378_checked

private def box27031_3_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram375_right.bind (run row27031Orientation.signs 3 0x9041a270a430))).map Grid.toRows)
private def box27031_3_gram379_run0 : Option (Grid 12) := box27031_3_gram379_run0Rows.map Grid.ofRows
private theorem box27031_3_gram379_run0_eq : (box27031_3_gram375_right.bind (run row27031Orientation.signs 3 0x9041a270a430)) = box27031_3_gram379_run0 := by decide +kernel

private theorem box27031_3_gram379_run : box27031_3_gram375_right.bind (run row27031Orientation.signs 3 0x9041a270a430) = box27031_3_gram379_run0 :=
  box27031_3_gram379_run0_eq

private def box27031_3_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram379_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram379_left : Option (Grid 12) := box27031_3_gram379_leftRows.map Grid.ofRows
private theorem box27031_3_gram379_left_eq : splitChild? row27031Orientation.signs box27031_3_gram379_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram379_left := by decide +kernel

private def box27031_3_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram379_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram379_right : Option (Grid 12) := box27031_3_gram379_rightRows.map Grid.ofRows
private theorem box27031_3_gram379_right_eq : splitChild? row27031Orientation.signs box27031_3_gram379_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram379_right := by decide +kernel

private def box27031_3_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram379_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram380_run0 : Option (Grid 12) := box27031_3_gram380_run0Rows.map Grid.ofRows
private theorem box27031_3_gram380_run0_eq : (box27031_3_gram379_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470)) = box27031_3_gram380_run0 := by decide +kernel

private theorem box27031_3_gram380_run : box27031_3_gram379_left.bind (run row27031Orientation.signs 8 0x92a0a290a970a92092a790a4a974a470) = box27031_3_gram380_run0 :=
  box27031_3_gram380_run0_eq

def box27031_3_gram380 : Tree 12 := .close 8 0x92a0a290a970a92092a790a4a974a470
private theorem box27031_3_gram380_checked : box27031_3_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram379_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram380_run (by decide +kernel)

private def box27031_3_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram379_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974))).map Grid.toRows)
private def box27031_3_gram381_run0 : Option (Grid 12) := box27031_3_gram381_run0Rows.map Grid.ofRows
private theorem box27031_3_gram381_run0_eq : (box27031_3_gram379_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974)) = box27031_3_gram381_run0 := by decide +kernel

private theorem box27031_3_gram381_run : box27031_3_gram379_right.bind (run row27031Orientation.signs 5 0x907292a0a97090a4a974) = box27031_3_gram381_run0 :=
  box27031_3_gram381_run0_eq

def box27031_3_gram381 : Tree 12 := .close 5 0x907292a0a97090a4a974
private theorem box27031_3_gram381_checked : box27031_3_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram379_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram381_run (by decide +kernel)

def box27031_3_gram379 : Tree 12 := .split 3 0x9041a270a430 4 7 (-181710956565045) box27031_3_gram380 box27031_3_gram381
private theorem box27031_3_gram379_checked : box27031_3_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram375_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram379_run box27031_3_gram379_left_eq box27031_3_gram379_right_eq box27031_3_gram380_checked box27031_3_gram381_checked

def box27031_3_gram375 : Tree 12 := .split 3 0x917490727140 0 10 (8923050310409) box27031_3_gram376 box27031_3_gram379
private theorem box27031_3_gram375_checked : box27031_3_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram374_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram375_run box27031_3_gram375_left_eq box27031_3_gram375_right_eq box27031_3_gram376_checked box27031_3_gram379_checked

private def box27031_3_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram374_right.bind (run row27031Orientation.signs 2 0x70a29072))).map Grid.toRows)
private def box27031_3_gram382_run0 : Option (Grid 12) := box27031_3_gram382_run0Rows.map Grid.ofRows
private theorem box27031_3_gram382_run0_eq : (box27031_3_gram374_right.bind (run row27031Orientation.signs 2 0x70a29072)) = box27031_3_gram382_run0 := by decide +kernel

private theorem box27031_3_gram382_run : box27031_3_gram374_right.bind (run row27031Orientation.signs 2 0x70a29072) = box27031_3_gram382_run0 :=
  box27031_3_gram382_run0_eq

private def box27031_3_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram382_run0 0 0 0 10 (8923050310409) false).map Grid.toRows)
private def box27031_3_gram382_left : Option (Grid 12) := box27031_3_gram382_leftRows.map Grid.ofRows
private theorem box27031_3_gram382_left_eq : splitChild? row27031Orientation.signs box27031_3_gram382_run0 0 0 0 10 (8923050310409) false = box27031_3_gram382_left := by decide +kernel

private def box27031_3_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram382_run0 0 0 0 10 (8923050310409) true).map Grid.toRows)
private def box27031_3_gram382_right : Option (Grid 12) := box27031_3_gram382_rightRows.map Grid.ofRows
private theorem box27031_3_gram382_right_eq : splitChild? row27031Orientation.signs box27031_3_gram382_run0 0 0 0 10 (8923050310409) true = box27031_3_gram382_right := by decide +kernel

private def box27031_3_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram382_left.bind (run row27031Orientation.signs 4 0x9072a470a27090a7))).map Grid.toRows)
private def box27031_3_gram383_run0 : Option (Grid 12) := box27031_3_gram383_run0Rows.map Grid.ofRows
private theorem box27031_3_gram383_run0_eq : (box27031_3_gram382_left.bind (run row27031Orientation.signs 4 0x9072a470a27090a7)) = box27031_3_gram383_run0 := by decide +kernel

private theorem box27031_3_gram383_run : box27031_3_gram382_left.bind (run row27031Orientation.signs 4 0x9072a470a27090a7) = box27031_3_gram383_run0 :=
  box27031_3_gram383_run0_eq

private def box27031_3_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram383_run0 0 0 4 7 (-181710956565045) false).map Grid.toRows)
private def box27031_3_gram383_left : Option (Grid 12) := box27031_3_gram383_leftRows.map Grid.ofRows
private theorem box27031_3_gram383_left_eq : splitChild? row27031Orientation.signs box27031_3_gram383_run0 0 0 4 7 (-181710956565045) false = box27031_3_gram383_left := by decide +kernel

private def box27031_3_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram383_run0 0 0 4 7 (-181710956565045) true).map Grid.toRows)
private def box27031_3_gram383_right : Option (Grid 12) := box27031_3_gram383_rightRows.map Grid.ofRows
private theorem box27031_3_gram383_right_eq : splitChild? row27031Orientation.signs box27031_3_gram383_run0 0 0 4 7 (-181710956565045) true = box27031_3_gram383_right := by decide +kernel

private def box27031_3_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram383_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram384_run0 : Option (Grid 12) := box27031_3_gram384_run0Rows.map Grid.ofRows
private theorem box27031_3_gram384_run0_eq : (box27031_3_gram383_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470)) = box27031_3_gram384_run0 := by decide +kernel

private theorem box27031_3_gram384_run : box27031_3_gram383_left.bind (run row27031Orientation.signs 5 0x907292a790a4a974a470) = box27031_3_gram384_run0 :=
  box27031_3_gram384_run0_eq

def box27031_3_gram384 : Tree 12 := .close 5 0x907292a790a4a974a470
private theorem box27031_3_gram384_checked : box27031_3_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram383_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram384_run (by decide +kernel)

private def box27031_3_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram383_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974))).map Grid.toRows)
private def box27031_3_gram385_run0 : Option (Grid 12) := box27031_3_gram385_run0Rows.map Grid.ofRows
private theorem box27031_3_gram385_run0_eq : (box27031_3_gram383_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974)) = box27031_3_gram385_run0 := by decide +kernel

private theorem box27031_3_gram385_run : box27031_3_gram383_right.bind (run row27031Orientation.signs 5 0x907292a092a790a4a974) = box27031_3_gram385_run0 :=
  box27031_3_gram385_run0_eq

def box27031_3_gram385 : Tree 12 := .close 5 0x907292a092a790a4a974
private theorem box27031_3_gram385_checked : box27031_3_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram383_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram385_run (by decide +kernel)

def box27031_3_gram383 : Tree 12 := .split 4 0x9072a470a27090a7 4 7 (-181710956565045) box27031_3_gram384 box27031_3_gram385
private theorem box27031_3_gram383_checked : box27031_3_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram382_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram383_run box27031_3_gram383_left_eq box27031_3_gram383_right_eq box27031_3_gram384_checked box27031_3_gram385_checked

private def box27031_3_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram382_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430))).map Grid.toRows)
private def box27031_3_gram386_run0 : Option (Grid 12) := box27031_3_gram386_run0Rows.map Grid.ofRows
private theorem box27031_3_gram386_run0_eq : (box27031_3_gram382_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430)) = box27031_3_gram386_run0 := by decide +kernel

private theorem box27031_3_gram386_run : box27031_3_gram382_right.bind (run row27031Orientation.signs 8 0x907292a790a4a97470a2a470a270a430) = box27031_3_gram386_run0 :=
  box27031_3_gram386_run0_eq

def box27031_3_gram386 : Tree 12 := .close 8 0x907292a790a4a97470a2a470a270a430
private theorem box27031_3_gram386_checked : box27031_3_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram382_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram386_run (by decide +kernel)

def box27031_3_gram382 : Tree 12 := .split 2 0x70a29072 0 10 (8923050310409) box27031_3_gram383 box27031_3_gram386
private theorem box27031_3_gram382_checked : box27031_3_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram374_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram382_run box27031_3_gram382_left_eq box27031_3_gram382_right_eq box27031_3_gram383_checked box27031_3_gram386_checked

def box27031_3_gram374 : Tree 12 := .split 2 0xa4977194 0 7 (118647205940265) box27031_3_gram375 box27031_3_gram382
private theorem box27031_3_gram374_checked : box27031_3_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram373_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram374_run box27031_3_gram374_left_eq box27031_3_gram374_right_eq box27031_3_gram375_checked box27031_3_gram382_checked

private theorem box27031_3_gram387_run : box27031_3_gram373_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram373_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram373_right

private def box27031_3_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram373_right 0 0 0 7 (118647205940265) false).map Grid.toRows)
private def box27031_3_gram387_left : Option (Grid 12) := box27031_3_gram387_leftRows.map Grid.ofRows
private theorem box27031_3_gram387_left_eq : splitChild? row27031Orientation.signs box27031_3_gram373_right 0 0 0 7 (118647205940265) false = box27031_3_gram387_left := by decide +kernel

private def box27031_3_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram373_right 0 0 0 7 (118647205940265) true).map Grid.toRows)
private def box27031_3_gram387_right : Option (Grid 12) := box27031_3_gram387_rightRows.map Grid.ofRows
private theorem box27031_3_gram387_right_eq : splitChild? row27031Orientation.signs box27031_3_gram373_right 0 0 0 7 (118647205940265) true = box27031_3_gram387_right := by decide +kernel

private def box27031_3_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram387_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340))).map Grid.toRows)
private def box27031_3_gram388_run0 : Option (Grid 12) := box27031_3_gram388_run0Rows.map Grid.ofRows
private theorem box27031_3_gram388_run0_eq : (box27031_3_gram387_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340)) = box27031_3_gram388_run0 := by decide +kernel

private theorem box27031_3_gram388_run : box27031_3_gram387_left.bind (run row27031Orientation.signs 6 0x904191747140713073a07340) = box27031_3_gram388_run0 :=
  box27031_3_gram388_run0_eq

private def box27031_3_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram388_run0 0 0 0 10 (8923050310409) false).map Grid.toRows)
private def box27031_3_gram388_left : Option (Grid 12) := box27031_3_gram388_leftRows.map Grid.ofRows
private theorem box27031_3_gram388_left_eq : splitChild? row27031Orientation.signs box27031_3_gram388_run0 0 0 0 10 (8923050310409) false = box27031_3_gram388_left := by decide +kernel

private def box27031_3_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram388_run0 0 0 0 10 (8923050310409) true).map Grid.toRows)
private def box27031_3_gram388_right : Option (Grid 12) := box27031_3_gram388_rightRows.map Grid.ofRows
private theorem box27031_3_gram388_right_eq : splitChild? row27031Orientation.signs box27031_3_gram388_run0 0 0 0 10 (8923050310409) true = box27031_3_gram388_right := by decide +kernel

private def box27031_3_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram388_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270))).map Grid.toRows)
private def box27031_3_gram389_run0 : Option (Grid 12) := box27031_3_gram389_run0Rows.map Grid.ofRows
private theorem box27031_3_gram389_run0_eq : (box27031_3_gram388_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270)) = box27031_3_gram389_run0 := by decide +kernel

private theorem box27031_3_gram389_run : box27031_3_gram388_left.bind (run row27031Orientation.signs 8 0x429792a1a97121a0a14042a0a470a270) = box27031_3_gram389_run0 :=
  box27031_3_gram389_run0_eq

def box27031_3_gram389 : Tree 12 := .close 8 0x429792a1a97121a0a14042a0a470a270
private theorem box27031_3_gram389_checked : box27031_3_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram388_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram389_run (by decide +kernel)

private def box27031_3_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram388_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_3_gram390_run0 : Option (Grid 12) := box27031_3_gram390_run0Rows.map Grid.ofRows
private theorem box27031_3_gram390_run0_eq : (box27031_3_gram388_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_3_gram390_run0 := by decide +kernel

private theorem box27031_3_gram390_run : box27031_3_gram388_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_3_gram390_run0 :=
  box27031_3_gram390_run0_eq

private def box27031_3_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram390_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram390_left : Option (Grid 12) := box27031_3_gram390_leftRows.map Grid.ofRows
private theorem box27031_3_gram390_left_eq : splitChild? row27031Orientation.signs box27031_3_gram390_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram390_left := by decide +kernel

private def box27031_3_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram390_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram390_right : Option (Grid 12) := box27031_3_gram390_rightRows.map Grid.ofRows
private theorem box27031_3_gram390_right_eq : splitChild? row27031Orientation.signs box27031_3_gram390_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram390_right := by decide +kernel

private def box27031_3_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram390_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470))).map Grid.toRows)
private def box27031_3_gram391_run0 : Option (Grid 12) := box27031_3_gram391_run0Rows.map Grid.ofRows
private theorem box27031_3_gram391_run0_eq : (box27031_3_gram390_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470)) = box27031_3_gram391_run0 := by decide +kernel

private theorem box27031_3_gram391_run : box27031_3_gram390_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470) = box27031_3_gram391_run0 :=
  box27031_3_gram391_run0_eq

def box27031_3_gram391 : Tree 12 := .close 8 0x907292a0a970924090a4a97442a0a470
private theorem box27031_3_gram391_checked : box27031_3_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram390_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram391_run (by decide +kernel)

private def box27031_3_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram392_run0 : Option (Grid 12) := box27031_3_gram392_run0Rows.map Grid.ofRows
private theorem box27031_3_gram392_run0_eq : (box27031_3_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_3_gram392_run0 := by decide +kernel

private theorem box27031_3_gram392_run : box27031_3_gram390_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_3_gram392_run0 :=
  box27031_3_gram392_run0_eq

def box27031_3_gram392 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_3_gram392_checked : box27031_3_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram390_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram392_run (by decide +kernel)

def box27031_3_gram390 : Tree 12 := .split 1 0xa270 4 7 (-134601616162645) box27031_3_gram391 box27031_3_gram392
private theorem box27031_3_gram390_checked : box27031_3_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram388_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram390_run box27031_3_gram390_left_eq box27031_3_gram390_right_eq box27031_3_gram391_checked box27031_3_gram392_checked

def box27031_3_gram388 : Tree 12 := .split 6 0x904191747140713073a07340 0 10 (8923050310409) box27031_3_gram389 box27031_3_gram390
private theorem box27031_3_gram388_checked : box27031_3_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram387_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram388_run box27031_3_gram388_left_eq box27031_3_gram388_right_eq box27031_3_gram389_checked box27031_3_gram390_checked

private def box27031_3_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram387_right.bind (run row27031Orientation.signs 1 0x70a2))).map Grid.toRows)
private def box27031_3_gram393_run0 : Option (Grid 12) := box27031_3_gram393_run0Rows.map Grid.ofRows
private theorem box27031_3_gram393_run0_eq : (box27031_3_gram387_right.bind (run row27031Orientation.signs 1 0x70a2)) = box27031_3_gram393_run0 := by decide +kernel

private theorem box27031_3_gram393_run : box27031_3_gram387_right.bind (run row27031Orientation.signs 1 0x70a2) = box27031_3_gram393_run0 :=
  box27031_3_gram393_run0_eq

private def box27031_3_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram393_run0 0 0 0 10 (8923050310409) false).map Grid.toRows)
private def box27031_3_gram393_left : Option (Grid 12) := box27031_3_gram393_leftRows.map Grid.ofRows
private theorem box27031_3_gram393_left_eq : splitChild? row27031Orientation.signs box27031_3_gram393_run0 0 0 0 10 (8923050310409) false = box27031_3_gram393_left := by decide +kernel

private def box27031_3_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram393_run0 0 0 0 10 (8923050310409) true).map Grid.toRows)
private def box27031_3_gram393_right : Option (Grid 12) := box27031_3_gram393_rightRows.map Grid.ofRows
private theorem box27031_3_gram393_right_eq : splitChild? row27031Orientation.signs box27031_3_gram393_run0 0 0 0 10 (8923050310409) true = box27031_3_gram393_right := by decide +kernel

private def box27031_3_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram393_left.bind (run row27031Orientation.signs 5 0x713070a273a0a2707340))).map Grid.toRows)
private def box27031_3_gram394_run0 : Option (Grid 12) := box27031_3_gram394_run0Rows.map Grid.ofRows
private theorem box27031_3_gram394_run0_eq : (box27031_3_gram393_left.bind (run row27031Orientation.signs 5 0x713070a273a0a2707340)) = box27031_3_gram394_run0 := by decide +kernel

private theorem box27031_3_gram394_run : box27031_3_gram393_left.bind (run row27031Orientation.signs 5 0x713070a273a0a2707340) = box27031_3_gram394_run0 :=
  box27031_3_gram394_run0_eq

private def box27031_3_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram394_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram394_left : Option (Grid 12) := box27031_3_gram394_leftRows.map Grid.ofRows
private theorem box27031_3_gram394_left_eq : splitChild? row27031Orientation.signs box27031_3_gram394_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram394_left := by decide +kernel

private def box27031_3_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram394_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram394_right : Option (Grid 12) := box27031_3_gram394_rightRows.map Grid.ofRows
private theorem box27031_3_gram394_right_eq : splitChild? row27031Orientation.signs box27031_3_gram394_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram394_right := by decide +kernel

private def box27031_3_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram394_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470))).map Grid.toRows)
private def box27031_3_gram395_run0 : Option (Grid 12) := box27031_3_gram395_run0Rows.map Grid.ofRows
private theorem box27031_3_gram395_run0_eq : (box27031_3_gram394_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470)) = box27031_3_gram395_run0 := by decide +kernel

private theorem box27031_3_gram395_run : box27031_3_gram394_left.bind (run row27031Orientation.signs 6 0xa0949074907292a7a974a470) = box27031_3_gram395_run0 :=
  box27031_3_gram395_run0_eq

def box27031_3_gram395 : Tree 12 := .close 6 0xa0949074907292a7a974a470
private theorem box27031_3_gram395_checked : box27031_3_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram394_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram395_run (by decide +kernel)

private def box27031_3_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram394_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140))).map Grid.toRows)
private def box27031_3_gram396_run0 : Option (Grid 12) := box27031_3_gram396_run0Rows.map Grid.ofRows
private theorem box27031_3_gram396_run0_eq : (box27031_3_gram394_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140)) = box27031_3_gram396_run0 := by decide +kernel

private theorem box27031_3_gram396_run : box27031_3_gram394_right.bind (run row27031Orientation.signs 12 0x709490749072903192a790a7a97493749174a47073407140) = box27031_3_gram396_run0 :=
  box27031_3_gram396_run0_eq

def box27031_3_gram396 : Tree 12 := .close 12 0x709490749072903192a790a7a97493749174a47073407140
private theorem box27031_3_gram396_checked : box27031_3_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram394_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram396_run (by decide +kernel)

def box27031_3_gram394 : Tree 12 := .split 5 0x713070a273a0a2707340 4 7 (-134601616162645) box27031_3_gram395 box27031_3_gram396
private theorem box27031_3_gram394_checked : box27031_3_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram393_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram394_run box27031_3_gram394_left_eq box27031_3_gram394_right_eq box27031_3_gram395_checked box27031_3_gram396_checked

private def box27031_3_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram393_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430))).map Grid.toRows)
private def box27031_3_gram397_run0 : Option (Grid 12) := box27031_3_gram397_run0Rows.map Grid.ofRows
private theorem box27031_3_gram397_run0_eq : (box27031_3_gram393_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430)) = box27031_3_gram397_run0 := by decide +kernel

private theorem box27031_3_gram397_run : box27031_3_gram393_right.bind (run row27031Orientation.signs 11 0x72407420429792a7a97442a0a470a27070a2a270a430) = box27031_3_gram397_run0 :=
  box27031_3_gram397_run0_eq

def box27031_3_gram397 : Tree 12 := .close 11 0x72407420429792a7a97442a0a470a27070a2a270a430
private theorem box27031_3_gram397_checked : box27031_3_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram393_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram397_run (by decide +kernel)

def box27031_3_gram393 : Tree 12 := .split 1 0x70a2 0 10 (8923050310409) box27031_3_gram394 box27031_3_gram397
private theorem box27031_3_gram393_checked : box27031_3_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram387_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram393_run box27031_3_gram393_left_eq box27031_3_gram393_right_eq box27031_3_gram394_checked box27031_3_gram397_checked

def box27031_3_gram387 : Tree 12 := .split 0 0x0 0 7 (118647205940265) box27031_3_gram388 box27031_3_gram393
private theorem box27031_3_gram387_checked : box27031_3_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram373_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram387_run box27031_3_gram387_left_eq box27031_3_gram387_right_eq box27031_3_gram388_checked box27031_3_gram393_checked

def box27031_3_gram373 : Tree 12 := .split 1 0xa430 4 7 (-158156286363845) box27031_3_gram374 box27031_3_gram387
private theorem box27031_3_gram373_checked : box27031_3_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram372_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram373_run box27031_3_gram373_left_eq box27031_3_gram373_right_eq box27031_3_gram374_checked box27031_3_gram387_checked

private def box27031_3_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram372_right.bind (run row27031Orientation.signs 7 0xa4707130734070a287a073a0a430))).map Grid.toRows)
private def box27031_3_gram398_run0 : Option (Grid 12) := box27031_3_gram398_run0Rows.map Grid.ofRows
private theorem box27031_3_gram398_run0_eq : (box27031_3_gram372_right.bind (run row27031Orientation.signs 7 0xa4707130734070a287a073a0a430)) = box27031_3_gram398_run0 := by decide +kernel

private theorem box27031_3_gram398_run : box27031_3_gram372_right.bind (run row27031Orientation.signs 7 0xa4707130734070a287a073a0a430) = box27031_3_gram398_run0 :=
  box27031_3_gram398_run0_eq

private def box27031_3_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram398_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box27031_3_gram398_left : Option (Grid 12) := box27031_3_gram398_leftRows.map Grid.ofRows
private theorem box27031_3_gram398_left_eq : splitChild? row27031Orientation.signs box27031_3_gram398_run0 0 0 4 7 (-158156286363845) false = box27031_3_gram398_left := by decide +kernel

private def box27031_3_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram398_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box27031_3_gram398_right : Option (Grid 12) := box27031_3_gram398_rightRows.map Grid.ofRows
private theorem box27031_3_gram398_right_eq : splitChild? row27031Orientation.signs box27031_3_gram398_run0 0 0 4 7 (-158156286363845) true = box27031_3_gram398_right := by decide +kernel

private def box27031_3_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram398_left.bind (run row27031Orientation.signs 32 0x905495a39072928198a054a082a0a490a940954082302130a97495749154a05475a3907273a032a03270a450a4305410927590a450a4a9749574a05475a35273a3407340a430541095a450a4a05470a2541050a4a27332707340541050a470a254a1a14075a380a3a273a143a34090a7a974a47032707340))).map Grid.toRows)
private def box27031_3_gram399_run0 : Option (Grid 12) := box27031_3_gram399_run0Rows.map Grid.ofRows
private theorem box27031_3_gram399_run0_eq : (box27031_3_gram398_left.bind (run row27031Orientation.signs 32 0x905495a39072928198a054a082a0a490a940954082302130a97495749154a05475a3907273a032a03270a450a4305410927590a450a4a9749574a05475a35273a3407340a430541095a450a4a05470a2541050a4a27332707340541050a470a254a1a14075a380a3a273a143a34090a7a974a47032707340)) = box27031_3_gram399_run0 := by decide +kernel

private def box27031_3_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram399_run0.bind (run row27031Orientation.signs 28 0x905495a39072928198a054a082a0a490a940954082302130a97495749154a05475a3907273a032a03270a450a4305410927590a450a4a974))).map Grid.toRows)
private def box27031_3_gram399_run32 : Option (Grid 12) := box27031_3_gram399_run32Rows.map Grid.ofRows
private theorem box27031_3_gram399_run32_eq : (box27031_3_gram399_run0.bind (run row27031Orientation.signs 28 0x905495a39072928198a054a082a0a490a940954082302130a97495749154a05475a3907273a032a03270a450a4305410927590a450a4a974)) = box27031_3_gram399_run32 := by decide +kernel

private theorem box27031_3_gram399_run : box27031_3_gram398_left.bind (run row27031Orientation.signs 60 0x905495a39072928198a054a082a0a490a940954082302130a97495749154a05475a3907273a032a03270a450a4305410927590a450a4a9749574a05475a35273a3407340a430541095a450a4a05470a2541050a4a27332707340541050a470a254a1a14075a380a3a273a143a34090a7a974a47032707340) = box27031_3_gram399_run32 :=
  run_from_eq row27031Orientation.signs 32 28 0x905495a39072928198a054a082a0a490a940954082302130a97495749154a05475a3907273a032a03270a450a4305410927590a450a4a9749574a05475a35273a3407340a430541095a450a4a05470a2541050a4a27332707340541050a470a254a1a14075a380a3a273a143a34090a7a974a47032707340 box27031_3_gram399_run0_eq (box27031_3_gram399_run32_eq)

def box27031_3_gram399 : Tree 12 := .close 60 0x905495a39072928198a054a082a0a490a940954082302130a97495749154a05475a3907273a032a03270a450a4305410927590a450a4a9749574a05475a35273a3407340a430541095a450a4a05470a2541050a4a27332707340541050a470a254a1a14075a380a3a273a143a34090a7a974a47032707340
private theorem box27031_3_gram399_checked : box27031_3_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram398_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram399_run (by decide +kernel)

private theorem box27031_3_gram400_run : box27031_3_gram398_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram398_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram398_right

private def box27031_3_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram398_right 0 0 0 10 (56520534105221) false).map Grid.toRows)
private def box27031_3_gram400_left : Option (Grid 12) := box27031_3_gram400_leftRows.map Grid.ofRows
private theorem box27031_3_gram400_left_eq : splitChild? row27031Orientation.signs box27031_3_gram398_right 0 0 0 10 (56520534105221) false = box27031_3_gram400_left := by decide +kernel

private def box27031_3_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram398_right 0 0 0 10 (56520534105221) true).map Grid.toRows)
private def box27031_3_gram400_right : Option (Grid 12) := box27031_3_gram400_rightRows.map Grid.ofRows
private theorem box27031_3_gram400_right_eq : splitChild? row27031Orientation.signs box27031_3_gram398_right 0 0 0 10 (56520534105221) true = box27031_3_gram400_right := by decide +kernel

private def box27031_3_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram400_left.bind (run row27031Orientation.signs 13 0x90419174a270714080a370a2a470a270a34070a2a27070a2a270))).map Grid.toRows)
private def box27031_3_gram401_run0 : Option (Grid 12) := box27031_3_gram401_run0Rows.map Grid.ofRows
private theorem box27031_3_gram401_run0_eq : (box27031_3_gram400_left.bind (run row27031Orientation.signs 13 0x90419174a270714080a370a2a470a270a34070a2a27070a2a270)) = box27031_3_gram401_run0 := by decide +kernel

private theorem box27031_3_gram401_run : box27031_3_gram400_left.bind (run row27031Orientation.signs 13 0x90419174a270714080a370a2a470a270a34070a2a27070a2a270) = box27031_3_gram401_run0 :=
  box27031_3_gram401_run0_eq

private def box27031_3_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram401_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box27031_3_gram401_left : Option (Grid 12) := box27031_3_gram401_leftRows.map Grid.ofRows
private theorem box27031_3_gram401_left_eq : splitChild? row27031Orientation.signs box27031_3_gram401_run0 0 0 4 7 (-134601616162645) false = box27031_3_gram401_left := by decide +kernel

private def box27031_3_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram401_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box27031_3_gram401_right : Option (Grid 12) := box27031_3_gram401_rightRows.map Grid.ofRows
private theorem box27031_3_gram401_right_eq : splitChild? row27031Orientation.signs box27031_3_gram401_run0 0 0 4 7 (-134601616162645) true = box27031_3_gram401_right := by decide +kernel

private def box27031_3_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram401_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_3_gram402_run0 : Option (Grid 12) := box27031_3_gram402_run0Rows.map Grid.ofRows
private theorem box27031_3_gram402_run0_eq : (box27031_3_gram401_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_3_gram402_run0 := by decide +kernel

private theorem box27031_3_gram402_run : box27031_3_gram401_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_3_gram402_run0 :=
  box27031_3_gram402_run0_eq

def box27031_3_gram402 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_3_gram402_checked : box27031_3_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram401_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram402_run (by decide +kernel)

private def box27031_3_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram401_right.bind (run row27031Orientation.signs 10 0x70949074907290819871904192a7a97491747140))).map Grid.toRows)
private def box27031_3_gram403_run0 : Option (Grid 12) := box27031_3_gram403_run0Rows.map Grid.ofRows
private theorem box27031_3_gram403_run0_eq : (box27031_3_gram401_right.bind (run row27031Orientation.signs 10 0x70949074907290819871904192a7a97491747140)) = box27031_3_gram403_run0 := by decide +kernel

private theorem box27031_3_gram403_run : box27031_3_gram401_right.bind (run row27031Orientation.signs 10 0x70949074907290819871904192a7a97491747140) = box27031_3_gram403_run0 :=
  box27031_3_gram403_run0_eq

def box27031_3_gram403 : Tree 12 := .close 10 0x70949074907290819871904192a7a97491747140
private theorem box27031_3_gram403_checked : box27031_3_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram401_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram403_run (by decide +kernel)

def box27031_3_gram401 : Tree 12 := .split 13 0x90419174a270714080a370a2a470a270a34070a2a27070a2a270 4 7 (-134601616162645) box27031_3_gram402 box27031_3_gram403
private theorem box27031_3_gram401_checked : box27031_3_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram400_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram401_run box27031_3_gram401_left_eq box27031_3_gram401_right_eq box27031_3_gram402_checked box27031_3_gram403_checked

private def box27031_3_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram400_right.bind (run row27031Orientation.signs 9 0x504154a0a47050a470a254a1a470a140a430))).map Grid.toRows)
private def box27031_3_gram404_run0 : Option (Grid 12) := box27031_3_gram404_run0Rows.map Grid.ofRows
private theorem box27031_3_gram404_run0_eq : (box27031_3_gram400_right.bind (run row27031Orientation.signs 9 0x504154a0a47050a470a254a1a470a140a430)) = box27031_3_gram404_run0 := by decide +kernel

private theorem box27031_3_gram404_run : box27031_3_gram400_right.bind (run row27031Orientation.signs 9 0x504154a0a47050a470a254a1a470a140a430) = box27031_3_gram404_run0 :=
  box27031_3_gram404_run0_eq

def box27031_3_gram404 : Tree 12 := .close 9 0x504154a0a47050a470a254a1a470a140a430
private theorem box27031_3_gram404_checked : box27031_3_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram400_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram404_run (by decide +kernel)

def box27031_3_gram400 : Tree 12 := .split 0 0x0 0 10 (56520534105221) box27031_3_gram401 box27031_3_gram404
private theorem box27031_3_gram400_checked : box27031_3_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram398_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram400_run box27031_3_gram400_left_eq box27031_3_gram400_right_eq box27031_3_gram401_checked box27031_3_gram404_checked

def box27031_3_gram398 : Tree 12 := .split 7 0xa4707130734070a287a073a0a430 4 7 (-158156286363845) box27031_3_gram399 box27031_3_gram400
private theorem box27031_3_gram398_checked : box27031_3_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram372_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram398_run box27031_3_gram398_left_eq box27031_3_gram398_right_eq box27031_3_gram399_checked box27031_3_gram400_checked

def box27031_3_gram372 : Tree 12 := .split 0 0x0 0 10 (32721792207815) box27031_3_gram373 box27031_3_gram398
private theorem box27031_3_gram372_checked : box27031_3_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram348_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram372_run box27031_3_gram372_left_eq box27031_3_gram372_right_eq box27031_3_gram373_checked box27031_3_gram398_checked

def box27031_3_gram348 : Tree 12 := .split 1 0xa497 0 7 (85181993922612) box27031_3_gram349 box27031_3_gram372
theorem box27031_3_gram348_checked : box27031_3_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram347_left = true :=
  Tree.checkToFrom_split_eq box27031_3_gram348_run box27031_3_gram348_left_eq box27031_3_gram348_right_eq box27031_3_gram349_checked box27031_3_gram372_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
