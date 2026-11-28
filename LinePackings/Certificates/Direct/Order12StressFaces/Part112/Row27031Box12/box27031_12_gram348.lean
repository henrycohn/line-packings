module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram347_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_12_gram348_run0 : Option (Grid 12) := box27031_12_gram348_run0Rows.map Grid.ofRows
private theorem box27031_12_gram348_run0_eq : (box27031_12_gram347_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_12_gram348_run0 := by decide +kernel

private theorem box27031_12_gram348_run : box27031_12_gram347_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_12_gram348_run0 :=
  box27031_12_gram348_run0_eq

private def box27031_12_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram348_run0 0 0 0 7 (92201724415886) false).map Grid.toRows)
private def box27031_12_gram348_left : Option (Grid 12) := box27031_12_gram348_leftRows.map Grid.ofRows
private theorem box27031_12_gram348_left_eq : splitChild? row27031Orientation.signs box27031_12_gram348_run0 0 0 0 7 (92201724415886) false = box27031_12_gram348_left := by decide +kernel

private def box27031_12_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram348_run0 0 0 0 7 (92201724415886) true).map Grid.toRows)
private def box27031_12_gram348_right : Option (Grid 12) := box27031_12_gram348_rightRows.map Grid.ofRows
private theorem box27031_12_gram348_right_eq : splitChild? row27031Orientation.signs box27031_12_gram348_run0 0 0 0 7 (92201724415886) true = box27031_12_gram348_right := by decide +kernel

private def box27031_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram348_left.bind (run row27031Orientation.signs 2 0x90727340))).map Grid.toRows)
private def box27031_12_gram349_run0 : Option (Grid 12) := box27031_12_gram349_run0Rows.map Grid.ofRows
private theorem box27031_12_gram349_run0_eq : (box27031_12_gram348_left.bind (run row27031Orientation.signs 2 0x90727340)) = box27031_12_gram349_run0 := by decide +kernel

private theorem box27031_12_gram349_run : box27031_12_gram348_left.bind (run row27031Orientation.signs 2 0x90727340) = box27031_12_gram349_run0 :=
  box27031_12_gram349_run0_eq

private def box27031_12_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram349_run0 0 0 0 10 (24798028388193) false).map Grid.toRows)
private def box27031_12_gram349_left : Option (Grid 12) := box27031_12_gram349_leftRows.map Grid.ofRows
private theorem box27031_12_gram349_left_eq : splitChild? row27031Orientation.signs box27031_12_gram349_run0 0 0 0 10 (24798028388193) false = box27031_12_gram349_left := by decide +kernel

private def box27031_12_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram349_run0 0 0 0 10 (24798028388193) true).map Grid.toRows)
private def box27031_12_gram349_right : Option (Grid 12) := box27031_12_gram349_rightRows.map Grid.ofRows
private theorem box27031_12_gram349_right_eq : splitChild? row27031Orientation.signs box27031_12_gram349_run0 0 0 0 10 (24798028388193) true = box27031_12_gram349_right := by decide +kernel

private def box27031_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram349_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_12_gram350_run0 : Option (Grid 12) := box27031_12_gram350_run0Rows.map Grid.ofRows
private theorem box27031_12_gram350_run0_eq : (box27031_12_gram349_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_12_gram350_run0 := by decide +kernel

private theorem box27031_12_gram350_run : box27031_12_gram349_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_12_gram350_run0 :=
  box27031_12_gram350_run0_eq

private def box27031_12_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram350_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram350_left : Option (Grid 12) := box27031_12_gram350_leftRows.map Grid.ofRows
private theorem box27031_12_gram350_left_eq : splitChild? row27031Orientation.signs box27031_12_gram350_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram350_left := by decide +kernel

private def box27031_12_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram350_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram350_right : Option (Grid 12) := box27031_12_gram350_rightRows.map Grid.ofRows
private theorem box27031_12_gram350_right_eq : splitChild? row27031Orientation.signs box27031_12_gram350_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram350_right := by decide +kernel

private def box27031_12_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram350_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_12_gram351_run0 : Option (Grid 12) := box27031_12_gram351_run0Rows.map Grid.ofRows
private theorem box27031_12_gram351_run0_eq : (box27031_12_gram350_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_12_gram351_run0 := by decide +kernel

private theorem box27031_12_gram351_run : box27031_12_gram350_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_12_gram351_run0 :=
  box27031_12_gram351_run0_eq

private def box27031_12_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram351_run0 0 0 0 7 (59394942950172) false).map Grid.toRows)
private def box27031_12_gram351_left : Option (Grid 12) := box27031_12_gram351_leftRows.map Grid.ofRows
private theorem box27031_12_gram351_left_eq : splitChild? row27031Orientation.signs box27031_12_gram351_run0 0 0 0 7 (59394942950172) false = box27031_12_gram351_left := by decide +kernel

private def box27031_12_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram351_run0 0 0 0 7 (59394942950172) true).map Grid.toRows)
private def box27031_12_gram351_right : Option (Grid 12) := box27031_12_gram351_rightRows.map Grid.ofRows
private theorem box27031_12_gram351_right_eq : splitChild? row27031Orientation.signs box27031_12_gram351_run0 0 0 0 7 (59394942950172) true = box27031_12_gram351_right := by decide +kernel

private def box27031_12_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram351_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340))).map Grid.toRows)
private def box27031_12_gram352_run0 : Option (Grid 12) := box27031_12_gram352_run0Rows.map Grid.ofRows
private theorem box27031_12_gram352_run0_eq : (box27031_12_gram351_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340)) = box27031_12_gram352_run0 := by decide +kernel

private theorem box27031_12_gram352_run : box27031_12_gram351_left.bind (run row27031Orientation.signs 6 0x90419174713090a7a4707340) = box27031_12_gram352_run0 :=
  box27031_12_gram352_run0_eq

private def box27031_12_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram352_run0 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram352_left : Option (Grid 12) := box27031_12_gram352_leftRows.map Grid.ofRows
private theorem box27031_12_gram352_left_eq : splitChild? row27031Orientation.signs box27031_12_gram352_run0 0 0 0 10 (1459170556510) false = box27031_12_gram352_left := by decide +kernel

private def box27031_12_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram352_run0 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram352_right : Option (Grid 12) := box27031_12_gram352_rightRows.map Grid.ofRows
private theorem box27031_12_gram352_right_eq : splitChild? row27031Orientation.signs box27031_12_gram352_run0 0 0 0 10 (1459170556510) true = box27031_12_gram352_right := by decide +kernel

private def box27031_12_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram352_left.bind (run row27031Orientation.signs 6 0x974090a790a4a97474a0a470))).map Grid.toRows)
private def box27031_12_gram353_run0 : Option (Grid 12) := box27031_12_gram353_run0Rows.map Grid.ofRows
private theorem box27031_12_gram353_run0_eq : (box27031_12_gram352_left.bind (run row27031Orientation.signs 6 0x974090a790a4a97474a0a470)) = box27031_12_gram353_run0 := by decide +kernel

private theorem box27031_12_gram353_run : box27031_12_gram352_left.bind (run row27031Orientation.signs 6 0x974090a790a4a97474a0a470) = box27031_12_gram353_run0 :=
  box27031_12_gram353_run0_eq

def box27031_12_gram353 : Tree 12 := .close 6 0x974090a790a4a97474a0a470
private theorem box27031_12_gram353_checked : box27031_12_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram352_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram353_run (by decide +kernel)

private theorem box27031_12_gram354_run : box27031_12_gram352_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram352_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram352_right

private def box27031_12_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram352_right 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram354_left : Option (Grid 12) := box27031_12_gram354_leftRows.map Grid.ofRows
private theorem box27031_12_gram354_left_eq : splitChild? row27031Orientation.signs box27031_12_gram352_right 0 0 4 7 (-185840251373118) false = box27031_12_gram354_left := by decide +kernel

private def box27031_12_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram352_right 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram354_right : Option (Grid 12) := box27031_12_gram354_rightRows.map Grid.ofRows
private theorem box27031_12_gram354_right_eq : splitChild? row27031Orientation.signs box27031_12_gram352_right 0 0 4 7 (-185840251373118) true = box27031_12_gram354_right := by decide +kernel

private def box27031_12_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram354_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974))).map Grid.toRows)
private def box27031_12_gram355_run0 : Option (Grid 12) := box27031_12_gram355_run0Rows.map Grid.ofRows
private theorem box27031_12_gram355_run0_eq : (box27031_12_gram354_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974)) = box27031_12_gram355_run0 := by decide +kernel

private theorem box27031_12_gram355_run : box27031_12_gram354_left.bind (run row27031Orientation.signs 4 0xa970a94090a4a974) = box27031_12_gram355_run0 :=
  box27031_12_gram355_run0_eq

def box27031_12_gram355 : Tree 12 := .close 4 0xa970a94090a4a974
private theorem box27031_12_gram355_checked : box27031_12_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram354_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram355_run (by decide +kernel)

private def box27031_12_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram354_right.bind (run row27031Orientation.signs 3 0xa094a974a470))).map Grid.toRows)
private def box27031_12_gram356_run0 : Option (Grid 12) := box27031_12_gram356_run0Rows.map Grid.ofRows
private theorem box27031_12_gram356_run0_eq : (box27031_12_gram354_right.bind (run row27031Orientation.signs 3 0xa094a974a470)) = box27031_12_gram356_run0 := by decide +kernel

private theorem box27031_12_gram356_run : box27031_12_gram354_right.bind (run row27031Orientation.signs 3 0xa094a974a470) = box27031_12_gram356_run0 :=
  box27031_12_gram356_run0_eq

def box27031_12_gram356 : Tree 12 := .close 3 0xa094a974a470
private theorem box27031_12_gram356_checked : box27031_12_gram356.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram354_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram356_run (by decide +kernel)

def box27031_12_gram354 : Tree 12 := .split 0 0x0 4 7 (-185840251373118) box27031_12_gram355 box27031_12_gram356
private theorem box27031_12_gram354_checked : box27031_12_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram352_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram354_run box27031_12_gram354_left_eq box27031_12_gram354_right_eq box27031_12_gram355_checked box27031_12_gram356_checked

def box27031_12_gram352 : Tree 12 := .split 6 0x90419174713090a7a4707340 0 10 (1459170556510) box27031_12_gram353 box27031_12_gram354
private theorem box27031_12_gram352_checked : box27031_12_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram351_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram352_run box27031_12_gram352_left_eq box27031_12_gram352_right_eq box27031_12_gram353_checked box27031_12_gram354_checked

private def box27031_12_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram351_right.bind (run row27031Orientation.signs 5 0x904191747130734073a0))).map Grid.toRows)
private def box27031_12_gram357_run0 : Option (Grid 12) := box27031_12_gram357_run0Rows.map Grid.ofRows
private theorem box27031_12_gram357_run0_eq : (box27031_12_gram351_right.bind (run row27031Orientation.signs 5 0x904191747130734073a0)) = box27031_12_gram357_run0 := by decide +kernel

private theorem box27031_12_gram357_run : box27031_12_gram351_right.bind (run row27031Orientation.signs 5 0x904191747130734073a0) = box27031_12_gram357_run0 :=
  box27031_12_gram357_run0_eq

private def box27031_12_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram357_run0 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram357_left : Option (Grid 12) := box27031_12_gram357_leftRows.map Grid.ofRows
private theorem box27031_12_gram357_left_eq : splitChild? row27031Orientation.signs box27031_12_gram357_run0 0 0 0 10 (1459170556510) false = box27031_12_gram357_left := by decide +kernel

private def box27031_12_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram357_run0 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram357_right : Option (Grid 12) := box27031_12_gram357_rightRows.map Grid.ofRows
private theorem box27031_12_gram357_right_eq : splitChild? row27031Orientation.signs box27031_12_gram357_run0 0 0 0 10 (1459170556510) true = box27031_12_gram357_right := by decide +kernel

private def box27031_12_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram357_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_12_gram358_run0 : Option (Grid 12) := box27031_12_gram358_run0Rows.map Grid.ofRows
private theorem box27031_12_gram358_run0_eq : (box27031_12_gram357_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_12_gram358_run0 := by decide +kernel

private theorem box27031_12_gram358_run : box27031_12_gram357_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_12_gram358_run0 :=
  box27031_12_gram358_run0_eq

private def box27031_12_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram358_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram358_left : Option (Grid 12) := box27031_12_gram358_leftRows.map Grid.ofRows
private theorem box27031_12_gram358_left_eq : splitChild? row27031Orientation.signs box27031_12_gram358_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram358_left := by decide +kernel

private def box27031_12_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram358_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram358_right : Option (Grid 12) := box27031_12_gram358_rightRows.map Grid.ofRows
private theorem box27031_12_gram358_right_eq : splitChild? row27031Orientation.signs box27031_12_gram358_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram358_right := by decide +kernel

private def box27031_12_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram358_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a497))).map Grid.toRows)
private def box27031_12_gram359_run0 : Option (Grid 12) := box27031_12_gram359_run0Rows.map Grid.ofRows
private theorem box27031_12_gram359_run0_eq : (box27031_12_gram358_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a497)) = box27031_12_gram359_run0 := by decide +kernel

private theorem box27031_12_gram359_run : box27031_12_gram358_left.bind (run row27031Orientation.signs 5 0x907292a090a4a974a497) = box27031_12_gram359_run0 :=
  box27031_12_gram359_run0_eq

def box27031_12_gram359 : Tree 12 := .close 5 0x907292a090a4a974a497
private theorem box27031_12_gram359_checked : box27031_12_gram359.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram358_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram359_run (by decide +kernel)

private def box27031_12_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram358_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_12_gram360_run0 : Option (Grid 12) := box27031_12_gram360_run0Rows.map Grid.ofRows
private theorem box27031_12_gram360_run0_eq : (box27031_12_gram358_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_12_gram360_run0 := by decide +kernel

private theorem box27031_12_gram360_run : box27031_12_gram358_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_12_gram360_run0 :=
  box27031_12_gram360_run0_eq

def box27031_12_gram360 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_12_gram360_checked : box27031_12_gram360.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram358_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram360_run (by decide +kernel)

def box27031_12_gram358 : Tree 12 := .split 2 0xa270a430 4 7 (-185840251373118) box27031_12_gram359 box27031_12_gram360
private theorem box27031_12_gram358_checked : box27031_12_gram358.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram357_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram358_run box27031_12_gram358_left_eq box27031_12_gram358_right_eq box27031_12_gram359_checked box27031_12_gram360_checked

private def box27031_12_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram357_right.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_12_gram361_run0 : Option (Grid 12) := box27031_12_gram361_run0Rows.map Grid.ofRows
private theorem box27031_12_gram361_run0_eq : (box27031_12_gram357_right.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_12_gram361_run0 := by decide +kernel

private theorem box27031_12_gram361_run : box27031_12_gram357_right.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_12_gram361_run0 :=
  box27031_12_gram361_run0_eq

private def box27031_12_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram361_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram361_left : Option (Grid 12) := box27031_12_gram361_leftRows.map Grid.ofRows
private theorem box27031_12_gram361_left_eq : splitChild? row27031Orientation.signs box27031_12_gram361_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram361_left := by decide +kernel

private def box27031_12_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram361_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram361_right : Option (Grid 12) := box27031_12_gram361_rightRows.map Grid.ofRows
private theorem box27031_12_gram361_right_eq : splitChild? row27031Orientation.signs box27031_12_gram361_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram361_right := by decide +kernel

private def box27031_12_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram361_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_12_gram362_run0 : Option (Grid 12) := box27031_12_gram362_run0Rows.map Grid.ofRows
private theorem box27031_12_gram362_run0_eq : (box27031_12_gram361_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_12_gram362_run0 := by decide +kernel

private theorem box27031_12_gram362_run : box27031_12_gram361_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_12_gram362_run0 :=
  box27031_12_gram362_run0_eq

def box27031_12_gram362 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_12_gram362_checked : box27031_12_gram362.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram361_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram362_run (by decide +kernel)

private def box27031_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram361_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470))).map Grid.toRows)
private def box27031_12_gram363_run0 : Option (Grid 12) := box27031_12_gram363_run0Rows.map Grid.ofRows
private theorem box27031_12_gram363_run0_eq : (box27031_12_gram361_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470)) = box27031_12_gram363_run0 := by decide +kernel

private theorem box27031_12_gram363_run : box27031_12_gram361_right.bind (run row27031Orientation.signs 6 0xa970a92092a790a4a974a470) = box27031_12_gram363_run0 :=
  box27031_12_gram363_run0_eq

def box27031_12_gram363 : Tree 12 := .close 6 0xa970a92092a790a4a974a470
private theorem box27031_12_gram363_checked : box27031_12_gram363.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram361_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram363_run (by decide +kernel)

def box27031_12_gram361 : Tree 12 := .split 2 0xa270a430 4 7 (-185840251373118) box27031_12_gram362 box27031_12_gram363
private theorem box27031_12_gram361_checked : box27031_12_gram361.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram357_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram361_run box27031_12_gram361_left_eq box27031_12_gram361_right_eq box27031_12_gram362_checked box27031_12_gram363_checked

def box27031_12_gram357 : Tree 12 := .split 5 0x904191747130734073a0 0 10 (1459170556510) box27031_12_gram358 box27031_12_gram361
private theorem box27031_12_gram357_checked : box27031_12_gram357.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram351_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram357_run box27031_12_gram357_left_eq box27031_12_gram357_right_eq box27031_12_gram358_checked box27031_12_gram361_checked

def box27031_12_gram351 : Tree 12 := .split 1 0xa497 0 7 (59394942950172) box27031_12_gram352 box27031_12_gram357
private theorem box27031_12_gram351_checked : box27031_12_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram350_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram351_run box27031_12_gram351_left_eq box27031_12_gram351_right_eq box27031_12_gram352_checked box27031_12_gram357_checked

private theorem box27031_12_gram364_run : box27031_12_gram350_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram350_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram350_right

private def box27031_12_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram350_right 0 0 0 7 (59394942950172) false).map Grid.toRows)
private def box27031_12_gram364_left : Option (Grid 12) := box27031_12_gram364_leftRows.map Grid.ofRows
private theorem box27031_12_gram364_left_eq : splitChild? row27031Orientation.signs box27031_12_gram350_right 0 0 0 7 (59394942950172) false = box27031_12_gram364_left := by decide +kernel

private def box27031_12_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram350_right 0 0 0 7 (59394942950172) true).map Grid.toRows)
private def box27031_12_gram364_right : Option (Grid 12) := box27031_12_gram364_rightRows.map Grid.ofRows
private theorem box27031_12_gram364_right_eq : splitChild? row27031Orientation.signs box27031_12_gram350_right 0 0 0 7 (59394942950172) true = box27031_12_gram364_right := by decide +kernel

private def box27031_12_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram364_left.bind (run row27031Orientation.signs 25 0x324032104297423192703270734042302130321074a990a4a9749041a470213074a99174a470327073407140713074a9a470))).map Grid.toRows)
private def box27031_12_gram365_run0 : Option (Grid 12) := box27031_12_gram365_run0Rows.map Grid.ofRows
private theorem box27031_12_gram365_run0_eq : (box27031_12_gram364_left.bind (run row27031Orientation.signs 25 0x324032104297423192703270734042302130321074a990a4a9749041a470213074a99174a470327073407140713074a9a470)) = box27031_12_gram365_run0 := by decide +kernel

private theorem box27031_12_gram365_run : box27031_12_gram364_left.bind (run row27031Orientation.signs 25 0x324032104297423192703270734042302130321074a990a4a9749041a470213074a99174a470327073407140713074a9a470) = box27031_12_gram365_run0 :=
  box27031_12_gram365_run0_eq

def box27031_12_gram365 : Tree 12 := .close 25 0x324032104297423192703270734042302130321074a990a4a9749041a470213074a99174a470327073407140713074a9a470
private theorem box27031_12_gram365_checked : box27031_12_gram365.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram364_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram365_run (by decide +kernel)

private def box27031_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram364_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0))).map Grid.toRows)
private def box27031_12_gram366_run0 : Option (Grid 12) := box27031_12_gram366_run0Rows.map Grid.ofRows
private theorem box27031_12_gram366_run0_eq : (box27031_12_gram364_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0)) = box27031_12_gram366_run0 := by decide +kernel

private theorem box27031_12_gram366_run : box27031_12_gram364_right.bind (run row27031Orientation.signs 5 0x904191747140713073a0) = box27031_12_gram366_run0 :=
  box27031_12_gram366_run0_eq

private def box27031_12_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram366_run0 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram366_left : Option (Grid 12) := box27031_12_gram366_leftRows.map Grid.ofRows
private theorem box27031_12_gram366_left_eq : splitChild? row27031Orientation.signs box27031_12_gram366_run0 0 0 0 10 (1459170556510) false = box27031_12_gram366_left := by decide +kernel

private def box27031_12_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram366_run0 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram366_right : Option (Grid 12) := box27031_12_gram366_rightRows.map Grid.ofRows
private theorem box27031_12_gram366_right_eq : splitChild? row27031Orientation.signs box27031_12_gram366_run0 0 0 0 10 (1459170556510) true = box27031_12_gram366_right := by decide +kernel

private def box27031_12_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram366_left.bind (run row27031Orientation.signs 9 0xa497a940907292a1a97121a0a140a470a270))).map Grid.toRows)
private def box27031_12_gram367_run0 : Option (Grid 12) := box27031_12_gram367_run0Rows.map Grid.ofRows
private theorem box27031_12_gram367_run0_eq : (box27031_12_gram366_left.bind (run row27031Orientation.signs 9 0xa497a940907292a1a97121a0a140a470a270)) = box27031_12_gram367_run0 := by decide +kernel

private theorem box27031_12_gram367_run : box27031_12_gram366_left.bind (run row27031Orientation.signs 9 0xa497a940907292a1a97121a0a140a470a270) = box27031_12_gram367_run0 :=
  box27031_12_gram367_run0_eq

def box27031_12_gram367 : Tree 12 := .close 9 0xa497a940907292a1a97121a0a140a470a270
private theorem box27031_12_gram367_checked : box27031_12_gram367.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram366_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram367_run (by decide +kernel)

private def box27031_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram366_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram368_run0 : Option (Grid 12) := box27031_12_gram368_run0Rows.map Grid.ofRows
private theorem box27031_12_gram368_run0_eq : (box27031_12_gram366_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram368_run0 := by decide +kernel

private theorem box27031_12_gram368_run : box27031_12_gram366_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram368_run0 :=
  box27031_12_gram368_run0_eq

private def box27031_12_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram368_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram368_left : Option (Grid 12) := box27031_12_gram368_leftRows.map Grid.ofRows
private theorem box27031_12_gram368_left_eq : splitChild? row27031Orientation.signs box27031_12_gram368_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram368_left := by decide +kernel

private def box27031_12_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram368_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram368_right : Option (Grid 12) := box27031_12_gram368_rightRows.map Grid.ofRows
private theorem box27031_12_gram368_right_eq : splitChild? row27031Orientation.signs box27031_12_gram368_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram368_right := by decide +kernel

private def box27031_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram368_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_12_gram369_run0 : Option (Grid 12) := box27031_12_gram369_run0Rows.map Grid.ofRows
private theorem box27031_12_gram369_run0_eq : (box27031_12_gram368_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_12_gram369_run0 := by decide +kernel

private theorem box27031_12_gram369_run : box27031_12_gram368_left.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_12_gram369_run0 :=
  box27031_12_gram369_run0_eq

def box27031_12_gram369 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_12_gram369_checked : box27031_12_gram369.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram368_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram369_run (by decide +kernel)

private def box27031_12_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram368_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_12_gram370_run0 : Option (Grid 12) := box27031_12_gram370_run0Rows.map Grid.ofRows
private theorem box27031_12_gram370_run0_eq : (box27031_12_gram368_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470)) = box27031_12_gram370_run0 := by decide +kernel

private theorem box27031_12_gram370_run : box27031_12_gram368_right.bind (run row27031Orientation.signs 6 0x907292a0a97090a4a974a470) = box27031_12_gram370_run0 :=
  box27031_12_gram370_run0_eq

def box27031_12_gram370 : Tree 12 := .close 6 0x907292a0a97090a4a974a470
private theorem box27031_12_gram370_checked : box27031_12_gram370.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram368_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram370_run (by decide +kernel)

def box27031_12_gram368 : Tree 12 := .split 1 0xa270 4 7 (-140339654262072) box27031_12_gram369 box27031_12_gram370
private theorem box27031_12_gram368_checked : box27031_12_gram368.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram366_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram368_run box27031_12_gram368_left_eq box27031_12_gram368_right_eq box27031_12_gram369_checked box27031_12_gram370_checked

def box27031_12_gram366 : Tree 12 := .split 5 0x904191747140713073a0 0 10 (1459170556510) box27031_12_gram367 box27031_12_gram368
private theorem box27031_12_gram366_checked : box27031_12_gram366.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram364_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram366_run box27031_12_gram366_left_eq box27031_12_gram366_right_eq box27031_12_gram367_checked box27031_12_gram368_checked

def box27031_12_gram364 : Tree 12 := .split 0 0x0 0 7 (59394942950172) box27031_12_gram365 box27031_12_gram366
private theorem box27031_12_gram364_checked : box27031_12_gram364.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram350_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram364_run box27031_12_gram364_left_eq box27031_12_gram364_right_eq box27031_12_gram365_checked box27031_12_gram366_checked

def box27031_12_gram350 : Tree 12 := .split 2 0x73a0a430 4 7 (-163089952817595) box27031_12_gram351 box27031_12_gram364
private theorem box27031_12_gram350_checked : box27031_12_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram349_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram350_run box27031_12_gram350_left_eq box27031_12_gram350_right_eq box27031_12_gram351_checked box27031_12_gram364_checked

private def box27031_12_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram349_right.bind (run row27031Orientation.signs 4 0x42a773a0a270a430))).map Grid.toRows)
private def box27031_12_gram371_run0 : Option (Grid 12) := box27031_12_gram371_run0Rows.map Grid.ofRows
private theorem box27031_12_gram371_run0_eq : (box27031_12_gram349_right.bind (run row27031Orientation.signs 4 0x42a773a0a270a430)) = box27031_12_gram371_run0 := by decide +kernel

private theorem box27031_12_gram371_run : box27031_12_gram349_right.bind (run row27031Orientation.signs 4 0x42a773a0a270a430) = box27031_12_gram371_run0 :=
  box27031_12_gram371_run0_eq

private def box27031_12_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram371_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram371_left : Option (Grid 12) := box27031_12_gram371_leftRows.map Grid.ofRows
private theorem box27031_12_gram371_left_eq : splitChild? row27031Orientation.signs box27031_12_gram371_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram371_left := by decide +kernel

private def box27031_12_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram371_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram371_right : Option (Grid 12) := box27031_12_gram371_rightRows.map Grid.ofRows
private theorem box27031_12_gram371_right_eq : splitChild? row27031Orientation.signs box27031_12_gram371_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram371_right := by decide +kernel

private def box27031_12_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram371_left.bind (run row27031Orientation.signs 3 0x54a1a140a497))).map Grid.toRows)
private def box27031_12_gram372_run0 : Option (Grid 12) := box27031_12_gram372_run0Rows.map Grid.ofRows
private theorem box27031_12_gram372_run0_eq : (box27031_12_gram371_left.bind (run row27031Orientation.signs 3 0x54a1a140a497)) = box27031_12_gram372_run0 := by decide +kernel

private theorem box27031_12_gram372_run : box27031_12_gram371_left.bind (run row27031Orientation.signs 3 0x54a1a140a497) = box27031_12_gram372_run0 :=
  box27031_12_gram372_run0_eq

private def box27031_12_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram372_run0 0 0 0 7 (59394942950172) false).map Grid.toRows)
private def box27031_12_gram372_left : Option (Grid 12) := box27031_12_gram372_leftRows.map Grid.ofRows
private theorem box27031_12_gram372_left_eq : splitChild? row27031Orientation.signs box27031_12_gram372_run0 0 0 0 7 (59394942950172) false = box27031_12_gram372_left := by decide +kernel

private def box27031_12_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram372_run0 0 0 0 7 (59394942950172) true).map Grid.toRows)
private def box27031_12_gram372_right : Option (Grid 12) := box27031_12_gram372_rightRows.map Grid.ofRows
private theorem box27031_12_gram372_right_eq : splitChild? row27031Orientation.signs box27031_12_gram372_run0 0 0 0 7 (59394942950172) true = box27031_12_gram372_right := by decide +kernel

private def box27031_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram372_left.bind (run row27031Orientation.signs 10 0x541050a4541050a49041541050a4917490727130))).map Grid.toRows)
private def box27031_12_gram373_run0 : Option (Grid 12) := box27031_12_gram373_run0Rows.map Grid.ofRows
private theorem box27031_12_gram373_run0_eq : (box27031_12_gram372_left.bind (run row27031Orientation.signs 10 0x541050a4541050a49041541050a4917490727130)) = box27031_12_gram373_run0 := by decide +kernel

private theorem box27031_12_gram373_run : box27031_12_gram372_left.bind (run row27031Orientation.signs 10 0x541050a4541050a49041541050a4917490727130) = box27031_12_gram373_run0 :=
  box27031_12_gram373_run0_eq

private def box27031_12_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram373_run0 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram373_left : Option (Grid 12) := box27031_12_gram373_leftRows.map Grid.ofRows
private theorem box27031_12_gram373_left_eq : splitChild? row27031Orientation.signs box27031_12_gram373_run0 0 0 0 10 (48136886219876) false = box27031_12_gram373_left := by decide +kernel

private def box27031_12_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram373_run0 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram373_right : Option (Grid 12) := box27031_12_gram373_rightRows.map Grid.ofRows
private theorem box27031_12_gram373_right_eq : splitChild? row27031Orientation.signs box27031_12_gram373_run0 0 0 0 10 (48136886219876) true = box27031_12_gram373_right := by decide +kernel

private def box27031_12_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram373_left.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram374_run0 : Option (Grid 12) := box27031_12_gram374_run0Rows.map Grid.ofRows
private theorem box27031_12_gram374_run0_eq : (box27031_12_gram373_left.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram374_run0 := by decide +kernel

private theorem box27031_12_gram374_run : box27031_12_gram373_left.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram374_run0 :=
  box27031_12_gram374_run0_eq

private def box27031_12_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram374_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram374_left : Option (Grid 12) := box27031_12_gram374_leftRows.map Grid.ofRows
private theorem box27031_12_gram374_left_eq : splitChild? row27031Orientation.signs box27031_12_gram374_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram374_left := by decide +kernel

private def box27031_12_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram374_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram374_right : Option (Grid 12) := box27031_12_gram374_rightRows.map Grid.ofRows
private theorem box27031_12_gram374_right_eq : splitChild? row27031Orientation.signs box27031_12_gram374_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram374_right := by decide +kernel

private def box27031_12_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram374_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974))).map Grid.toRows)
private def box27031_12_gram375_run0 : Option (Grid 12) := box27031_12_gram375_run0Rows.map Grid.ofRows
private theorem box27031_12_gram375_run0_eq : (box27031_12_gram374_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974)) = box27031_12_gram375_run0 := by decide +kernel

private theorem box27031_12_gram375_run : box27031_12_gram374_left.bind (run row27031Orientation.signs 5 0xa970a940a49790a4a974) = box27031_12_gram375_run0 :=
  box27031_12_gram375_run0_eq

def box27031_12_gram375 : Tree 12 := .close 5 0xa970a940a49790a4a974
private theorem box27031_12_gram375_checked : box27031_12_gram375.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram374_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram375_run (by decide +kernel)

private def box27031_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram374_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470))).map Grid.toRows)
private def box27031_12_gram376_run0 : Option (Grid 12) := box27031_12_gram376_run0Rows.map Grid.ofRows
private theorem box27031_12_gram376_run0_eq : (box27031_12_gram374_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470)) = box27031_12_gram376_run0 := by decide +kernel

private theorem box27031_12_gram376_run : box27031_12_gram374_right.bind (run row27031Orientation.signs 5 0xa970a94090a4a974a470) = box27031_12_gram376_run0 :=
  box27031_12_gram376_run0_eq

def box27031_12_gram376 : Tree 12 := .close 5 0xa970a94090a4a974a470
private theorem box27031_12_gram376_checked : box27031_12_gram376.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram374_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram376_run (by decide +kernel)

def box27031_12_gram374 : Tree 12 := .split 1 0xa430 4 7 (-185840251373118) box27031_12_gram375 box27031_12_gram376
private theorem box27031_12_gram374_checked : box27031_12_gram374.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram373_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram374_run box27031_12_gram374_left_eq box27031_12_gram374_right_eq box27031_12_gram375_checked box27031_12_gram376_checked

private def box27031_12_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram373_right.bind (run row27031Orientation.signs 8 0xa970a94090a4a974a05454a0a450a430))).map Grid.toRows)
private def box27031_12_gram377_run0 : Option (Grid 12) := box27031_12_gram377_run0Rows.map Grid.ofRows
private theorem box27031_12_gram377_run0_eq : (box27031_12_gram373_right.bind (run row27031Orientation.signs 8 0xa970a94090a4a974a05454a0a450a430)) = box27031_12_gram377_run0 := by decide +kernel

private theorem box27031_12_gram377_run : box27031_12_gram373_right.bind (run row27031Orientation.signs 8 0xa970a94090a4a974a05454a0a450a430) = box27031_12_gram377_run0 :=
  box27031_12_gram377_run0_eq

def box27031_12_gram377 : Tree 12 := .close 8 0xa970a94090a4a974a05454a0a450a430
private theorem box27031_12_gram377_checked : box27031_12_gram377.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram373_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram377_run (by decide +kernel)

def box27031_12_gram373 : Tree 12 := .split 10 0x541050a4541050a49041541050a4917490727130 0 10 (48136886219876) box27031_12_gram374 box27031_12_gram377
private theorem box27031_12_gram373_checked : box27031_12_gram373.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram372_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram373_run box27031_12_gram373_left_eq box27031_12_gram373_right_eq box27031_12_gram374_checked box27031_12_gram377_checked

private def box27031_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram372_right.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a49174713073a0))).map Grid.toRows)
private def box27031_12_gram378_run0 : Option (Grid 12) := box27031_12_gram378_run0Rows.map Grid.ofRows
private theorem box27031_12_gram378_run0_eq : (box27031_12_gram372_right.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a49174713073a0)) = box27031_12_gram378_run0 := by decide +kernel

private theorem box27031_12_gram378_run : box27031_12_gram372_right.bind (run row27031Orientation.signs 12 0x541050a4541050a4541050a49041541050a49174713073a0) = box27031_12_gram378_run0 :=
  box27031_12_gram378_run0_eq

private def box27031_12_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram378_run0 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram378_left : Option (Grid 12) := box27031_12_gram378_leftRows.map Grid.ofRows
private theorem box27031_12_gram378_left_eq : splitChild? row27031Orientation.signs box27031_12_gram378_run0 0 0 0 10 (48136886219876) false = box27031_12_gram378_left := by decide +kernel

private def box27031_12_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram378_run0 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram378_right : Option (Grid 12) := box27031_12_gram378_rightRows.map Grid.ofRows
private theorem box27031_12_gram378_right_eq : splitChild? row27031Orientation.signs box27031_12_gram378_run0 0 0 0 10 (48136886219876) true = box27031_12_gram378_right := by decide +kernel

private def box27031_12_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram378_left.bind (run row27031Orientation.signs 6 0x4231213042a032a0a270a430))).map Grid.toRows)
private def box27031_12_gram379_run0 : Option (Grid 12) := box27031_12_gram379_run0Rows.map Grid.ofRows
private theorem box27031_12_gram379_run0_eq : (box27031_12_gram378_left.bind (run row27031Orientation.signs 6 0x4231213042a032a0a270a430)) = box27031_12_gram379_run0 := by decide +kernel

private theorem box27031_12_gram379_run : box27031_12_gram378_left.bind (run row27031Orientation.signs 6 0x4231213042a032a0a270a430) = box27031_12_gram379_run0 :=
  box27031_12_gram379_run0_eq

private def box27031_12_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram379_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram379_left : Option (Grid 12) := box27031_12_gram379_leftRows.map Grid.ofRows
private theorem box27031_12_gram379_left_eq : splitChild? row27031Orientation.signs box27031_12_gram379_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram379_left := by decide +kernel

private def box27031_12_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram379_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram379_right : Option (Grid 12) := box27031_12_gram379_rightRows.map Grid.ofRows
private theorem box27031_12_gram379_right_eq : splitChild? row27031Orientation.signs box27031_12_gram379_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram379_right := by decide +kernel

private def box27031_12_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram379_left.bind (run row27031Orientation.signs 6 0xa420429792a4a974a4704270))).map Grid.toRows)
private def box27031_12_gram380_run0 : Option (Grid 12) := box27031_12_gram380_run0Rows.map Grid.ofRows
private theorem box27031_12_gram380_run0_eq : (box27031_12_gram379_left.bind (run row27031Orientation.signs 6 0xa420429792a4a974a4704270)) = box27031_12_gram380_run0 := by decide +kernel

private theorem box27031_12_gram380_run : box27031_12_gram379_left.bind (run row27031Orientation.signs 6 0xa420429792a4a974a4704270) = box27031_12_gram380_run0 :=
  box27031_12_gram380_run0_eq

def box27031_12_gram380 : Tree 12 := .close 6 0xa420429792a4a974a4704270
private theorem box27031_12_gram380_checked : box27031_12_gram380.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram379_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram380_run (by decide +kernel)

private def box27031_12_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram379_right.bind (run row27031Orientation.signs 4 0x9072924090a4a974))).map Grid.toRows)
private def box27031_12_gram381_run0 : Option (Grid 12) := box27031_12_gram381_run0Rows.map Grid.ofRows
private theorem box27031_12_gram381_run0_eq : (box27031_12_gram379_right.bind (run row27031Orientation.signs 4 0x9072924090a4a974)) = box27031_12_gram381_run0 := by decide +kernel

private theorem box27031_12_gram381_run : box27031_12_gram379_right.bind (run row27031Orientation.signs 4 0x9072924090a4a974) = box27031_12_gram381_run0 :=
  box27031_12_gram381_run0_eq

def box27031_12_gram381 : Tree 12 := .close 4 0x9072924090a4a974
private theorem box27031_12_gram381_checked : box27031_12_gram381.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram379_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram381_run (by decide +kernel)

def box27031_12_gram379 : Tree 12 := .split 6 0x4231213042a032a0a270a430 4 7 (-185840251373118) box27031_12_gram380 box27031_12_gram381
private theorem box27031_12_gram379_checked : box27031_12_gram379.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram378_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram379_run box27031_12_gram379_left_eq box27031_12_gram379_right_eq box27031_12_gram380_checked box27031_12_gram381_checked

private def box27031_12_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram378_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a270a450a430))).map Grid.toRows)
private def box27031_12_gram382_run0 : Option (Grid 12) := box27031_12_gram382_run0Rows.map Grid.ofRows
private theorem box27031_12_gram382_run0_eq : (box27031_12_gram378_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a270a450a430)) = box27031_12_gram382_run0 := by decide +kernel

private theorem box27031_12_gram382_run : box27031_12_gram378_right.bind (run row27031Orientation.signs 11 0xa42042a992a4a974a05474a054a042a0a270a450a430) = box27031_12_gram382_run0 :=
  box27031_12_gram382_run0_eq

def box27031_12_gram382 : Tree 12 := .close 11 0xa42042a992a4a974a05474a054a042a0a270a450a430
private theorem box27031_12_gram382_checked : box27031_12_gram382.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram378_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram382_run (by decide +kernel)

def box27031_12_gram378 : Tree 12 := .split 12 0x541050a4541050a4541050a49041541050a49174713073a0 0 10 (48136886219876) box27031_12_gram379 box27031_12_gram382
private theorem box27031_12_gram378_checked : box27031_12_gram378.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram372_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram378_run box27031_12_gram378_left_eq box27031_12_gram378_right_eq box27031_12_gram379_checked box27031_12_gram382_checked

def box27031_12_gram372 : Tree 12 := .split 3 0x54a1a140a497 0 7 (59394942950172) box27031_12_gram373 box27031_12_gram378
private theorem box27031_12_gram372_checked : box27031_12_gram372.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram371_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram372_run box27031_12_gram372_left_eq box27031_12_gram372_right_eq box27031_12_gram373_checked box27031_12_gram378_checked

private theorem box27031_12_gram383_run : box27031_12_gram371_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram371_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram371_right

private def box27031_12_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram371_right 0 0 0 7 (59394942950172) false).map Grid.toRows)
private def box27031_12_gram383_left : Option (Grid 12) := box27031_12_gram383_leftRows.map Grid.ofRows
private theorem box27031_12_gram383_left_eq : splitChild? row27031Orientation.signs box27031_12_gram371_right 0 0 0 7 (59394942950172) false = box27031_12_gram383_left := by decide +kernel

private def box27031_12_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram371_right 0 0 0 7 (59394942950172) true).map Grid.toRows)
private def box27031_12_gram383_right : Option (Grid 12) := box27031_12_gram383_rightRows.map Grid.ofRows
private theorem box27031_12_gram383_right_eq : splitChild? row27031Orientation.signs box27031_12_gram371_right 0 0 0 7 (59394942950172) true = box27031_12_gram383_right := by decide +kernel

private def box27031_12_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram383_left.bind (run row27031Orientation.signs 11 0x32102130321021309041917490723270734071407130))).map Grid.toRows)
private def box27031_12_gram384_run0 : Option (Grid 12) := box27031_12_gram384_run0Rows.map Grid.ofRows
private theorem box27031_12_gram384_run0_eq : (box27031_12_gram383_left.bind (run row27031Orientation.signs 11 0x32102130321021309041917490723270734071407130)) = box27031_12_gram384_run0 := by decide +kernel

private theorem box27031_12_gram384_run : box27031_12_gram383_left.bind (run row27031Orientation.signs 11 0x32102130321021309041917490723270734071407130) = box27031_12_gram384_run0 :=
  box27031_12_gram384_run0_eq

private def box27031_12_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram384_run0 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram384_left : Option (Grid 12) := box27031_12_gram384_leftRows.map Grid.ofRows
private theorem box27031_12_gram384_left_eq : splitChild? row27031Orientation.signs box27031_12_gram384_run0 0 0 0 10 (48136886219876) false = box27031_12_gram384_left := by decide +kernel

private def box27031_12_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram384_run0 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram384_right : Option (Grid 12) := box27031_12_gram384_rightRows.map Grid.ofRows
private theorem box27031_12_gram384_right_eq : splitChild? row27031Orientation.signs box27031_12_gram384_run0 0 0 0 10 (48136886219876) true = box27031_12_gram384_right := by decide +kernel

private theorem box27031_12_gram385_run : box27031_12_gram384_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram384_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram384_left

private def box27031_12_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram384_left 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram385_left : Option (Grid 12) := box27031_12_gram385_leftRows.map Grid.ofRows
private theorem box27031_12_gram385_left_eq : splitChild? row27031Orientation.signs box27031_12_gram384_left 0 0 4 7 (-140339654262072) false = box27031_12_gram385_left := by decide +kernel

private def box27031_12_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram384_left 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram385_right : Option (Grid 12) := box27031_12_gram385_rightRows.map Grid.ofRows
private theorem box27031_12_gram385_right_eq : splitChild? row27031Orientation.signs box27031_12_gram384_left 0 0 4 7 (-140339654262072) true = box27031_12_gram385_right := by decide +kernel

private def box27031_12_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram385_left.bind (run row27031Orientation.signs 9 0xa0977094a97490749041a940a4979174a470))).map Grid.toRows)
private def box27031_12_gram386_run0 : Option (Grid 12) := box27031_12_gram386_run0Rows.map Grid.ofRows
private theorem box27031_12_gram386_run0_eq : (box27031_12_gram385_left.bind (run row27031Orientation.signs 9 0xa0977094a97490749041a940a4979174a470)) = box27031_12_gram386_run0 := by decide +kernel

private theorem box27031_12_gram386_run : box27031_12_gram385_left.bind (run row27031Orientation.signs 9 0xa0977094a97490749041a940a4979174a470) = box27031_12_gram386_run0 :=
  box27031_12_gram386_run0_eq

def box27031_12_gram386 : Tree 12 := .close 9 0xa0977094a97490749041a940a4979174a470
private theorem box27031_12_gram386_checked : box27031_12_gram386.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram385_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram386_run (by decide +kernel)

private def box27031_12_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram385_right.bind (run row27031Orientation.signs 12 0x429792a4a27342319270a340213090a4a974a47032707340))).map Grid.toRows)
private def box27031_12_gram387_run0 : Option (Grid 12) := box27031_12_gram387_run0Rows.map Grid.ofRows
private theorem box27031_12_gram387_run0_eq : (box27031_12_gram385_right.bind (run row27031Orientation.signs 12 0x429792a4a27342319270a340213090a4a974a47032707340)) = box27031_12_gram387_run0 := by decide +kernel

private theorem box27031_12_gram387_run : box27031_12_gram385_right.bind (run row27031Orientation.signs 12 0x429792a4a27342319270a340213090a4a974a47032707340) = box27031_12_gram387_run0 :=
  box27031_12_gram387_run0_eq

def box27031_12_gram387 : Tree 12 := .close 12 0x429792a4a27342319270a340213090a4a974a47032707340
private theorem box27031_12_gram387_checked : box27031_12_gram387.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram385_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram387_run (by decide +kernel)

def box27031_12_gram385 : Tree 12 := .split 0 0x0 4 7 (-140339654262072) box27031_12_gram386 box27031_12_gram387
private theorem box27031_12_gram385_checked : box27031_12_gram385.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram384_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram385_run box27031_12_gram385_left_eq box27031_12_gram385_right_eq box27031_12_gram386_checked box27031_12_gram387_checked

private def box27031_12_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram384_right.bind (run row27031Orientation.signs 2 0x4231a230))).map Grid.toRows)
private def box27031_12_gram388_run0 : Option (Grid 12) := box27031_12_gram388_run0Rows.map Grid.ofRows
private theorem box27031_12_gram388_run0_eq : (box27031_12_gram384_right.bind (run row27031Orientation.signs 2 0x4231a230)) = box27031_12_gram388_run0 := by decide +kernel

private theorem box27031_12_gram388_run : box27031_12_gram384_right.bind (run row27031Orientation.signs 2 0x4231a230) = box27031_12_gram388_run0 :=
  box27031_12_gram388_run0_eq

private def box27031_12_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram388_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram388_left : Option (Grid 12) := box27031_12_gram388_leftRows.map Grid.ofRows
private theorem box27031_12_gram388_left_eq : splitChild? row27031Orientation.signs box27031_12_gram388_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram388_left := by decide +kernel

private def box27031_12_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram388_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram388_right : Option (Grid 12) := box27031_12_gram388_rightRows.map Grid.ofRows
private theorem box27031_12_gram388_right_eq : splitChild? row27031Orientation.signs box27031_12_gram388_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram388_right := by decide +kernel

private def box27031_12_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram388_left.bind (run row27031Orientation.signs 15 0x42304297329793a492a492a39341a970a340a49790a4a9749174a4707340))).map Grid.toRows)
private def box27031_12_gram389_run0 : Option (Grid 12) := box27031_12_gram389_run0Rows.map Grid.ofRows
private theorem box27031_12_gram389_run0_eq : (box27031_12_gram388_left.bind (run row27031Orientation.signs 15 0x42304297329793a492a492a39341a970a340a49790a4a9749174a4707340)) = box27031_12_gram389_run0 := by decide +kernel

private theorem box27031_12_gram389_run : box27031_12_gram388_left.bind (run row27031Orientation.signs 15 0x42304297329793a492a492a39341a970a340a49790a4a9749174a4707340) = box27031_12_gram389_run0 :=
  box27031_12_gram389_run0_eq

def box27031_12_gram389 : Tree 12 := .close 15 0x42304297329793a492a492a39341a970a340a49790a4a9749174a4707340
private theorem box27031_12_gram389_checked : box27031_12_gram389.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram388_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram389_run (by decide +kernel)

private def box27031_12_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram388_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14050a45471a4707140))).map Grid.toRows)
private def box27031_12_gram390_run0 : Option (Grid 12) := box27031_12_gram390_run0Rows.map Grid.ofRows
private theorem box27031_12_gram390_run0_eq : (box27031_12_gram388_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14050a45471a4707140)) = box27031_12_gram390_run0 := by decide +kernel

private theorem box27031_12_gram390_run : box27031_12_gram388_right.bind (run row27031Orientation.signs 8 0xa051504154a0a14050a45471a4707140) = box27031_12_gram390_run0 :=
  box27031_12_gram390_run0_eq

def box27031_12_gram390 : Tree 12 := .close 8 0xa051504154a0a14050a45471a4707140
private theorem box27031_12_gram390_checked : box27031_12_gram390.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram388_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram390_run (by decide +kernel)

def box27031_12_gram388 : Tree 12 := .split 2 0x4231a230 4 7 (-140339654262072) box27031_12_gram389 box27031_12_gram390
private theorem box27031_12_gram388_checked : box27031_12_gram388.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram384_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram388_run box27031_12_gram388_left_eq box27031_12_gram388_right_eq box27031_12_gram389_checked box27031_12_gram390_checked

def box27031_12_gram384 : Tree 12 := .split 11 0x32102130321021309041917490723270734071407130 0 10 (48136886219876) box27031_12_gram385 box27031_12_gram388
private theorem box27031_12_gram384_checked : box27031_12_gram384.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram383_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram384_run box27031_12_gram384_left_eq box27031_12_gram384_right_eq box27031_12_gram385_checked box27031_12_gram388_checked

private def box27031_12_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram383_right.bind (run row27031Orientation.signs 4 0x9041917471407130))).map Grid.toRows)
private def box27031_12_gram391_run0 : Option (Grid 12) := box27031_12_gram391_run0Rows.map Grid.ofRows
private theorem box27031_12_gram391_run0_eq : (box27031_12_gram383_right.bind (run row27031Orientation.signs 4 0x9041917471407130)) = box27031_12_gram391_run0 := by decide +kernel

private theorem box27031_12_gram391_run : box27031_12_gram383_right.bind (run row27031Orientation.signs 4 0x9041917471407130) = box27031_12_gram391_run0 :=
  box27031_12_gram391_run0_eq

private def box27031_12_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram391_run0 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram391_left : Option (Grid 12) := box27031_12_gram391_leftRows.map Grid.ofRows
private theorem box27031_12_gram391_left_eq : splitChild? row27031Orientation.signs box27031_12_gram391_run0 0 0 0 10 (48136886219876) false = box27031_12_gram391_left := by decide +kernel

private def box27031_12_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram391_run0 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram391_right : Option (Grid 12) := box27031_12_gram391_rightRows.map Grid.ofRows
private theorem box27031_12_gram391_right_eq : splitChild? row27031Orientation.signs box27031_12_gram391_run0 0 0 0 10 (48136886219876) true = box27031_12_gram391_right := by decide +kernel

private def box27031_12_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram391_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram392_run0 : Option (Grid 12) := box27031_12_gram392_run0Rows.map Grid.ofRows
private theorem box27031_12_gram392_run0_eq : (box27031_12_gram391_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram392_run0 := by decide +kernel

private theorem box27031_12_gram392_run : box27031_12_gram391_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram392_run0 :=
  box27031_12_gram392_run0_eq

private def box27031_12_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram392_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram392_left : Option (Grid 12) := box27031_12_gram392_leftRows.map Grid.ofRows
private theorem box27031_12_gram392_left_eq : splitChild? row27031Orientation.signs box27031_12_gram392_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram392_left := by decide +kernel

private def box27031_12_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram392_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram392_right : Option (Grid 12) := box27031_12_gram392_rightRows.map Grid.ofRows
private theorem box27031_12_gram392_right_eq : splitChild? row27031Orientation.signs box27031_12_gram392_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram392_right := by decide +kernel

private def box27031_12_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram392_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_12_gram393_run0 : Option (Grid 12) := box27031_12_gram393_run0Rows.map Grid.ofRows
private theorem box27031_12_gram393_run0_eq : (box27031_12_gram392_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_12_gram393_run0 := by decide +kernel

private theorem box27031_12_gram393_run : box27031_12_gram392_left.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_12_gram393_run0 :=
  box27031_12_gram393_run0_eq

def box27031_12_gram393 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_12_gram393_checked : box27031_12_gram393.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram392_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram393_run (by decide +kernel)

private def box27031_12_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram392_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470))).map Grid.toRows)
private def box27031_12_gram394_run0 : Option (Grid 12) := box27031_12_gram394_run0Rows.map Grid.ofRows
private theorem box27031_12_gram394_run0_eq : (box27031_12_gram392_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470)) = box27031_12_gram394_run0 := by decide +kernel

private theorem box27031_12_gram394_run : box27031_12_gram392_right.bind (run row27031Orientation.signs 6 0x9074907292a790a4a974a470) = box27031_12_gram394_run0 :=
  box27031_12_gram394_run0_eq

def box27031_12_gram394 : Tree 12 := .close 6 0x9074907292a790a4a974a470
private theorem box27031_12_gram394_checked : box27031_12_gram394.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram392_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram394_run (by decide +kernel)

def box27031_12_gram392 : Tree 12 := .split 1 0xa270 4 7 (-140339654262072) box27031_12_gram393 box27031_12_gram394
private theorem box27031_12_gram392_checked : box27031_12_gram392.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram391_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram392_run box27031_12_gram392_left_eq box27031_12_gram392_right_eq box27031_12_gram393_checked box27031_12_gram394_checked

private def box27031_12_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram391_right.bind (run row27031Orientation.signs 6 0x907292a7a974a470a270a430))).map Grid.toRows)
private def box27031_12_gram395_run0 : Option (Grid 12) := box27031_12_gram395_run0Rows.map Grid.ofRows
private theorem box27031_12_gram395_run0_eq : (box27031_12_gram391_right.bind (run row27031Orientation.signs 6 0x907292a7a974a470a270a430)) = box27031_12_gram395_run0 := by decide +kernel

private theorem box27031_12_gram395_run : box27031_12_gram391_right.bind (run row27031Orientation.signs 6 0x907292a7a974a470a270a430) = box27031_12_gram395_run0 :=
  box27031_12_gram395_run0_eq

private def box27031_12_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram395_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram395_left : Option (Grid 12) := box27031_12_gram395_leftRows.map Grid.ofRows
private theorem box27031_12_gram395_left_eq : splitChild? row27031Orientation.signs box27031_12_gram395_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram395_left := by decide +kernel

private def box27031_12_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram395_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram395_right : Option (Grid 12) := box27031_12_gram395_rightRows.map Grid.ofRows
private theorem box27031_12_gram395_right_eq : splitChild? row27031Orientation.signs box27031_12_gram395_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram395_right := by decide +kernel

private def box27031_12_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram395_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_12_gram396_run0 : Option (Grid 12) := box27031_12_gram396_run0Rows.map Grid.ofRows
private theorem box27031_12_gram396_run0_eq : (box27031_12_gram395_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470)) = box27031_12_gram396_run0 := by decide +kernel

private theorem box27031_12_gram396_run : box27031_12_gram395_left.bind (run row27031Orientation.signs 6 0x907292a092a790a4a974a470) = box27031_12_gram396_run0 :=
  box27031_12_gram396_run0_eq

def box27031_12_gram396 : Tree 12 := .close 6 0x907292a092a790a4a974a470
private theorem box27031_12_gram396_checked : box27031_12_gram396.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram395_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram396_run (by decide +kernel)

private def box27031_12_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram395_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974))).map Grid.toRows)
private def box27031_12_gram397_run0 : Option (Grid 12) := box27031_12_gram397_run0Rows.map Grid.ofRows
private theorem box27031_12_gram397_run0_eq : (box27031_12_gram395_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974)) = box27031_12_gram397_run0 := by decide +kernel

private theorem box27031_12_gram397_run : box27031_12_gram395_right.bind (run row27031Orientation.signs 5 0x9074907292a790a4a974) = box27031_12_gram397_run0 :=
  box27031_12_gram397_run0_eq

def box27031_12_gram397 : Tree 12 := .close 5 0x9074907292a790a4a974
private theorem box27031_12_gram397_checked : box27031_12_gram397.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram395_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram397_run (by decide +kernel)

def box27031_12_gram395 : Tree 12 := .split 6 0x907292a7a974a470a270a430 4 7 (-140339654262072) box27031_12_gram396 box27031_12_gram397
private theorem box27031_12_gram395_checked : box27031_12_gram395.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram391_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram395_run box27031_12_gram395_left_eq box27031_12_gram395_right_eq box27031_12_gram396_checked box27031_12_gram397_checked

def box27031_12_gram391 : Tree 12 := .split 4 0x9041917471407130 0 10 (48136886219876) box27031_12_gram392 box27031_12_gram395
private theorem box27031_12_gram391_checked : box27031_12_gram391.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram383_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram391_run box27031_12_gram391_left_eq box27031_12_gram391_right_eq box27031_12_gram392_checked box27031_12_gram395_checked

def box27031_12_gram383 : Tree 12 := .split 0 0x0 0 7 (59394942950172) box27031_12_gram384 box27031_12_gram391
private theorem box27031_12_gram383_checked : box27031_12_gram383.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram371_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram383_run box27031_12_gram383_left_eq box27031_12_gram383_right_eq box27031_12_gram384_checked box27031_12_gram391_checked

def box27031_12_gram371 : Tree 12 := .split 4 0x42a773a0a270a430 4 7 (-163089952817595) box27031_12_gram372 box27031_12_gram383
private theorem box27031_12_gram371_checked : box27031_12_gram371.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram349_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram371_run box27031_12_gram371_left_eq box27031_12_gram371_right_eq box27031_12_gram372_checked box27031_12_gram383_checked

def box27031_12_gram349 : Tree 12 := .split 2 0x90727340 0 10 (24798028388193) box27031_12_gram350 box27031_12_gram371
private theorem box27031_12_gram349_checked : box27031_12_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram348_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram349_run box27031_12_gram349_left_eq box27031_12_gram349_right_eq box27031_12_gram350_checked box27031_12_gram371_checked

private theorem box27031_12_gram398_run : box27031_12_gram348_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram348_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram348_right

private def box27031_12_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram348_right 0 0 0 10 (24798028388193) false).map Grid.toRows)
private def box27031_12_gram398_left : Option (Grid 12) := box27031_12_gram398_leftRows.map Grid.ofRows
private theorem box27031_12_gram398_left_eq : splitChild? row27031Orientation.signs box27031_12_gram348_right 0 0 0 10 (24798028388193) false = box27031_12_gram398_left := by decide +kernel

private def box27031_12_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram348_right 0 0 0 10 (24798028388193) true).map Grid.toRows)
private def box27031_12_gram398_right : Option (Grid 12) := box27031_12_gram398_rightRows.map Grid.ofRows
private theorem box27031_12_gram398_right_eq : splitChild? row27031Orientation.signs box27031_12_gram348_right 0 0 0 10 (24798028388193) true = box27031_12_gram398_right := by decide +kernel

private def box27031_12_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram398_left.bind (run row27031Orientation.signs 2 0x73a0a430))).map Grid.toRows)
private def box27031_12_gram399_run0 : Option (Grid 12) := box27031_12_gram399_run0Rows.map Grid.ofRows
private theorem box27031_12_gram399_run0_eq : (box27031_12_gram398_left.bind (run row27031Orientation.signs 2 0x73a0a430)) = box27031_12_gram399_run0 := by decide +kernel

private theorem box27031_12_gram399_run : box27031_12_gram398_left.bind (run row27031Orientation.signs 2 0x73a0a430) = box27031_12_gram399_run0 :=
  box27031_12_gram399_run0_eq

private def box27031_12_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram399_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram399_left : Option (Grid 12) := box27031_12_gram399_leftRows.map Grid.ofRows
private theorem box27031_12_gram399_left_eq : splitChild? row27031Orientation.signs box27031_12_gram399_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram399_left := by decide +kernel

private def box27031_12_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram399_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram399_right : Option (Grid 12) := box27031_12_gram399_rightRows.map Grid.ofRows
private theorem box27031_12_gram399_right_eq : splitChild? row27031Orientation.signs box27031_12_gram399_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram399_right := by decide +kernel

private def box27031_12_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram399_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140))).map Grid.toRows)
private def box27031_12_gram400_run0 : Option (Grid 12) := box27031_12_gram400_run0Rows.map Grid.ofRows
private theorem box27031_12_gram400_run0_eq : (box27031_12_gram399_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140)) = box27031_12_gram400_run0 := by decide +kernel

private theorem box27031_12_gram400_run : box27031_12_gram399_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140) = box27031_12_gram400_run0 :=
  box27031_12_gram400_run0_eq

private def box27031_12_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram400_run0 0 0 0 7 (124436806171188) false).map Grid.toRows)
private def box27031_12_gram400_left : Option (Grid 12) := box27031_12_gram400_leftRows.map Grid.ofRows
private theorem box27031_12_gram400_left_eq : splitChild? row27031Orientation.signs box27031_12_gram400_run0 0 0 0 7 (124436806171188) false = box27031_12_gram400_left := by decide +kernel

private def box27031_12_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram400_run0 0 0 0 7 (124436806171188) true).map Grid.toRows)
private def box27031_12_gram400_right : Option (Grid 12) := box27031_12_gram400_rightRows.map Grid.ofRows
private theorem box27031_12_gram400_right_eq : splitChild? row27031Orientation.signs box27031_12_gram400_run0 0 0 0 7 (124436806171188) true = box27031_12_gram400_right := by decide +kernel

private theorem box27031_12_gram401_run : box27031_12_gram400_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram400_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram400_left

private def box27031_12_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram400_left 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram401_left : Option (Grid 12) := box27031_12_gram401_leftRows.map Grid.ofRows
private theorem box27031_12_gram401_left_eq : splitChild? row27031Orientation.signs box27031_12_gram400_left 0 0 0 10 (1459170556510) false = box27031_12_gram401_left := by decide +kernel

private def box27031_12_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram400_left 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram401_right : Option (Grid 12) := box27031_12_gram401_rightRows.map Grid.ofRows
private theorem box27031_12_gram401_right_eq : splitChild? row27031Orientation.signs box27031_12_gram400_left 0 0 0 10 (1459170556510) true = box27031_12_gram401_right := by decide +kernel

private def box27031_12_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram401_left.bind (run row27031Orientation.signs 2 0x90a7a270))).map Grid.toRows)
private def box27031_12_gram402_run0 : Option (Grid 12) := box27031_12_gram402_run0Rows.map Grid.ofRows
private theorem box27031_12_gram402_run0_eq : (box27031_12_gram401_left.bind (run row27031Orientation.signs 2 0x90a7a270)) = box27031_12_gram402_run0 := by decide +kernel

private theorem box27031_12_gram402_run : box27031_12_gram401_left.bind (run row27031Orientation.signs 2 0x90a7a270) = box27031_12_gram402_run0 :=
  box27031_12_gram402_run0_eq

private def box27031_12_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram402_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram402_left : Option (Grid 12) := box27031_12_gram402_leftRows.map Grid.ofRows
private theorem box27031_12_gram402_left_eq : splitChild? row27031Orientation.signs box27031_12_gram402_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram402_left := by decide +kernel

private def box27031_12_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram402_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram402_right : Option (Grid 12) := box27031_12_gram402_rightRows.map Grid.ofRows
private theorem box27031_12_gram402_right_eq : splitChild? row27031Orientation.signs box27031_12_gram402_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram402_right := by decide +kernel

private def box27031_12_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram402_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470))).map Grid.toRows)
private def box27031_12_gram403_run0 : Option (Grid 12) := box27031_12_gram403_run0Rows.map Grid.ofRows
private theorem box27031_12_gram403_run0_eq : (box27031_12_gram402_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470)) = box27031_12_gram403_run0 := by decide +kernel

private theorem box27031_12_gram403_run : box27031_12_gram402_left.bind (run row27031Orientation.signs 8 0x907292a0a970924090a4a97442a0a470) = box27031_12_gram403_run0 :=
  box27031_12_gram403_run0_eq

def box27031_12_gram403 : Tree 12 := .close 8 0x907292a0a970924090a4a97442a0a470
private theorem box27031_12_gram403_checked : box27031_12_gram403.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram402_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram403_run (by decide +kernel)

private def box27031_12_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram402_right.bind (run row27031Orientation.signs 9 0xa4204297a094907292a790a7a97442a0a470))).map Grid.toRows)
private def box27031_12_gram404_run0 : Option (Grid 12) := box27031_12_gram404_run0Rows.map Grid.ofRows
private theorem box27031_12_gram404_run0_eq : (box27031_12_gram402_right.bind (run row27031Orientation.signs 9 0xa4204297a094907292a790a7a97442a0a470)) = box27031_12_gram404_run0 := by decide +kernel

private theorem box27031_12_gram404_run : box27031_12_gram402_right.bind (run row27031Orientation.signs 9 0xa4204297a094907292a790a7a97442a0a470) = box27031_12_gram404_run0 :=
  box27031_12_gram404_run0_eq

def box27031_12_gram404 : Tree 12 := .close 9 0xa4204297a094907292a790a7a97442a0a470
private theorem box27031_12_gram404_checked : box27031_12_gram404.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram402_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram404_run (by decide +kernel)

def box27031_12_gram402 : Tree 12 := .split 2 0x90a7a270 4 7 (-185840251373118) box27031_12_gram403 box27031_12_gram404
private theorem box27031_12_gram402_checked : box27031_12_gram402.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram401_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram402_run box27031_12_gram402_left_eq box27031_12_gram402_right_eq box27031_12_gram403_checked box27031_12_gram404_checked

private def box27031_12_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram401_right.bind (run row27031Orientation.signs 4 0x90a742a0a270a430))).map Grid.toRows)
private def box27031_12_gram405_run0 : Option (Grid 12) := box27031_12_gram405_run0Rows.map Grid.ofRows
private theorem box27031_12_gram405_run0_eq : (box27031_12_gram401_right.bind (run row27031Orientation.signs 4 0x90a742a0a270a430)) = box27031_12_gram405_run0 := by decide +kernel

private theorem box27031_12_gram405_run : box27031_12_gram401_right.bind (run row27031Orientation.signs 4 0x90a742a0a270a430) = box27031_12_gram405_run0 :=
  box27031_12_gram405_run0_eq

private def box27031_12_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram405_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram405_left : Option (Grid 12) := box27031_12_gram405_leftRows.map Grid.ofRows
private theorem box27031_12_gram405_left_eq : splitChild? row27031Orientation.signs box27031_12_gram405_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram405_left := by decide +kernel

private def box27031_12_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram405_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram405_right : Option (Grid 12) := box27031_12_gram405_rightRows.map Grid.ofRows
private theorem box27031_12_gram405_right_eq : splitChild? row27031Orientation.signs box27031_12_gram405_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram405_right := by decide +kernel

private def box27031_12_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram405_left.bind (run row27031Orientation.signs 4 0x429792a4a974a470))).map Grid.toRows)
private def box27031_12_gram406_run0 : Option (Grid 12) := box27031_12_gram406_run0Rows.map Grid.ofRows
private theorem box27031_12_gram406_run0_eq : (box27031_12_gram405_left.bind (run row27031Orientation.signs 4 0x429792a4a974a470)) = box27031_12_gram406_run0 := by decide +kernel

private theorem box27031_12_gram406_run : box27031_12_gram405_left.bind (run row27031Orientation.signs 4 0x429792a4a974a470) = box27031_12_gram406_run0 :=
  box27031_12_gram406_run0_eq

def box27031_12_gram406 : Tree 12 := .close 4 0x429792a4a974a470
private theorem box27031_12_gram406_checked : box27031_12_gram406.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram405_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram406_run (by decide +kernel)

private def box27031_12_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram405_right.bind (run row27031Orientation.signs 4 0x9072924090a4a974))).map Grid.toRows)
private def box27031_12_gram407_run0 : Option (Grid 12) := box27031_12_gram407_run0Rows.map Grid.ofRows
private theorem box27031_12_gram407_run0_eq : (box27031_12_gram405_right.bind (run row27031Orientation.signs 4 0x9072924090a4a974)) = box27031_12_gram407_run0 := by decide +kernel

private theorem box27031_12_gram407_run : box27031_12_gram405_right.bind (run row27031Orientation.signs 4 0x9072924090a4a974) = box27031_12_gram407_run0 :=
  box27031_12_gram407_run0_eq

def box27031_12_gram407 : Tree 12 := .close 4 0x9072924090a4a974
private theorem box27031_12_gram407_checked : box27031_12_gram407.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram405_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram407_run (by decide +kernel)

def box27031_12_gram405 : Tree 12 := .split 4 0x90a742a0a270a430 4 7 (-185840251373118) box27031_12_gram406 box27031_12_gram407
private theorem box27031_12_gram405_checked : box27031_12_gram405.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram401_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram405_run box27031_12_gram405_left_eq box27031_12_gram405_right_eq box27031_12_gram406_checked box27031_12_gram407_checked

def box27031_12_gram401 : Tree 12 := .split 0 0x0 0 10 (1459170556510) box27031_12_gram402 box27031_12_gram405
private theorem box27031_12_gram401_checked : box27031_12_gram401.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram400_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram401_run box27031_12_gram401_left_eq box27031_12_gram401_right_eq box27031_12_gram402_checked box27031_12_gram405_checked

private def box27031_12_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram400_right.bind (run row27031Orientation.signs 14 0x907292a790a4a974a273a4703270a340734070a2907173a0a4707140))).map Grid.toRows)
private def box27031_12_gram408_run0 : Option (Grid 12) := box27031_12_gram408_run0Rows.map Grid.ofRows
private theorem box27031_12_gram408_run0_eq : (box27031_12_gram400_right.bind (run row27031Orientation.signs 14 0x907292a790a4a974a273a4703270a340734070a2907173a0a4707140)) = box27031_12_gram408_run0 := by decide +kernel

private theorem box27031_12_gram408_run : box27031_12_gram400_right.bind (run row27031Orientation.signs 14 0x907292a790a4a974a273a4703270a340734070a2907173a0a4707140) = box27031_12_gram408_run0 :=
  box27031_12_gram408_run0_eq

private def box27031_12_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram408_run0 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram408_left : Option (Grid 12) := box27031_12_gram408_leftRows.map Grid.ofRows
private theorem box27031_12_gram408_left_eq : splitChild? row27031Orientation.signs box27031_12_gram408_run0 0 0 0 10 (1459170556510) false = box27031_12_gram408_left := by decide +kernel

private def box27031_12_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram408_run0 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram408_right : Option (Grid 12) := box27031_12_gram408_rightRows.map Grid.ofRows
private theorem box27031_12_gram408_right_eq : splitChild? row27031Orientation.signs box27031_12_gram408_run0 0 0 0 10 (1459170556510) true = box27031_12_gram408_right := by decide +kernel

private def box27031_12_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram408_left.bind (run row27031Orientation.signs 5 0xa094907292a0a970a270))).map Grid.toRows)
private def box27031_12_gram409_run0 : Option (Grid 12) := box27031_12_gram409_run0Rows.map Grid.ofRows
private theorem box27031_12_gram409_run0_eq : (box27031_12_gram408_left.bind (run row27031Orientation.signs 5 0xa094907292a0a970a270)) = box27031_12_gram409_run0 := by decide +kernel

private theorem box27031_12_gram409_run : box27031_12_gram408_left.bind (run row27031Orientation.signs 5 0xa094907292a0a970a270) = box27031_12_gram409_run0 :=
  box27031_12_gram409_run0_eq

def box27031_12_gram409 : Tree 12 := .close 5 0xa094907292a0a970a270
private theorem box27031_12_gram409_checked : box27031_12_gram409.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram408_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram409_run (by decide +kernel)

private def box27031_12_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram408_right.bind (run row27031Orientation.signs 7 0x209792a490a4a97442a0a470a430))).map Grid.toRows)
private def box27031_12_gram410_run0 : Option (Grid 12) := box27031_12_gram410_run0Rows.map Grid.ofRows
private theorem box27031_12_gram410_run0_eq : (box27031_12_gram408_right.bind (run row27031Orientation.signs 7 0x209792a490a4a97442a0a470a430)) = box27031_12_gram410_run0 := by decide +kernel

private theorem box27031_12_gram410_run : box27031_12_gram408_right.bind (run row27031Orientation.signs 7 0x209792a490a4a97442a0a470a430) = box27031_12_gram410_run0 :=
  box27031_12_gram410_run0_eq

def box27031_12_gram410 : Tree 12 := .close 7 0x209792a490a4a97442a0a470a430
private theorem box27031_12_gram410_checked : box27031_12_gram410.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram408_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram410_run (by decide +kernel)

def box27031_12_gram408 : Tree 12 := .split 14 0x907292a790a4a974a273a4703270a340734070a2907173a0a4707140 0 10 (1459170556510) box27031_12_gram409 box27031_12_gram410
private theorem box27031_12_gram408_checked : box27031_12_gram408.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram400_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram408_run box27031_12_gram408_left_eq box27031_12_gram408_right_eq box27031_12_gram409_checked box27031_12_gram410_checked

def box27031_12_gram400 : Tree 12 := .split 5 0x917442a7a49771947140 0 7 (124436806171188) box27031_12_gram401 box27031_12_gram408
private theorem box27031_12_gram400_checked : box27031_12_gram400.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram399_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram400_run box27031_12_gram400_left_eq box27031_12_gram400_right_eq box27031_12_gram401_checked box27031_12_gram408_checked

private theorem box27031_12_gram411_run : box27031_12_gram399_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram399_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram399_right

private def box27031_12_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram399_right 0 0 0 7 (124436806171188) false).map Grid.toRows)
private def box27031_12_gram411_left : Option (Grid 12) := box27031_12_gram411_leftRows.map Grid.ofRows
private theorem box27031_12_gram411_left_eq : splitChild? row27031Orientation.signs box27031_12_gram399_right 0 0 0 7 (124436806171188) false = box27031_12_gram411_left := by decide +kernel

private def box27031_12_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram399_right 0 0 0 7 (124436806171188) true).map Grid.toRows)
private def box27031_12_gram411_right : Option (Grid 12) := box27031_12_gram411_rightRows.map Grid.ofRows
private theorem box27031_12_gram411_right_eq : splitChild? row27031Orientation.signs box27031_12_gram399_right 0 0 0 7 (124436806171188) true = box27031_12_gram411_right := by decide +kernel

private def box27031_12_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram411_left.bind (run row27031Orientation.signs 3 0x917471307340))).map Grid.toRows)
private def box27031_12_gram412_run0 : Option (Grid 12) := box27031_12_gram412_run0Rows.map Grid.ofRows
private theorem box27031_12_gram412_run0_eq : (box27031_12_gram411_left.bind (run row27031Orientation.signs 3 0x917471307340)) = box27031_12_gram412_run0 := by decide +kernel

private theorem box27031_12_gram412_run : box27031_12_gram411_left.bind (run row27031Orientation.signs 3 0x917471307340) = box27031_12_gram412_run0 :=
  box27031_12_gram412_run0_eq

private def box27031_12_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram412_run0 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram412_left : Option (Grid 12) := box27031_12_gram412_leftRows.map Grid.ofRows
private theorem box27031_12_gram412_left_eq : splitChild? row27031Orientation.signs box27031_12_gram412_run0 0 0 0 10 (1459170556510) false = box27031_12_gram412_left := by decide +kernel

private def box27031_12_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram412_run0 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram412_right : Option (Grid 12) := box27031_12_gram412_rightRows.map Grid.ofRows
private theorem box27031_12_gram412_right_eq : splitChild? row27031Orientation.signs box27031_12_gram412_run0 0 0 0 10 (1459170556510) true = box27031_12_gram412_right := by decide +kernel

private def box27031_12_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram412_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram413_run0 : Option (Grid 12) := box27031_12_gram413_run0Rows.map Grid.ofRows
private theorem box27031_12_gram413_run0_eq : (box27031_12_gram412_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram413_run0 := by decide +kernel

private theorem box27031_12_gram413_run : box27031_12_gram412_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram413_run0 :=
  box27031_12_gram413_run0_eq

private def box27031_12_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram413_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram413_left : Option (Grid 12) := box27031_12_gram413_leftRows.map Grid.ofRows
private theorem box27031_12_gram413_left_eq : splitChild? row27031Orientation.signs box27031_12_gram413_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram413_left := by decide +kernel

private def box27031_12_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram413_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram413_right : Option (Grid 12) := box27031_12_gram413_rightRows.map Grid.ofRows
private theorem box27031_12_gram413_right_eq : splitChild? row27031Orientation.signs box27031_12_gram413_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram413_right := by decide +kernel

private def box27031_12_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram413_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140))).map Grid.toRows)
private def box27031_12_gram414_run0 : Option (Grid 12) := box27031_12_gram414_run0Rows.map Grid.ofRows
private theorem box27031_12_gram414_run0_eq : (box27031_12_gram413_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140)) = box27031_12_gram414_run0 := by decide +kernel

private theorem box27031_12_gram414_run : box27031_12_gram413_left.bind (run row27031Orientation.signs 9 0x90749072924090a4a974907142a0a4707140) = box27031_12_gram414_run0 :=
  box27031_12_gram414_run0_eq

def box27031_12_gram414 : Tree 12 := .close 9 0x90749072924090a4a974907142a0a4707140
private theorem box27031_12_gram414_checked : box27031_12_gram414.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram413_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram414_run (by decide +kernel)

private def box27031_12_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram413_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140))).map Grid.toRows)
private def box27031_12_gram415_run0 : Option (Grid 12) := box27031_12_gram415_run0Rows.map Grid.ofRows
private theorem box27031_12_gram415_run0_eq : (box27031_12_gram413_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140)) = box27031_12_gram415_run0 := by decide +kernel

private theorem box27031_12_gram415_run : box27031_12_gram413_right.bind (run row27031Orientation.signs 9 0x9074907292a0a97090a4a9749071a4707140) = box27031_12_gram415_run0 :=
  box27031_12_gram415_run0_eq

def box27031_12_gram415 : Tree 12 := .close 9 0x9074907292a0a97090a4a9749071a4707140
private theorem box27031_12_gram415_checked : box27031_12_gram415.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram413_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram415_run (by decide +kernel)

def box27031_12_gram413 : Tree 12 := .split 1 0xa270 4 7 (-140339654262072) box27031_12_gram414 box27031_12_gram415
private theorem box27031_12_gram413_checked : box27031_12_gram413.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram412_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram413_run box27031_12_gram413_left_eq box27031_12_gram413_right_eq box27031_12_gram414_checked box27031_12_gram415_checked

private def box27031_12_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram412_right.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_12_gram416_run0 : Option (Grid 12) := box27031_12_gram416_run0Rows.map Grid.ofRows
private theorem box27031_12_gram416_run0_eq : (box27031_12_gram412_right.bind (run row27031Orientation.signs 1 0xa270)) = box27031_12_gram416_run0 := by decide +kernel

private theorem box27031_12_gram416_run : box27031_12_gram412_right.bind (run row27031Orientation.signs 1 0xa270) = box27031_12_gram416_run0 :=
  box27031_12_gram416_run0_eq

private def box27031_12_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram416_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram416_left : Option (Grid 12) := box27031_12_gram416_leftRows.map Grid.ofRows
private theorem box27031_12_gram416_left_eq : splitChild? row27031Orientation.signs box27031_12_gram416_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram416_left := by decide +kernel

private def box27031_12_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram416_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram416_right : Option (Grid 12) := box27031_12_gram416_rightRows.map Grid.ofRows
private theorem box27031_12_gram416_right_eq : splitChild? row27031Orientation.signs box27031_12_gram416_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram416_right := by decide +kernel

private def box27031_12_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram416_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_12_gram417_run0 : Option (Grid 12) := box27031_12_gram417_run0Rows.map Grid.ofRows
private theorem box27031_12_gram417_run0_eq : (box27031_12_gram416_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_12_gram417_run0 := by decide +kernel

private theorem box27031_12_gram417_run : box27031_12_gram416_left.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_12_gram417_run0 :=
  box27031_12_gram417_run0_eq

def box27031_12_gram417 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_12_gram417_checked : box27031_12_gram417.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram416_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram417_run (by decide +kernel)

private def box27031_12_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram416_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140))).map Grid.toRows)
private def box27031_12_gram418_run0 : Option (Grid 12) := box27031_12_gram418_run0Rows.map Grid.ofRows
private theorem box27031_12_gram418_run0_eq : (box27031_12_gram416_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140)) = box27031_12_gram418_run0 := by decide +kernel

private theorem box27031_12_gram418_run : box27031_12_gram416_right.bind (run row27031Orientation.signs 8 0x9074907292a790a4a9749071a4707140) = box27031_12_gram418_run0 :=
  box27031_12_gram418_run0_eq

def box27031_12_gram418 : Tree 12 := .close 8 0x9074907292a790a4a9749071a4707140
private theorem box27031_12_gram418_checked : box27031_12_gram418.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram416_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram418_run (by decide +kernel)

def box27031_12_gram416 : Tree 12 := .split 1 0xa270 4 7 (-140339654262072) box27031_12_gram417 box27031_12_gram418
private theorem box27031_12_gram416_checked : box27031_12_gram416.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram412_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram416_run box27031_12_gram416_left_eq box27031_12_gram416_right_eq box27031_12_gram417_checked box27031_12_gram418_checked

def box27031_12_gram412 : Tree 12 := .split 3 0x917471307340 0 10 (1459170556510) box27031_12_gram413 box27031_12_gram416
private theorem box27031_12_gram412_checked : box27031_12_gram412.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram411_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram412_run box27031_12_gram412_left_eq box27031_12_gram412_right_eq box27031_12_gram413_checked box27031_12_gram416_checked

private def box27031_12_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram411_right.bind (run row27031Orientation.signs 2 0x427070a2))).map Grid.toRows)
private def box27031_12_gram419_run0 : Option (Grid 12) := box27031_12_gram419_run0Rows.map Grid.ofRows
private theorem box27031_12_gram419_run0_eq : (box27031_12_gram411_right.bind (run row27031Orientation.signs 2 0x427070a2)) = box27031_12_gram419_run0 := by decide +kernel

private theorem box27031_12_gram419_run : box27031_12_gram411_right.bind (run row27031Orientation.signs 2 0x427070a2) = box27031_12_gram419_run0 :=
  box27031_12_gram419_run0_eq

private def box27031_12_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram419_run0 0 0 0 10 (1459170556510) false).map Grid.toRows)
private def box27031_12_gram419_left : Option (Grid 12) := box27031_12_gram419_leftRows.map Grid.ofRows
private theorem box27031_12_gram419_left_eq : splitChild? row27031Orientation.signs box27031_12_gram419_run0 0 0 0 10 (1459170556510) false = box27031_12_gram419_left := by decide +kernel

private def box27031_12_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram419_run0 0 0 0 10 (1459170556510) true).map Grid.toRows)
private def box27031_12_gram419_right : Option (Grid 12) := box27031_12_gram419_rightRows.map Grid.ofRows
private theorem box27031_12_gram419_right_eq : splitChild? row27031Orientation.signs box27031_12_gram419_run0 0 0 0 10 (1459170556510) true = box27031_12_gram419_right := by decide +kernel

private def box27031_12_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram419_left.bind (run row27031Orientation.signs 5 0x9072a27090a770a2a270))).map Grid.toRows)
private def box27031_12_gram420_run0 : Option (Grid 12) := box27031_12_gram420_run0Rows.map Grid.ofRows
private theorem box27031_12_gram420_run0_eq : (box27031_12_gram419_left.bind (run row27031Orientation.signs 5 0x9072a27090a770a2a270)) = box27031_12_gram420_run0 := by decide +kernel

private theorem box27031_12_gram420_run : box27031_12_gram419_left.bind (run row27031Orientation.signs 5 0x9072a27090a770a2a270) = box27031_12_gram420_run0 :=
  box27031_12_gram420_run0_eq

private def box27031_12_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram420_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram420_left : Option (Grid 12) := box27031_12_gram420_leftRows.map Grid.ofRows
private theorem box27031_12_gram420_left_eq : splitChild? row27031Orientation.signs box27031_12_gram420_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram420_left := by decide +kernel

private def box27031_12_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram420_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram420_right : Option (Grid 12) := box27031_12_gram420_rightRows.map Grid.ofRows
private theorem box27031_12_gram420_right_eq : splitChild? row27031Orientation.signs box27031_12_gram420_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram420_right := by decide +kernel

private def box27031_12_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram420_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470))).map Grid.toRows)
private def box27031_12_gram421_run0 : Option (Grid 12) := box27031_12_gram421_run0Rows.map Grid.ofRows
private theorem box27031_12_gram421_run0_eq : (box27031_12_gram420_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470)) = box27031_12_gram421_run0 := by decide +kernel

private theorem box27031_12_gram421_run : box27031_12_gram420_left.bind (run row27031Orientation.signs 7 0x9074907292a092a790a4a974a470) = box27031_12_gram421_run0 :=
  box27031_12_gram421_run0_eq

def box27031_12_gram421 : Tree 12 := .close 7 0x9074907292a092a790a4a974a470
private theorem box27031_12_gram421_checked : box27031_12_gram421.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram420_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram421_run (by decide +kernel)

private def box27031_12_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram420_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470))).map Grid.toRows)
private def box27031_12_gram422_run0 : Option (Grid 12) := box27031_12_gram422_run0Rows.map Grid.ofRows
private theorem box27031_12_gram422_run0_eq : (box27031_12_gram420_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470)) = box27031_12_gram422_run0 := by decide +kernel

private theorem box27031_12_gram422_run : box27031_12_gram420_right.bind (run row27031Orientation.signs 6 0x7420429792a7a97442a0a470) = box27031_12_gram422_run0 :=
  box27031_12_gram422_run0_eq

def box27031_12_gram422 : Tree 12 := .close 6 0x7420429792a7a97442a0a470
private theorem box27031_12_gram422_checked : box27031_12_gram422.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram420_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram422_run (by decide +kernel)

def box27031_12_gram420 : Tree 12 := .split 5 0x9072a27090a770a2a270 4 7 (-140339654262072) box27031_12_gram421 box27031_12_gram422
private theorem box27031_12_gram420_checked : box27031_12_gram420.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram419_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram420_run box27031_12_gram420_left_eq box27031_12_gram420_right_eq box27031_12_gram421_checked box27031_12_gram422_checked

private def box27031_12_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram419_right.bind (run row27031Orientation.signs 13 0x9074907292a090a49072a27092a790a7a97470a2a470a270a430))).map Grid.toRows)
private def box27031_12_gram423_run0 : Option (Grid 12) := box27031_12_gram423_run0Rows.map Grid.ofRows
private theorem box27031_12_gram423_run0_eq : (box27031_12_gram419_right.bind (run row27031Orientation.signs 13 0x9074907292a090a49072a27092a790a7a97470a2a470a270a430)) = box27031_12_gram423_run0 := by decide +kernel

private theorem box27031_12_gram423_run : box27031_12_gram419_right.bind (run row27031Orientation.signs 13 0x9074907292a090a49072a27092a790a7a97470a2a470a270a430) = box27031_12_gram423_run0 :=
  box27031_12_gram423_run0_eq

def box27031_12_gram423 : Tree 12 := .close 13 0x9074907292a090a49072a27092a790a7a97470a2a470a270a430
private theorem box27031_12_gram423_checked : box27031_12_gram423.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram419_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram423_run (by decide +kernel)

def box27031_12_gram419 : Tree 12 := .split 2 0x427070a2 0 10 (1459170556510) box27031_12_gram420 box27031_12_gram423
private theorem box27031_12_gram419_checked : box27031_12_gram419.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram411_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram419_run box27031_12_gram419_left_eq box27031_12_gram419_right_eq box27031_12_gram420_checked box27031_12_gram423_checked

def box27031_12_gram411 : Tree 12 := .split 0 0x0 0 7 (124436806171188) box27031_12_gram412 box27031_12_gram419
private theorem box27031_12_gram411_checked : box27031_12_gram411.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram399_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram411_run box27031_12_gram411_left_eq box27031_12_gram411_right_eq box27031_12_gram412_checked box27031_12_gram419_checked

def box27031_12_gram399 : Tree 12 := .split 2 0x73a0a430 4 7 (-163089952817595) box27031_12_gram400 box27031_12_gram411
private theorem box27031_12_gram399_checked : box27031_12_gram399.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram398_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram399_run box27031_12_gram399_left_eq box27031_12_gram399_right_eq box27031_12_gram400_checked box27031_12_gram411_checked

private def box27031_12_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram398_right.bind (run row27031Orientation.signs 10 0xa4703270734042a790a770a273a032a0a430a230))).map Grid.toRows)
private def box27031_12_gram424_run0 : Option (Grid 12) := box27031_12_gram424_run0Rows.map Grid.ofRows
private theorem box27031_12_gram424_run0_eq : (box27031_12_gram398_right.bind (run row27031Orientation.signs 10 0xa4703270734042a790a770a273a032a0a430a230)) = box27031_12_gram424_run0 := by decide +kernel

private theorem box27031_12_gram424_run : box27031_12_gram398_right.bind (run row27031Orientation.signs 10 0xa4703270734042a790a770a273a032a0a430a230) = box27031_12_gram424_run0 :=
  box27031_12_gram424_run0_eq

private def box27031_12_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram424_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram424_left : Option (Grid 12) := box27031_12_gram424_leftRows.map Grid.ofRows
private theorem box27031_12_gram424_left_eq : splitChild? row27031Orientation.signs box27031_12_gram424_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram424_left := by decide +kernel

private def box27031_12_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram424_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram424_right : Option (Grid 12) := box27031_12_gram424_rightRows.map Grid.ofRows
private theorem box27031_12_gram424_right_eq : splitChild? row27031Orientation.signs box27031_12_gram424_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram424_right := by decide +kernel

private def box27031_12_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram424_left.bind (run row27031Orientation.signs 16 0xa420429792a492a3a273423193a073a0a340213090a4a974a043a47032707340))).map Grid.toRows)
private def box27031_12_gram425_run0 : Option (Grid 12) := box27031_12_gram425_run0Rows.map Grid.ofRows
private theorem box27031_12_gram425_run0_eq : (box27031_12_gram424_left.bind (run row27031Orientation.signs 16 0xa420429792a492a3a273423193a073a0a340213090a4a974a043a47032707340)) = box27031_12_gram425_run0 := by decide +kernel

private theorem box27031_12_gram425_run : box27031_12_gram424_left.bind (run row27031Orientation.signs 16 0xa420429792a492a3a273423193a073a0a340213090a4a974a043a47032707340) = box27031_12_gram425_run0 :=
  box27031_12_gram425_run0_eq

def box27031_12_gram425 : Tree 12 := .close 16 0xa420429792a492a3a273423193a073a0a340213090a4a974a043a47032707340
private theorem box27031_12_gram425_checked : box27031_12_gram425.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram424_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram425_run (by decide +kernel)

private theorem box27031_12_gram426_run : box27031_12_gram424_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram424_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram424_right

private def box27031_12_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram424_right 0 0 0 10 (48136886219876) false).map Grid.toRows)
private def box27031_12_gram426_left : Option (Grid 12) := box27031_12_gram426_leftRows.map Grid.ofRows
private theorem box27031_12_gram426_left_eq : splitChild? row27031Orientation.signs box27031_12_gram424_right 0 0 0 10 (48136886219876) false = box27031_12_gram426_left := by decide +kernel

private def box27031_12_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram424_right 0 0 0 10 (48136886219876) true).map Grid.toRows)
private def box27031_12_gram426_right : Option (Grid 12) := box27031_12_gram426_rightRows.map Grid.ofRows
private theorem box27031_12_gram426_right_eq : splitChild? row27031Orientation.signs box27031_12_gram424_right 0 0 0 10 (48136886219876) true = box27031_12_gram426_right := by decide +kernel

private def box27031_12_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram426_left.bind (run row27031Orientation.signs 6 0x713090a7a97470a232a0a270))).map Grid.toRows)
private def box27031_12_gram427_run0 : Option (Grid 12) := box27031_12_gram427_run0Rows.map Grid.ofRows
private theorem box27031_12_gram427_run0_eq : (box27031_12_gram426_left.bind (run row27031Orientation.signs 6 0x713090a7a97470a232a0a270)) = box27031_12_gram427_run0 := by decide +kernel

private theorem box27031_12_gram427_run : box27031_12_gram426_left.bind (run row27031Orientation.signs 6 0x713090a7a97470a232a0a270) = box27031_12_gram427_run0 :=
  box27031_12_gram427_run0_eq

private def box27031_12_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram427_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram427_left : Option (Grid 12) := box27031_12_gram427_leftRows.map Grid.ofRows
private theorem box27031_12_gram427_left_eq : splitChild? row27031Orientation.signs box27031_12_gram427_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram427_left := by decide +kernel

private def box27031_12_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram427_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram427_right : Option (Grid 12) := box27031_12_gram427_rightRows.map Grid.ofRows
private theorem box27031_12_gram427_right_eq : splitChild? row27031Orientation.signs box27031_12_gram427_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram427_right := by decide +kernel

private def box27031_12_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram427_left.bind (run row27031Orientation.signs 11 0x9072923193a0213090a4a9749174a470327073407140))).map Grid.toRows)
private def box27031_12_gram428_run0 : Option (Grid 12) := box27031_12_gram428_run0Rows.map Grid.ofRows
private theorem box27031_12_gram428_run0_eq : (box27031_12_gram427_left.bind (run row27031Orientation.signs 11 0x9072923193a0213090a4a9749174a470327073407140)) = box27031_12_gram428_run0 := by decide +kernel

private theorem box27031_12_gram428_run : box27031_12_gram427_left.bind (run row27031Orientation.signs 11 0x9072923193a0213090a4a9749174a470327073407140) = box27031_12_gram428_run0 :=
  box27031_12_gram428_run0_eq

def box27031_12_gram428 : Tree 12 := .close 11 0x9072923193a0213090a4a9749174a470327073407140
private theorem box27031_12_gram428_checked : box27031_12_gram428.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram427_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram428_run (by decide +kernel)

private def box27031_12_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram427_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974))).map Grid.toRows)
private def box27031_12_gram429_run0 : Option (Grid 12) := box27031_12_gram429_run0Rows.map Grid.ofRows
private theorem box27031_12_gram429_run0_eq : (box27031_12_gram427_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974)) = box27031_12_gram429_run0 := by decide +kernel

private theorem box27031_12_gram429_run : box27031_12_gram427_right.bind (run row27031Orientation.signs 6 0x70949074907292a790a4a974) = box27031_12_gram429_run0 :=
  box27031_12_gram429_run0_eq

def box27031_12_gram429 : Tree 12 := .close 6 0x70949074907292a790a4a974
private theorem box27031_12_gram429_checked : box27031_12_gram429.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram427_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram429_run (by decide +kernel)

def box27031_12_gram427 : Tree 12 := .split 6 0x713090a7a97470a232a0a270 4 7 (-140339654262072) box27031_12_gram428 box27031_12_gram429
private theorem box27031_12_gram427_checked : box27031_12_gram427.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram426_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram427_run box27031_12_gram427_left_eq box27031_12_gram427_right_eq box27031_12_gram428_checked box27031_12_gram429_checked

private def box27031_12_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram426_right.bind (run row27031Orientation.signs 13 0x7094907292a790a4a974a27370a273a032a0a470a270a340a430))).map Grid.toRows)
private def box27031_12_gram430_run0 : Option (Grid 12) := box27031_12_gram430_run0Rows.map Grid.ofRows
private theorem box27031_12_gram430_run0_eq : (box27031_12_gram426_right.bind (run row27031Orientation.signs 13 0x7094907292a790a4a974a27370a273a032a0a470a270a340a430)) = box27031_12_gram430_run0 := by decide +kernel

private theorem box27031_12_gram430_run : box27031_12_gram426_right.bind (run row27031Orientation.signs 13 0x7094907292a790a4a974a27370a273a032a0a470a270a340a430) = box27031_12_gram430_run0 :=
  box27031_12_gram430_run0_eq

def box27031_12_gram430 : Tree 12 := .close 13 0x7094907292a790a4a974a27370a273a032a0a470a270a340a430
private theorem box27031_12_gram430_checked : box27031_12_gram430.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram426_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram430_run (by decide +kernel)

def box27031_12_gram426 : Tree 12 := .split 0 0x0 0 10 (48136886219876) box27031_12_gram427 box27031_12_gram430
private theorem box27031_12_gram426_checked : box27031_12_gram426.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram424_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram426_run box27031_12_gram426_left_eq box27031_12_gram426_right_eq box27031_12_gram427_checked box27031_12_gram430_checked

def box27031_12_gram424 : Tree 12 := .split 10 0xa4703270734042a790a770a273a032a0a430a230 4 7 (-163089952817595) box27031_12_gram425 box27031_12_gram426
private theorem box27031_12_gram424_checked : box27031_12_gram424.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram398_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram424_run box27031_12_gram424_left_eq box27031_12_gram424_right_eq box27031_12_gram425_checked box27031_12_gram426_checked

def box27031_12_gram398 : Tree 12 := .split 0 0x0 0 10 (24798028388193) box27031_12_gram399 box27031_12_gram424
private theorem box27031_12_gram398_checked : box27031_12_gram398.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram348_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram398_run box27031_12_gram398_left_eq box27031_12_gram398_right_eq box27031_12_gram399_checked box27031_12_gram424_checked

def box27031_12_gram348 : Tree 12 := .split 1 0xa497 0 7 (92201724415886) box27031_12_gram349 box27031_12_gram398
theorem box27031_12_gram348_checked : box27031_12_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram347_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram348_run box27031_12_gram348_left_eq box27031_12_gram348_right_eq box27031_12_gram349_checked box27031_12_gram398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
