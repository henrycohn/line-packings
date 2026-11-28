module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_6_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram344_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_6_gram345_run0 : Option (Grid 12) := box27034_6_gram345_run0Rows.map Grid.ofRows
private theorem box27034_6_gram345_run0_eq : (box27034_6_gram344_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_6_gram345_run0 := by decide +kernel

private theorem box27034_6_gram345_run : box27034_6_gram344_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_6_gram345_run0 :=
  box27034_6_gram345_run0_eq

private def box27034_6_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram345_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box27034_6_gram345_left : Option (Grid 12) := box27034_6_gram345_leftRows.map Grid.ofRows
private theorem box27034_6_gram345_left_eq : splitChild? row27034Orientation.signs box27034_6_gram345_run0 0 0 4 6 (-113219021286511) false = box27034_6_gram345_left := by decide +kernel

private def box27034_6_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram345_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box27034_6_gram345_right : Option (Grid 12) := box27034_6_gram345_rightRows.map Grid.ofRows
private theorem box27034_6_gram345_right_eq : splitChild? row27034Orientation.signs box27034_6_gram345_run0 0 0 4 6 (-113219021286511) true = box27034_6_gram345_right := by decide +kernel

private def box27034_6_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram345_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_6_gram346_run0 : Option (Grid 12) := box27034_6_gram346_run0Rows.map Grid.ofRows
private theorem box27034_6_gram346_run0_eq : (box27034_6_gram345_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_6_gram346_run0 := by decide +kernel

private theorem box27034_6_gram346_run : box27034_6_gram345_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_6_gram346_run0 :=
  box27034_6_gram346_run0_eq

private def box27034_6_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram346_run0 0 0 0 11 (159072697795018) false).map Grid.toRows)
private def box27034_6_gram346_left : Option (Grid 12) := box27034_6_gram346_leftRows.map Grid.ofRows
private theorem box27034_6_gram346_left_eq : splitChild? row27034Orientation.signs box27034_6_gram346_run0 0 0 0 11 (159072697795018) false = box27034_6_gram346_left := by decide +kernel

private def box27034_6_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram346_run0 0 0 0 11 (159072697795018) true).map Grid.toRows)
private def box27034_6_gram346_right : Option (Grid 12) := box27034_6_gram346_rightRows.map Grid.ofRows
private theorem box27034_6_gram346_right_eq : splitChild? row27034Orientation.signs box27034_6_gram346_run0 0 0 0 11 (159072697795018) true = box27034_6_gram346_right := by decide +kernel

private theorem box27034_6_gram347_run : box27034_6_gram346_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram346_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram346_left

private def box27034_6_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram346_left 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram347_left : Option (Grid 12) := box27034_6_gram347_leftRows.map Grid.ofRows
private theorem box27034_6_gram347_left_eq : splitChild? row27034Orientation.signs box27034_6_gram346_left 0 0 0 6 (66641564686244) false = box27034_6_gram347_left := by decide +kernel

private def box27034_6_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram346_left 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram347_right : Option (Grid 12) := box27034_6_gram347_rightRows.map Grid.ofRows
private theorem box27034_6_gram347_right_eq : splitChild? row27034Orientation.signs box27034_6_gram346_left 0 0 0 6 (66641564686244) true = box27034_6_gram347_right := by decide +kernel

private theorem box27034_6_gram348_run : box27034_6_gram347_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram347_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram347_left

private def box27034_6_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram347_left 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram348_left : Option (Grid 12) := box27034_6_gram348_leftRows.map Grid.ofRows
private theorem box27034_6_gram348_left_eq : splitChild? row27034Orientation.signs box27034_6_gram347_left 0 0 4 6 (-159796477886777) false = box27034_6_gram348_left := by decide +kernel

private def box27034_6_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram347_left 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram348_right : Option (Grid 12) := box27034_6_gram348_rightRows.map Grid.ofRows
private theorem box27034_6_gram348_right_eq : splitChild? row27034Orientation.signs box27034_6_gram347_left 0 0 4 6 (-159796477886777) true = box27034_6_gram348_right := by decide +kernel

private def box27034_6_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram348_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_6_gram349_run0 : Option (Grid 12) := box27034_6_gram349_run0Rows.map Grid.ofRows
private theorem box27034_6_gram349_run0_eq : (box27034_6_gram348_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_6_gram349_run0 := by decide +kernel

private theorem box27034_6_gram349_run : box27034_6_gram348_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_6_gram349_run0 :=
  box27034_6_gram349_run0_eq

private def box27034_6_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram349_run0 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram349_left : Option (Grid 12) := box27034_6_gram349_leftRows.map Grid.ofRows
private theorem box27034_6_gram349_left_eq : splitChild? row27034Orientation.signs box27034_6_gram349_run0 0 0 0 11 (135422079449005) false = box27034_6_gram349_left := by decide +kernel

private def box27034_6_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram349_run0 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram349_right : Option (Grid 12) := box27034_6_gram349_rightRows.map Grid.ofRows
private theorem box27034_6_gram349_right_eq : splitChild? row27034Orientation.signs box27034_6_gram349_run0 0 0 0 11 (135422079449005) true = box27034_6_gram349_right := by decide +kernel

private def box27034_6_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram349_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_6_gram350_run0 : Option (Grid 12) := box27034_6_gram350_run0Rows.map Grid.ofRows
private theorem box27034_6_gram350_run0_eq : (box27034_6_gram349_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_6_gram350_run0 := by decide +kernel

private theorem box27034_6_gram350_run : box27034_6_gram349_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_6_gram350_run0 :=
  box27034_6_gram350_run0_eq

private def box27034_6_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram350_run0 0 0 0 6 (43352836386111) false).map Grid.toRows)
private def box27034_6_gram350_left : Option (Grid 12) := box27034_6_gram350_leftRows.map Grid.ofRows
private theorem box27034_6_gram350_left_eq : splitChild? row27034Orientation.signs box27034_6_gram350_run0 0 0 0 6 (43352836386111) false = box27034_6_gram350_left := by decide +kernel

private def box27034_6_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram350_run0 0 0 0 6 (43352836386111) true).map Grid.toRows)
private def box27034_6_gram350_right : Option (Grid 12) := box27034_6_gram350_rightRows.map Grid.ofRows
private theorem box27034_6_gram350_right_eq : splitChild? row27034Orientation.signs box27034_6_gram350_run0 0 0 0 6 (43352836386111) true = box27034_6_gram350_right := by decide +kernel

private def box27034_6_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram350_left.bind (run row27034Orientation.signs 8 0x65b050b69043906265b092b69364b260))).map Grid.toRows)
private def box27034_6_gram351_run0 : Option (Grid 12) := box27034_6_gram351_run0Rows.map Grid.ofRows
private theorem box27034_6_gram351_run0_eq : (box27034_6_gram350_left.bind (run row27034Orientation.signs 8 0x65b050b69043906265b092b69364b260)) = box27034_6_gram351_run0 := by decide +kernel

private theorem box27034_6_gram351_run : box27034_6_gram350_left.bind (run row27034Orientation.signs 8 0x65b050b69043906265b092b69364b260) = box27034_6_gram351_run0 :=
  box27034_6_gram351_run0_eq

private def box27034_6_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram351_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram351_left : Option (Grid 12) := box27034_6_gram351_leftRows.map Grid.ofRows
private theorem box27034_6_gram351_left_eq : splitChild? row27034Orientation.signs box27034_6_gram351_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram351_left := by decide +kernel

private def box27034_6_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram351_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram351_right : Option (Grid 12) := box27034_6_gram351_rightRows.map Grid.ofRows
private theorem box27034_6_gram351_right_eq : splitChild? row27034Orientation.signs box27034_6_gram351_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram351_right := by decide +kernel

private def box27034_6_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram351_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340))).map Grid.toRows)
private def box27034_6_gram352_run0 : Option (Grid 12) := box27034_6_gram352_run0Rows.map Grid.ofRows
private theorem box27034_6_gram352_run0_eq : (box27034_6_gram351_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340)) = box27034_6_gram352_run0 := by decide +kernel

private theorem box27034_6_gram352_run : box27034_6_gram351_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340) = box27034_6_gram352_run0 :=
  box27034_6_gram352_run0_eq

def box27034_6_gram352 : Tree 12 := .close 8 0x90319360634091406394936490646340
private theorem box27034_6_gram352_checked : box27034_6_gram352.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram351_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram352_run (by decide +kernel)

private def box27034_6_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram351_right.bind (run row27034Orientation.signs 4 0x6054504154b0b460))).map Grid.toRows)
private def box27034_6_gram353_run0 : Option (Grid 12) := box27034_6_gram353_run0Rows.map Grid.ofRows
private theorem box27034_6_gram353_run0_eq : (box27034_6_gram351_right.bind (run row27034Orientation.signs 4 0x6054504154b0b460)) = box27034_6_gram353_run0 := by decide +kernel

private theorem box27034_6_gram353_run : box27034_6_gram351_right.bind (run row27034Orientation.signs 4 0x6054504154b0b460) = box27034_6_gram353_run0 :=
  box27034_6_gram353_run0_eq

def box27034_6_gram353 : Tree 12 := .close 4 0x6054504154b0b460
private theorem box27034_6_gram353_checked : box27034_6_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram351_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram353_run (by decide +kernel)

def box27034_6_gram351 : Tree 12 := .split 8 0x65b050b69043906265b092b69364b260 4 6 (-183085206186910) box27034_6_gram352 box27034_6_gram353
private theorem box27034_6_gram351_checked : box27034_6_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram350_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram351_run box27034_6_gram351_left_eq box27034_6_gram351_right_eq box27034_6_gram352_checked box27034_6_gram353_checked

private def box27034_6_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram350_right.bind (run row27034Orientation.signs 18 0xb16561b0b16561b021b0b16561b0b16561b0b16561b0b16565b050b665b061b042b6b260))).map Grid.toRows)
private def box27034_6_gram354_run0 : Option (Grid 12) := box27034_6_gram354_run0Rows.map Grid.ofRows
private theorem box27034_6_gram354_run0_eq : (box27034_6_gram350_right.bind (run row27034Orientation.signs 18 0xb16561b0b16561b021b0b16561b0b16561b0b16561b0b16565b050b665b061b042b6b260)) = box27034_6_gram354_run0 := by decide +kernel

private theorem box27034_6_gram354_run : box27034_6_gram350_right.bind (run row27034Orientation.signs 18 0xb16561b0b16561b021b0b16561b0b16561b0b16561b0b16565b050b665b061b042b6b260) = box27034_6_gram354_run0 :=
  box27034_6_gram354_run0_eq

private def box27034_6_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram354_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram354_left : Option (Grid 12) := box27034_6_gram354_leftRows.map Grid.ofRows
private theorem box27034_6_gram354_left_eq : splitChild? row27034Orientation.signs box27034_6_gram354_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram354_left := by decide +kernel

private def box27034_6_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram354_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram354_right : Option (Grid 12) := box27034_6_gram354_rightRows.map Grid.ofRows
private theorem box27034_6_gram354_right_eq : splitChild? row27034Orientation.signs box27034_6_gram354_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram354_right := by decide +kernel

private def box27034_6_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram354_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_6_gram355_run0 : Option (Grid 12) := box27034_6_gram355_run0Rows.map Grid.ofRows
private theorem box27034_6_gram355_run0_eq : (box27034_6_gram354_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210)) = box27034_6_gram355_run0 := by decide +kernel

private theorem box27034_6_gram355_run : box27034_6_gram354_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210) = box27034_6_gram355_run0 :=
  box27034_6_gram355_run0_eq

def box27034_6_gram355 : Tree 12 := .close 13 0x403232414231426032606340214042b6b4966394423121b03210
private theorem box27034_6_gram355_checked : box27034_6_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram354_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram355_run (by decide +kernel)

private def box27034_6_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram354_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_6_gram356_run0 : Option (Grid 12) := box27034_6_gram356_run0Rows.map Grid.ofRows
private theorem box27034_6_gram356_run0_eq : (box27034_6_gram354_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_6_gram356_run0 := by decide +kernel

private theorem box27034_6_gram356_run : box27034_6_gram354_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_6_gram356_run0 :=
  box27034_6_gram356_run0_eq

def box27034_6_gram356 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_6_gram356_checked : box27034_6_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram354_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram356_run (by decide +kernel)

def box27034_6_gram354 : Tree 12 := .split 18 0xb16561b0b16561b021b0b16561b0b16561b0b16561b0b16565b050b665b061b042b6b260 4 6 (-183085206186910) box27034_6_gram355 box27034_6_gram356
private theorem box27034_6_gram354_checked : box27034_6_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram350_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram354_run box27034_6_gram354_left_eq box27034_6_gram354_right_eq box27034_6_gram355_checked box27034_6_gram356_checked

def box27034_6_gram350 : Tree 12 := .split 1 0xb310 0 6 (43352836386111) box27034_6_gram351 box27034_6_gram354
private theorem box27034_6_gram350_checked : box27034_6_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram349_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram350_run box27034_6_gram350_left_eq box27034_6_gram350_right_eq box27034_6_gram351_checked box27034_6_gram354_checked

private def box27034_6_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram349_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_6_gram357_run0 : Option (Grid 12) := box27034_6_gram357_run0Rows.map Grid.ofRows
private theorem box27034_6_gram357_run0_eq : (box27034_6_gram349_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_6_gram357_run0 := by decide +kernel

private theorem box27034_6_gram357_run : box27034_6_gram349_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_6_gram357_run0 :=
  box27034_6_gram357_run0_eq

private def box27034_6_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram357_run0 0 0 0 6 (43352836386111) false).map Grid.toRows)
private def box27034_6_gram357_left : Option (Grid 12) := box27034_6_gram357_leftRows.map Grid.ofRows
private theorem box27034_6_gram357_left_eq : splitChild? row27034Orientation.signs box27034_6_gram357_run0 0 0 0 6 (43352836386111) false = box27034_6_gram357_left := by decide +kernel

private def box27034_6_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram357_run0 0 0 0 6 (43352836386111) true).map Grid.toRows)
private def box27034_6_gram357_right : Option (Grid 12) := box27034_6_gram357_rightRows.map Grid.ofRows
private theorem box27034_6_gram357_right_eq : splitChild? row27034Orientation.signs box27034_6_gram357_run0 0 0 0 6 (43352836386111) true = box27034_6_gram357_right := by decide +kernel

private def box27034_6_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram357_left.bind (run row27034Orientation.signs 5 0x9043906292b69364b260))).map Grid.toRows)
private def box27034_6_gram358_run0 : Option (Grid 12) := box27034_6_gram358_run0Rows.map Grid.ofRows
private theorem box27034_6_gram358_run0_eq : (box27034_6_gram357_left.bind (run row27034Orientation.signs 5 0x9043906292b69364b260)) = box27034_6_gram358_run0 := by decide +kernel

private theorem box27034_6_gram358_run : box27034_6_gram357_left.bind (run row27034Orientation.signs 5 0x9043906292b69364b260) = box27034_6_gram358_run0 :=
  box27034_6_gram358_run0_eq

private def box27034_6_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram358_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram358_left : Option (Grid 12) := box27034_6_gram358_leftRows.map Grid.ofRows
private theorem box27034_6_gram358_left_eq : splitChild? row27034Orientation.signs box27034_6_gram358_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram358_left := by decide +kernel

private def box27034_6_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram358_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram358_right : Option (Grid 12) := box27034_6_gram358_rightRows.map Grid.ofRows
private theorem box27034_6_gram358_right_eq : splitChild? row27034Orientation.signs box27034_6_gram358_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram358_right := by decide +kernel

private def box27034_6_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram358_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340))).map Grid.toRows)
private def box27034_6_gram359_run0 : Option (Grid 12) := box27034_6_gram359_run0Rows.map Grid.ofRows
private theorem box27034_6_gram359_run0_eq : (box27034_6_gram358_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340)) = box27034_6_gram359_run0 := by decide +kernel

private theorem box27034_6_gram359_run : box27034_6_gram358_left.bind (run row27034Orientation.signs 8 0x90319360634091406394936490646340) = box27034_6_gram359_run0 :=
  box27034_6_gram359_run0_eq

def box27034_6_gram359 : Tree 12 := .close 8 0x90319360634091406394936490646340
private theorem box27034_6_gram359_checked : box27034_6_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram358_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram359_run (by decide +kernel)

private def box27034_6_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram358_right.bind (run row27034Orientation.signs 2 0xb364b460))).map Grid.toRows)
private def box27034_6_gram360_run0 : Option (Grid 12) := box27034_6_gram360_run0Rows.map Grid.ofRows
private theorem box27034_6_gram360_run0_eq : (box27034_6_gram358_right.bind (run row27034Orientation.signs 2 0xb364b460)) = box27034_6_gram360_run0 := by decide +kernel

private theorem box27034_6_gram360_run : box27034_6_gram358_right.bind (run row27034Orientation.signs 2 0xb364b460) = box27034_6_gram360_run0 :=
  box27034_6_gram360_run0_eq

def box27034_6_gram360 : Tree 12 := .close 2 0xb364b460
private theorem box27034_6_gram360_checked : box27034_6_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram358_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram360_run (by decide +kernel)

def box27034_6_gram358 : Tree 12 := .split 5 0x9043906292b69364b260 4 6 (-183085206186910) box27034_6_gram359 box27034_6_gram360
private theorem box27034_6_gram358_checked : box27034_6_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram357_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram358_run box27034_6_gram358_left_eq box27034_6_gram358_right_eq box27034_6_gram359_checked box27034_6_gram360_checked

private theorem box27034_6_gram361_run : box27034_6_gram357_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram357_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram357_right

private def box27034_6_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram357_right 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram361_left : Option (Grid 12) := box27034_6_gram361_leftRows.map Grid.ofRows
private theorem box27034_6_gram361_left_eq : splitChild? row27034Orientation.signs box27034_6_gram357_right 0 0 4 6 (-183085206186910) false = box27034_6_gram361_left := by decide +kernel

private def box27034_6_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram357_right 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram361_right : Option (Grid 12) := box27034_6_gram361_rightRows.map Grid.ofRows
private theorem box27034_6_gram361_right_eq : splitChild? row27034Orientation.signs box27034_6_gram357_right 0 0 4 6 (-183085206186910) true = box27034_6_gram361_right := by decide +kernel

private def box27034_6_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram361_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_6_gram362_run0 : Option (Grid 12) := box27034_6_gram362_run0Rows.map Grid.ofRows
private theorem box27034_6_gram362_run0_eq : (box27034_6_gram361_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_6_gram362_run0 := by decide +kernel

private theorem box27034_6_gram362_run : box27034_6_gram361_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_6_gram362_run0 :=
  box27034_6_gram362_run0_eq

def box27034_6_gram362 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_6_gram362_checked : box27034_6_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram361_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram362_run (by decide +kernel)

private def box27034_6_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram361_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_6_gram363_run0 : Option (Grid 12) := box27034_6_gram363_run0Rows.map Grid.ofRows
private theorem box27034_6_gram363_run0_eq : (box27034_6_gram361_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_6_gram363_run0 := by decide +kernel

private theorem box27034_6_gram363_run : box27034_6_gram361_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_6_gram363_run0 :=
  box27034_6_gram363_run0_eq

def box27034_6_gram363 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_6_gram363_checked : box27034_6_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram361_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram363_run (by decide +kernel)

def box27034_6_gram361 : Tree 12 := .split 0 0x0 4 6 (-183085206186910) box27034_6_gram362 box27034_6_gram363
private theorem box27034_6_gram361_checked : box27034_6_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram357_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram361_run box27034_6_gram361_left_eq box27034_6_gram361_right_eq box27034_6_gram362_checked box27034_6_gram363_checked

def box27034_6_gram357 : Tree 12 := .split 1 0xb310 0 6 (43352836386111) box27034_6_gram358 box27034_6_gram361
private theorem box27034_6_gram357_checked : box27034_6_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram349_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram357_run box27034_6_gram357_left_eq box27034_6_gram357_right_eq box27034_6_gram358_checked box27034_6_gram361_checked

def box27034_6_gram349 : Tree 12 := .split 2 0xb4966394 0 11 (135422079449005) box27034_6_gram350 box27034_6_gram357
private theorem box27034_6_gram349_checked : box27034_6_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram348_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram349_run box27034_6_gram349_left_eq box27034_6_gram349_right_eq box27034_6_gram350_checked box27034_6_gram357_checked

private theorem box27034_6_gram364_run : box27034_6_gram348_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram348_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram348_right

private def box27034_6_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram348_right 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram364_left : Option (Grid 12) := box27034_6_gram364_leftRows.map Grid.ofRows
private theorem box27034_6_gram364_left_eq : splitChild? row27034Orientation.signs box27034_6_gram348_right 0 0 0 11 (135422079449005) false = box27034_6_gram364_left := by decide +kernel

private def box27034_6_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram348_right 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram364_right : Option (Grid 12) := box27034_6_gram364_rightRows.map Grid.ofRows
private theorem box27034_6_gram364_right_eq : splitChild? row27034Orientation.signs box27034_6_gram348_right 0 0 0 11 (135422079449005) true = box27034_6_gram364_right := by decide +kernel

private def box27034_6_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram364_left.bind (run row27034Orientation.signs 7 0x50b665b050b665b0b430b130b310))).map Grid.toRows)
private def box27034_6_gram365_run0 : Option (Grid 12) := box27034_6_gram365_run0Rows.map Grid.ofRows
private theorem box27034_6_gram365_run0_eq : (box27034_6_gram364_left.bind (run row27034Orientation.signs 7 0x50b665b050b665b0b430b130b310)) = box27034_6_gram365_run0 := by decide +kernel

private theorem box27034_6_gram365_run : box27034_6_gram364_left.bind (run row27034Orientation.signs 7 0x50b665b050b665b0b430b130b310) = box27034_6_gram365_run0 :=
  box27034_6_gram365_run0_eq

private def box27034_6_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram365_run0 0 0 0 6 (43352836386111) false).map Grid.toRows)
private def box27034_6_gram365_left : Option (Grid 12) := box27034_6_gram365_leftRows.map Grid.ofRows
private theorem box27034_6_gram365_left_eq : splitChild? row27034Orientation.signs box27034_6_gram365_run0 0 0 0 6 (43352836386111) false = box27034_6_gram365_left := by decide +kernel

private def box27034_6_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram365_run0 0 0 0 6 (43352836386111) true).map Grid.toRows)
private def box27034_6_gram365_right : Option (Grid 12) := box27034_6_gram365_rightRows.map Grid.ofRows
private theorem box27034_6_gram365_right_eq : splitChild? row27034Orientation.signs box27034_6_gram365_run0 0 0 0 6 (43352836386111) true = box27034_6_gram365_right := by decide +kernel

private def box27034_6_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram365_left.bind (run row27034Orientation.signs 15 0xb543534154b0b4605460b410b165504365b061b0546050b6b16565b061b0))).map Grid.toRows)
private def box27034_6_gram366_run0 : Option (Grid 12) := box27034_6_gram366_run0Rows.map Grid.ofRows
private theorem box27034_6_gram366_run0_eq : (box27034_6_gram365_left.bind (run row27034Orientation.signs 15 0xb543534154b0b4605460b410b165504365b061b0546050b6b16565b061b0)) = box27034_6_gram366_run0 := by decide +kernel

private theorem box27034_6_gram366_run : box27034_6_gram365_left.bind (run row27034Orientation.signs 15 0xb543534154b0b4605460b410b165504365b061b0546050b6b16565b061b0) = box27034_6_gram366_run0 :=
  box27034_6_gram366_run0_eq

def box27034_6_gram366 : Tree 12 := .close 15 0xb543534154b0b4605460b410b165504365b061b0546050b6b16565b061b0
private theorem box27034_6_gram366_checked : box27034_6_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram365_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram366_run (by decide +kernel)

private def box27034_6_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram365_right.bind (run row27034Orientation.signs 14 0x54205410521042b650b4504154b0b4605460b42042b650b665b0b260))).map Grid.toRows)
private def box27034_6_gram367_run0 : Option (Grid 12) := box27034_6_gram367_run0Rows.map Grid.ofRows
private theorem box27034_6_gram367_run0_eq : (box27034_6_gram365_right.bind (run row27034Orientation.signs 14 0x54205410521042b650b4504154b0b4605460b42042b650b665b0b260)) = box27034_6_gram367_run0 := by decide +kernel

private theorem box27034_6_gram367_run : box27034_6_gram365_right.bind (run row27034Orientation.signs 14 0x54205410521042b650b4504154b0b4605460b42042b650b665b0b260) = box27034_6_gram367_run0 :=
  box27034_6_gram367_run0_eq

def box27034_6_gram367 : Tree 12 := .close 14 0x54205410521042b650b4504154b0b4605460b42042b650b665b0b260
private theorem box27034_6_gram367_checked : box27034_6_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram365_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram367_run (by decide +kernel)

def box27034_6_gram365 : Tree 12 := .split 7 0x50b665b050b665b0b430b130b310 0 6 (43352836386111) box27034_6_gram366 box27034_6_gram367
private theorem box27034_6_gram365_checked : box27034_6_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram364_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram365_run box27034_6_gram365_left_eq box27034_6_gram365_right_eq box27034_6_gram366_checked box27034_6_gram367_checked

private def box27034_6_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram364_right.bind (run row27034Orientation.signs 13 0x3240423032103241423121b0b140321042b621b0b460b260b430))).map Grid.toRows)
private def box27034_6_gram368_run0 : Option (Grid 12) := box27034_6_gram368_run0Rows.map Grid.ofRows
private theorem box27034_6_gram368_run0_eq : (box27034_6_gram364_right.bind (run row27034Orientation.signs 13 0x3240423032103241423121b0b140321042b621b0b460b260b430)) = box27034_6_gram368_run0 := by decide +kernel

private theorem box27034_6_gram368_run : box27034_6_gram364_right.bind (run row27034Orientation.signs 13 0x3240423032103241423121b0b140321042b621b0b460b260b430) = box27034_6_gram368_run0 :=
  box27034_6_gram368_run0_eq

def box27034_6_gram368 : Tree 12 := .close 13 0x3240423032103241423121b0b140321042b621b0b460b260b430
private theorem box27034_6_gram368_checked : box27034_6_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram364_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram368_run (by decide +kernel)

def box27034_6_gram364 : Tree 12 := .split 0 0x0 0 11 (135422079449005) box27034_6_gram365 box27034_6_gram368
private theorem box27034_6_gram364_checked : box27034_6_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram348_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram364_run box27034_6_gram364_left_eq box27034_6_gram364_right_eq box27034_6_gram365_checked box27034_6_gram368_checked

def box27034_6_gram348 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box27034_6_gram349 box27034_6_gram364
private theorem box27034_6_gram348_checked : box27034_6_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram347_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram348_run box27034_6_gram348_left_eq box27034_6_gram348_right_eq box27034_6_gram349_checked box27034_6_gram364_checked

private def box27034_6_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram347_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_6_gram369_run0 : Option (Grid 12) := box27034_6_gram369_run0Rows.map Grid.ofRows
private theorem box27034_6_gram369_run0_eq : (box27034_6_gram347_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_6_gram369_run0 := by decide +kernel

private theorem box27034_6_gram369_run : box27034_6_gram347_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_6_gram369_run0 :=
  box27034_6_gram369_run0_eq

private def box27034_6_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram369_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram369_left : Option (Grid 12) := box27034_6_gram369_leftRows.map Grid.ofRows
private theorem box27034_6_gram369_left_eq : splitChild? row27034Orientation.signs box27034_6_gram369_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram369_left := by decide +kernel

private def box27034_6_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram369_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram369_right : Option (Grid 12) := box27034_6_gram369_rightRows.map Grid.ofRows
private theorem box27034_6_gram369_right_eq : splitChild? row27034Orientation.signs box27034_6_gram369_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram369_right := by decide +kernel

private def box27034_6_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram369_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_6_gram370_run0 : Option (Grid 12) := box27034_6_gram370_run0Rows.map Grid.ofRows
private theorem box27034_6_gram370_run0_eq : (box27034_6_gram369_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_6_gram370_run0 := by decide +kernel

private theorem box27034_6_gram370_run : box27034_6_gram369_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_6_gram370_run0 :=
  box27034_6_gram370_run0_eq

private def box27034_6_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram370_run0 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram370_left : Option (Grid 12) := box27034_6_gram370_leftRows.map Grid.ofRows
private theorem box27034_6_gram370_left_eq : splitChild? row27034Orientation.signs box27034_6_gram370_run0 0 0 0 11 (135422079449005) false = box27034_6_gram370_left := by decide +kernel

private def box27034_6_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram370_run0 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram370_right : Option (Grid 12) := box27034_6_gram370_rightRows.map Grid.ofRows
private theorem box27034_6_gram370_right_eq : splitChild? row27034Orientation.signs box27034_6_gram370_run0 0 0 0 11 (135422079449005) true = box27034_6_gram370_right := by decide +kernel

private def box27034_6_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram370_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_6_gram371_run0 : Option (Grid 12) := box27034_6_gram371_run0Rows.map Grid.ofRows
private theorem box27034_6_gram371_run0_eq : (box27034_6_gram370_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_6_gram371_run0 := by decide +kernel

private theorem box27034_6_gram371_run : box27034_6_gram370_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_6_gram371_run0 :=
  box27034_6_gram371_run0_eq

private def box27034_6_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram371_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram371_left : Option (Grid 12) := box27034_6_gram371_leftRows.map Grid.ofRows
private theorem box27034_6_gram371_left_eq : splitChild? row27034Orientation.signs box27034_6_gram371_run0 0 0 0 6 (89930292986377) false = box27034_6_gram371_left := by decide +kernel

private def box27034_6_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram371_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram371_right : Option (Grid 12) := box27034_6_gram371_rightRows.map Grid.ofRows
private theorem box27034_6_gram371_right_eq : splitChild? row27034Orientation.signs box27034_6_gram371_run0 0 0 0 6 (89930292986377) true = box27034_6_gram371_right := by decide +kernel

private theorem box27034_6_gram372_run : box27034_6_gram371_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram371_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram371_left

private def box27034_6_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram371_left 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram372_left : Option (Grid 12) := box27034_6_gram372_leftRows.map Grid.ofRows
private theorem box27034_6_gram372_left_eq : splitChild? row27034Orientation.signs box27034_6_gram371_left 0 0 4 6 (-183085206186910) false = box27034_6_gram372_left := by decide +kernel

private def box27034_6_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram371_left 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram372_right : Option (Grid 12) := box27034_6_gram372_rightRows.map Grid.ofRows
private theorem box27034_6_gram372_right_eq : splitChild? row27034Orientation.signs box27034_6_gram371_left 0 0 4 6 (-183085206186910) true = box27034_6_gram372_right := by decide +kernel

private def box27034_6_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram372_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_6_gram373_run0 : Option (Grid 12) := box27034_6_gram373_run0Rows.map Grid.ofRows
private theorem box27034_6_gram373_run0_eq : (box27034_6_gram372_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_6_gram373_run0 := by decide +kernel

private theorem box27034_6_gram373_run : box27034_6_gram372_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_6_gram373_run0 :=
  box27034_6_gram373_run0_eq

def box27034_6_gram373 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_6_gram373_checked : box27034_6_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram372_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram373_run (by decide +kernel)

private def box27034_6_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram372_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_6_gram374_run0 : Option (Grid 12) := box27034_6_gram374_run0Rows.map Grid.ofRows
private theorem box27034_6_gram374_run0_eq : (box27034_6_gram372_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_6_gram374_run0 := by decide +kernel

private theorem box27034_6_gram374_run : box27034_6_gram372_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_6_gram374_run0 :=
  box27034_6_gram374_run0_eq

def box27034_6_gram374 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_6_gram374_checked : box27034_6_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram372_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram374_run (by decide +kernel)

def box27034_6_gram372 : Tree 12 := .split 0 0x0 4 6 (-183085206186910) box27034_6_gram373 box27034_6_gram374
private theorem box27034_6_gram372_checked : box27034_6_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram371_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram372_run box27034_6_gram372_left_eq box27034_6_gram372_right_eq box27034_6_gram373_checked box27034_6_gram374_checked

private def box27034_6_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram371_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260))).map Grid.toRows)
private def box27034_6_gram375_run0 : Option (Grid 12) := box27034_6_gram375_run0Rows.map Grid.ofRows
private theorem box27034_6_gram375_run0_eq : (box27034_6_gram371_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260)) = box27034_6_gram375_run0 := by decide +kernel

private theorem box27034_6_gram375_run : box27034_6_gram371_right.bind (run row27034Orientation.signs 6 0xb3104231b120321021b0b260) = box27034_6_gram375_run0 :=
  box27034_6_gram375_run0_eq

private def box27034_6_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram375_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram375_left : Option (Grid 12) := box27034_6_gram375_leftRows.map Grid.ofRows
private theorem box27034_6_gram375_left_eq : splitChild? row27034Orientation.signs box27034_6_gram375_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram375_left := by decide +kernel

private def box27034_6_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram375_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram375_right : Option (Grid 12) := box27034_6_gram375_rightRows.map Grid.ofRows
private theorem box27034_6_gram375_right_eq : splitChild? row27034Orientation.signs box27034_6_gram375_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram375_right := by decide +kernel

private def box27034_6_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram375_left.bind (run row27034Orientation.signs 7 0x429692b3b9639364639442606340))).map Grid.toRows)
private def box27034_6_gram376_run0 : Option (Grid 12) := box27034_6_gram376_run0Rows.map Grid.ofRows
private theorem box27034_6_gram376_run0_eq : (box27034_6_gram375_left.bind (run row27034Orientation.signs 7 0x429692b3b9639364639442606340)) = box27034_6_gram376_run0 := by decide +kernel

private theorem box27034_6_gram376_run : box27034_6_gram375_left.bind (run row27034Orientation.signs 7 0x429692b3b9639364639442606340) = box27034_6_gram376_run0 :=
  box27034_6_gram376_run0_eq

def box27034_6_gram376 : Tree 12 := .close 7 0x429692b3b9639364639442606340
private theorem box27034_6_gram376_checked : box27034_6_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram375_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram376_run (by decide +kernel)

private def box27034_6_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram375_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340))).map Grid.toRows)
private def box27034_6_gram377_run0 : Option (Grid 12) := box27034_6_gram377_run0Rows.map Grid.ofRows
private theorem box27034_6_gram377_run0_eq : (box27034_6_gram375_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340)) = box27034_6_gram377_run0 := by decide +kernel

private theorem box27034_6_gram377_run : box27034_6_gram375_right.bind (run row27034Orientation.signs 4 0xb460b064b4636340) = box27034_6_gram377_run0 :=
  box27034_6_gram377_run0_eq

def box27034_6_gram377 : Tree 12 := .close 4 0xb460b064b4636340
private theorem box27034_6_gram377_checked : box27034_6_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram375_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram377_run (by decide +kernel)

def box27034_6_gram375 : Tree 12 := .split 6 0xb3104231b120321021b0b260 4 6 (-183085206186910) box27034_6_gram376 box27034_6_gram377
private theorem box27034_6_gram375_checked : box27034_6_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram371_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram375_run box27034_6_gram375_left_eq box27034_6_gram375_right_eq box27034_6_gram376_checked box27034_6_gram377_checked

def box27034_6_gram371 : Tree 12 := .split 2 0xb140b310 0 6 (89930292986377) box27034_6_gram372 box27034_6_gram375
private theorem box27034_6_gram371_checked : box27034_6_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram370_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram371_run box27034_6_gram371_left_eq box27034_6_gram371_right_eq box27034_6_gram372_checked box27034_6_gram375_checked

private theorem box27034_6_gram378_run : box27034_6_gram370_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram370_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram370_right

private def box27034_6_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram370_right 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram378_left : Option (Grid 12) := box27034_6_gram378_leftRows.map Grid.ofRows
private theorem box27034_6_gram378_left_eq : splitChild? row27034Orientation.signs box27034_6_gram370_right 0 0 0 6 (89930292986377) false = box27034_6_gram378_left := by decide +kernel

private def box27034_6_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram370_right 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram378_right : Option (Grid 12) := box27034_6_gram378_rightRows.map Grid.ofRows
private theorem box27034_6_gram378_right_eq : splitChild? row27034Orientation.signs box27034_6_gram370_right 0 0 0 6 (89930292986377) true = box27034_6_gram378_right := by decide +kernel

private def box27034_6_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram378_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_6_gram379_run0 : Option (Grid 12) := box27034_6_gram379_run0Rows.map Grid.ofRows
private theorem box27034_6_gram379_run0_eq : (box27034_6_gram378_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_6_gram379_run0 := by decide +kernel

private theorem box27034_6_gram379_run : box27034_6_gram378_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_6_gram379_run0 :=
  box27034_6_gram379_run0_eq

private def box27034_6_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram379_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram379_left : Option (Grid 12) := box27034_6_gram379_leftRows.map Grid.ofRows
private theorem box27034_6_gram379_left_eq : splitChild? row27034Orientation.signs box27034_6_gram379_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram379_left := by decide +kernel

private def box27034_6_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram379_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram379_right : Option (Grid 12) := box27034_6_gram379_rightRows.map Grid.ofRows
private theorem box27034_6_gram379_right_eq : splitChild? row27034Orientation.signs box27034_6_gram379_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram379_right := by decide +kernel

private def box27034_6_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram379_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_6_gram380_run0 : Option (Grid 12) := box27034_6_gram380_run0Rows.map Grid.ofRows
private theorem box27034_6_gram380_run0_eq : (box27034_6_gram379_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_6_gram380_run0 := by decide +kernel

private theorem box27034_6_gram380_run : box27034_6_gram379_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_6_gram380_run0 :=
  box27034_6_gram380_run0_eq

def box27034_6_gram380 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_6_gram380_checked : box27034_6_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram379_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram380_run (by decide +kernel)

private def box27034_6_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram379_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_6_gram381_run0 : Option (Grid 12) := box27034_6_gram381_run0Rows.map Grid.ofRows
private theorem box27034_6_gram381_run0_eq : (box27034_6_gram379_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_6_gram381_run0 := by decide +kernel

private theorem box27034_6_gram381_run : box27034_6_gram379_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_6_gram381_run0 :=
  box27034_6_gram381_run0_eq

def box27034_6_gram381 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_6_gram381_checked : box27034_6_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram379_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram381_run (by decide +kernel)

def box27034_6_gram379 : Tree 12 := .split 1 0xb310 4 6 (-183085206186910) box27034_6_gram380 box27034_6_gram381
private theorem box27034_6_gram379_checked : box27034_6_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram378_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram379_run box27034_6_gram379_left_eq box27034_6_gram379_right_eq box27034_6_gram380_checked box27034_6_gram381_checked

private def box27034_6_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram378_right.bind (run row27034Orientation.signs 21 0x4231321021b0b16561b0b16561b0b16561b0b16565b365b0b410b310b12050b6936465b0b26063406140))).map Grid.toRows)
private def box27034_6_gram382_run0 : Option (Grid 12) := box27034_6_gram382_run0Rows.map Grid.ofRows
private theorem box27034_6_gram382_run0_eq : (box27034_6_gram378_right.bind (run row27034Orientation.signs 21 0x4231321021b0b16561b0b16561b0b16561b0b16565b365b0b410b310b12050b6936465b0b26063406140)) = box27034_6_gram382_run0 := by decide +kernel

private theorem box27034_6_gram382_run : box27034_6_gram378_right.bind (run row27034Orientation.signs 21 0x4231321021b0b16561b0b16561b0b16561b0b16565b365b0b410b310b12050b6936465b0b26063406140) = box27034_6_gram382_run0 :=
  box27034_6_gram382_run0_eq

private def box27034_6_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram382_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram382_left : Option (Grid 12) := box27034_6_gram382_leftRows.map Grid.ofRows
private theorem box27034_6_gram382_left_eq : splitChild? row27034Orientation.signs box27034_6_gram382_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram382_left := by decide +kernel

private def box27034_6_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram382_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram382_right : Option (Grid 12) := box27034_6_gram382_rightRows.map Grid.ofRows
private theorem box27034_6_gram382_right_eq : splitChild? row27034Orientation.signs box27034_6_gram382_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram382_right := by decide +kernel

private def box27034_6_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram382_left.bind (run row27034Orientation.signs 11 0x429692b4b96492b3b963b462634042b6b49693644260))).map Grid.toRows)
private def box27034_6_gram383_run0 : Option (Grid 12) := box27034_6_gram383_run0Rows.map Grid.ofRows
private theorem box27034_6_gram383_run0_eq : (box27034_6_gram382_left.bind (run row27034Orientation.signs 11 0x429692b4b96492b3b963b462634042b6b49693644260)) = box27034_6_gram383_run0 := by decide +kernel

private theorem box27034_6_gram383_run : box27034_6_gram382_left.bind (run row27034Orientation.signs 11 0x429692b4b96492b3b963b462634042b6b49693644260) = box27034_6_gram383_run0 :=
  box27034_6_gram383_run0_eq

def box27034_6_gram383 : Tree 12 := .close 11 0x429692b4b96492b3b963b462634042b6b49693644260
private theorem box27034_6_gram383_checked : box27034_6_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram382_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram383_run (by decide +kernel)

private def box27034_6_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram382_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340))).map Grid.toRows)
private def box27034_6_gram384_run0 : Option (Grid 12) := box27034_6_gram384_run0Rows.map Grid.ofRows
private theorem box27034_6_gram384_run0_eq : (box27034_6_gram382_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340)) = box27034_6_gram384_run0 := by decide +kernel

private theorem box27034_6_gram384_run : box27034_6_gram382_right.bind (run row27034Orientation.signs 6 0x6420429692b3b96342606340) = box27034_6_gram384_run0 :=
  box27034_6_gram384_run0_eq

def box27034_6_gram384 : Tree 12 := .close 6 0x6420429692b3b96342606340
private theorem box27034_6_gram384_checked : box27034_6_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram382_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram384_run (by decide +kernel)

def box27034_6_gram382 : Tree 12 := .split 21 0x4231321021b0b16561b0b16561b0b16561b0b16565b365b0b410b310b12050b6936465b0b26063406140 4 6 (-183085206186910) box27034_6_gram383 box27034_6_gram384
private theorem box27034_6_gram382_checked : box27034_6_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram378_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram382_run box27034_6_gram382_left_eq box27034_6_gram382_right_eq box27034_6_gram383_checked box27034_6_gram384_checked

def box27034_6_gram378 : Tree 12 := .split 0 0x0 0 6 (89930292986377) box27034_6_gram379 box27034_6_gram382
private theorem box27034_6_gram378_checked : box27034_6_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram370_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram378_run box27034_6_gram378_left_eq box27034_6_gram378_right_eq box27034_6_gram379_checked box27034_6_gram382_checked

def box27034_6_gram370 : Tree 12 := .split 3 0xb49642966394 0 11 (135422079449005) box27034_6_gram371 box27034_6_gram378
private theorem box27034_6_gram370_checked : box27034_6_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram369_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram370_run box27034_6_gram370_left_eq box27034_6_gram370_right_eq box27034_6_gram371_checked box27034_6_gram378_checked

private theorem box27034_6_gram385_run : box27034_6_gram369_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram369_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram369_right

private def box27034_6_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram369_right 0 0 0 11 (135422079449005) false).map Grid.toRows)
private def box27034_6_gram385_left : Option (Grid 12) := box27034_6_gram385_leftRows.map Grid.ofRows
private theorem box27034_6_gram385_left_eq : splitChild? row27034Orientation.signs box27034_6_gram369_right 0 0 0 11 (135422079449005) false = box27034_6_gram385_left := by decide +kernel

private def box27034_6_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram369_right 0 0 0 11 (135422079449005) true).map Grid.toRows)
private def box27034_6_gram385_right : Option (Grid 12) := box27034_6_gram385_rightRows.map Grid.ofRows
private theorem box27034_6_gram385_right_eq : splitChild? row27034Orientation.signs box27034_6_gram369_right 0 0 0 11 (135422079449005) true = box27034_6_gram385_right := by decide +kernel

private def box27034_6_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram385_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_6_gram386_run0 : Option (Grid 12) := box27034_6_gram386_run0Rows.map Grid.ofRows
private theorem box27034_6_gram386_run0_eq : (box27034_6_gram385_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_6_gram386_run0 := by decide +kernel

private theorem box27034_6_gram386_run : box27034_6_gram385_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_6_gram386_run0 :=
  box27034_6_gram386_run0_eq

private def box27034_6_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram386_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram386_left : Option (Grid 12) := box27034_6_gram386_leftRows.map Grid.ofRows
private theorem box27034_6_gram386_left_eq : splitChild? row27034Orientation.signs box27034_6_gram386_run0 0 0 0 6 (89930292986377) false = box27034_6_gram386_left := by decide +kernel

private def box27034_6_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram386_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram386_right : Option (Grid 12) := box27034_6_gram386_rightRows.map Grid.ofRows
private theorem box27034_6_gram386_right_eq : splitChild? row27034Orientation.signs box27034_6_gram386_run0 0 0 0 6 (89930292986377) true = box27034_6_gram386_right := by decide +kernel

private def box27034_6_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram386_left.bind (run row27034Orientation.signs 9 0xb054b462b4606420426042b6423121b0b260))).map Grid.toRows)
private def box27034_6_gram387_run0 : Option (Grid 12) := box27034_6_gram387_run0Rows.map Grid.ofRows
private theorem box27034_6_gram387_run0_eq : (box27034_6_gram386_left.bind (run row27034Orientation.signs 9 0xb054b462b4606420426042b6423121b0b260)) = box27034_6_gram387_run0 := by decide +kernel

private theorem box27034_6_gram387_run : box27034_6_gram386_left.bind (run row27034Orientation.signs 9 0xb054b462b4606420426042b6423121b0b260) = box27034_6_gram387_run0 :=
  box27034_6_gram387_run0_eq

def box27034_6_gram387 : Tree 12 := .close 9 0xb054b462b4606420426042b6423121b0b260
private theorem box27034_6_gram387_checked : box27034_6_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram386_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram387_run (by decide +kernel)

private def box27034_6_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram386_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_6_gram388_run0 : Option (Grid 12) := box27034_6_gram388_run0Rows.map Grid.ofRows
private theorem box27034_6_gram388_run0_eq : (box27034_6_gram386_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_6_gram388_run0 := by decide +kernel

private theorem box27034_6_gram388_run : box27034_6_gram386_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_6_gram388_run0 :=
  box27034_6_gram388_run0_eq

private def box27034_6_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram388_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram388_left : Option (Grid 12) := box27034_6_gram388_leftRows.map Grid.ofRows
private theorem box27034_6_gram388_left_eq : splitChild? row27034Orientation.signs box27034_6_gram388_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram388_left := by decide +kernel

private def box27034_6_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram388_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram388_right : Option (Grid 12) := box27034_6_gram388_rightRows.map Grid.ofRows
private theorem box27034_6_gram388_right_eq : splitChild? row27034Orientation.signs box27034_6_gram388_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram388_right := by decide +kernel

private def box27034_6_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram388_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_6_gram389_run0 : Option (Grid 12) := box27034_6_gram389_run0Rows.map Grid.ofRows
private theorem box27034_6_gram389_run0_eq : (box27034_6_gram388_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_6_gram389_run0 := by decide +kernel

private theorem box27034_6_gram389_run : box27034_6_gram388_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_6_gram389_run0 :=
  box27034_6_gram389_run0_eq

def box27034_6_gram389 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_6_gram389_checked : box27034_6_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram388_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram389_run (by decide +kernel)

private def box27034_6_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram388_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_6_gram390_run0 : Option (Grid 12) := box27034_6_gram390_run0Rows.map Grid.ofRows
private theorem box27034_6_gram390_run0_eq : (box27034_6_gram388_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_6_gram390_run0 := by decide +kernel

private theorem box27034_6_gram390_run : box27034_6_gram388_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_6_gram390_run0 :=
  box27034_6_gram390_run0_eq

def box27034_6_gram390 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_6_gram390_checked : box27034_6_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram388_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram390_run (by decide +kernel)

def box27034_6_gram388 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-136507749586644) box27034_6_gram389 box27034_6_gram390
private theorem box27034_6_gram388_checked : box27034_6_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram388_run box27034_6_gram388_left_eq box27034_6_gram388_right_eq box27034_6_gram389_checked box27034_6_gram390_checked

def box27034_6_gram386 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (89930292986377) box27034_6_gram387 box27034_6_gram388
private theorem box27034_6_gram386_checked : box27034_6_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram385_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram386_run box27034_6_gram386_left_eq box27034_6_gram386_right_eq box27034_6_gram387_checked box27034_6_gram388_checked

private def box27034_6_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram385_right.bind (run row27034Orientation.signs 18 0x614064206042423161b021b0b140b2104210321042b6b14321b0b460b260b430b130b310))).map Grid.toRows)
private def box27034_6_gram391_run0 : Option (Grid 12) := box27034_6_gram391_run0Rows.map Grid.ofRows
private theorem box27034_6_gram391_run0_eq : (box27034_6_gram385_right.bind (run row27034Orientation.signs 18 0x614064206042423161b021b0b140b2104210321042b6b14321b0b460b260b430b130b310)) = box27034_6_gram391_run0 := by decide +kernel

private theorem box27034_6_gram391_run : box27034_6_gram385_right.bind (run row27034Orientation.signs 18 0x614064206042423161b021b0b140b2104210321042b6b14321b0b460b260b430b130b310) = box27034_6_gram391_run0 :=
  box27034_6_gram391_run0_eq

def box27034_6_gram391 : Tree 12 := .close 18 0x614064206042423161b021b0b140b2104210321042b6b14321b0b460b260b430b130b310
private theorem box27034_6_gram391_checked : box27034_6_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram385_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram391_run (by decide +kernel)

def box27034_6_gram385 : Tree 12 := .split 0 0x0 0 11 (135422079449005) box27034_6_gram386 box27034_6_gram391
private theorem box27034_6_gram385_checked : box27034_6_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram369_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram385_run box27034_6_gram385_left_eq box27034_6_gram385_right_eq box27034_6_gram386_checked box27034_6_gram391_checked

def box27034_6_gram369 : Tree 12 := .split 1 0x6120 4 6 (-159796477886777) box27034_6_gram370 box27034_6_gram385
private theorem box27034_6_gram369_checked : box27034_6_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram347_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram369_run box27034_6_gram369_left_eq box27034_6_gram369_right_eq box27034_6_gram370_checked box27034_6_gram385_checked

def box27034_6_gram347 : Tree 12 := .split 0 0x0 0 6 (66641564686244) box27034_6_gram348 box27034_6_gram369
private theorem box27034_6_gram347_checked : box27034_6_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram346_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram347_run box27034_6_gram347_left_eq box27034_6_gram347_right_eq box27034_6_gram348_checked box27034_6_gram369_checked

private def box27034_6_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram346_right.bind (run row27034Orientation.signs 4 0x50b3b430b120b310))).map Grid.toRows)
private def box27034_6_gram392_run0 : Option (Grid 12) := box27034_6_gram392_run0Rows.map Grid.ofRows
private theorem box27034_6_gram392_run0_eq : (box27034_6_gram346_right.bind (run row27034Orientation.signs 4 0x50b3b430b120b310)) = box27034_6_gram392_run0 := by decide +kernel

private theorem box27034_6_gram392_run : box27034_6_gram346_right.bind (run row27034Orientation.signs 4 0x50b3b430b120b310) = box27034_6_gram392_run0 :=
  box27034_6_gram392_run0_eq

private def box27034_6_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram392_run0 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram392_left : Option (Grid 12) := box27034_6_gram392_leftRows.map Grid.ofRows
private theorem box27034_6_gram392_left_eq : splitChild? row27034Orientation.signs box27034_6_gram392_run0 0 0 0 6 (66641564686244) false = box27034_6_gram392_left := by decide +kernel

private def box27034_6_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram392_run0 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram392_right : Option (Grid 12) := box27034_6_gram392_rightRows.map Grid.ofRows
private theorem box27034_6_gram392_right_eq : splitChild? row27034Orientation.signs box27034_6_gram392_run0 0 0 0 6 (66641564686244) true = box27034_6_gram392_right := by decide +kernel

private def box27034_6_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram392_left.bind (run row27034Orientation.signs 2 0x63b06140))).map Grid.toRows)
private def box27034_6_gram393_run0 : Option (Grid 12) := box27034_6_gram393_run0Rows.map Grid.ofRows
private theorem box27034_6_gram393_run0_eq : (box27034_6_gram392_left.bind (run row27034Orientation.signs 2 0x63b06140)) = box27034_6_gram393_run0 := by decide +kernel

private theorem box27034_6_gram393_run : box27034_6_gram392_left.bind (run row27034Orientation.signs 2 0x63b06140) = box27034_6_gram393_run0 :=
  box27034_6_gram393_run0_eq

private def box27034_6_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram393_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram393_left : Option (Grid 12) := box27034_6_gram393_leftRows.map Grid.ofRows
private theorem box27034_6_gram393_left_eq : splitChild? row27034Orientation.signs box27034_6_gram393_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram393_left := by decide +kernel

private def box27034_6_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram393_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram393_right : Option (Grid 12) := box27034_6_gram393_rightRows.map Grid.ofRows
private theorem box27034_6_gram393_right_eq : splitChild? row27034Orientation.signs box27034_6_gram393_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram393_right := by decide +kernel

private def box27034_6_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram393_left.bind (run row27034Orientation.signs 2 0x63946140))).map Grid.toRows)
private def box27034_6_gram394_run0 : Option (Grid 12) := box27034_6_gram394_run0Rows.map Grid.ofRows
private theorem box27034_6_gram394_run0_eq : (box27034_6_gram393_left.bind (run row27034Orientation.signs 2 0x63946140)) = box27034_6_gram394_run0 := by decide +kernel

private theorem box27034_6_gram394_run : box27034_6_gram393_left.bind (run row27034Orientation.signs 2 0x63946140) = box27034_6_gram394_run0 :=
  box27034_6_gram394_run0_eq

private def box27034_6_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram394_run0 0 0 0 11 (182723316141030) false).map Grid.toRows)
private def box27034_6_gram394_left : Option (Grid 12) := box27034_6_gram394_leftRows.map Grid.ofRows
private theorem box27034_6_gram394_left_eq : splitChild? row27034Orientation.signs box27034_6_gram394_run0 0 0 0 11 (182723316141030) false = box27034_6_gram394_left := by decide +kernel

private def box27034_6_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram394_run0 0 0 0 11 (182723316141030) true).map Grid.toRows)
private def box27034_6_gram394_right : Option (Grid 12) := box27034_6_gram394_rightRows.map Grid.ofRows
private theorem box27034_6_gram394_right_eq : splitChild? row27034Orientation.signs box27034_6_gram394_run0 0 0 0 11 (182723316141030) true = box27034_6_gram394_right := by decide +kernel

private def box27034_6_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram394_left.bind (run row27034Orientation.signs 13 0x936442318430321042b663b480b386b021b0b260b430b130b310))).map Grid.toRows)
private def box27034_6_gram395_run0 : Option (Grid 12) := box27034_6_gram395_run0Rows.map Grid.ofRows
private theorem box27034_6_gram395_run0_eq : (box27034_6_gram394_left.bind (run row27034Orientation.signs 13 0x936442318430321042b663b480b386b021b0b260b430b130b310)) = box27034_6_gram395_run0 := by decide +kernel

private theorem box27034_6_gram395_run : box27034_6_gram394_left.bind (run row27034Orientation.signs 13 0x936442318430321042b663b480b386b021b0b260b430b130b310) = box27034_6_gram395_run0 :=
  box27034_6_gram395_run0_eq

private def box27034_6_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram395_run0 0 0 0 6 (43352836386111) false).map Grid.toRows)
private def box27034_6_gram395_left : Option (Grid 12) := box27034_6_gram395_leftRows.map Grid.ofRows
private theorem box27034_6_gram395_left_eq : splitChild? row27034Orientation.signs box27034_6_gram395_run0 0 0 0 6 (43352836386111) false = box27034_6_gram395_left := by decide +kernel

private def box27034_6_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram395_run0 0 0 0 6 (43352836386111) true).map Grid.toRows)
private def box27034_6_gram395_right : Option (Grid 12) := box27034_6_gram395_rightRows.map Grid.ofRows
private theorem box27034_6_gram395_right_eq : splitChild? row27034Orientation.signs box27034_6_gram395_run0 0 0 0 6 (43352836386111) true = box27034_6_gram395_right := by decide +kernel

private def box27034_6_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram395_left.bind (run row27034Orientation.signs 30 0x98729842982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b42082b680b6b1659364b06286b065b063b06180b260))).map Grid.toRows)
private def box27034_6_gram396_run0 : Option (Grid 12) := box27034_6_gram396_run0Rows.map Grid.ofRows
private theorem box27034_6_gram396_run0_eq : (box27034_6_gram395_left.bind (run row27034Orientation.signs 30 0x98729842982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b42082b680b6b1659364b06286b065b063b06180b260)) = box27034_6_gram396_run0 := by decide +kernel

private theorem box27034_6_gram396_run : box27034_6_gram395_left.bind (run row27034Orientation.signs 30 0x98729842982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b42082b680b6b1659364b06286b065b063b06180b260) = box27034_6_gram396_run0 :=
  box27034_6_gram396_run0_eq

def box27034_6_gram396 : Tree 12 := .close 30 0x98729842982184608640214098b684b692b682b642b6b964b943914321b04280b46086408430b42082b680b6b1659364b06286b065b063b06180b260
private theorem box27034_6_gram396_checked : box27034_6_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram395_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram396_run (by decide +kernel)

private def box27034_6_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram395_right.bind (run row27034Orientation.signs 23 0x913093b6b396639493649064914390439182906221b0b14098b693b692b682b663b4b9649364b943b46086406340))).map Grid.toRows)
private def box27034_6_gram397_run0 : Option (Grid 12) := box27034_6_gram397_run0Rows.map Grid.ofRows
private theorem box27034_6_gram397_run0_eq : (box27034_6_gram395_right.bind (run row27034Orientation.signs 23 0x913093b6b396639493649064914390439182906221b0b14098b693b692b682b663b4b9649364b943b46086406340)) = box27034_6_gram397_run0 := by decide +kernel

private theorem box27034_6_gram397_run : box27034_6_gram395_right.bind (run row27034Orientation.signs 23 0x913093b6b396639493649064914390439182906221b0b14098b693b692b682b663b4b9649364b943b46086406340) = box27034_6_gram397_run0 :=
  box27034_6_gram397_run0_eq

def box27034_6_gram397 : Tree 12 := .close 23 0x913093b6b396639493649064914390439182906221b0b14098b693b692b682b663b4b9649364b943b46086406340
private theorem box27034_6_gram397_checked : box27034_6_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram395_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram397_run (by decide +kernel)

def box27034_6_gram395 : Tree 12 := .split 13 0x936442318430321042b663b480b386b021b0b260b430b130b310 0 6 (43352836386111) box27034_6_gram396 box27034_6_gram397
private theorem box27034_6_gram395_checked : box27034_6_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram394_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram395_run box27034_6_gram395_left_eq box27034_6_gram395_right_eq box27034_6_gram396_checked box27034_6_gram397_checked

private def box27034_6_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram394_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_6_gram398_run0 : Option (Grid 12) := box27034_6_gram398_run0Rows.map Grid.ofRows
private theorem box27034_6_gram398_run0_eq : (box27034_6_gram394_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_6_gram398_run0 := by decide +kernel

private theorem box27034_6_gram398_run : box27034_6_gram394_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_6_gram398_run0 :=
  box27034_6_gram398_run0_eq

def box27034_6_gram398 : Tree 12 := .close 1 0xb130
private theorem box27034_6_gram398_checked : box27034_6_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram394_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram398_run (by decide +kernel)

def box27034_6_gram394 : Tree 12 := .split 2 0x63946140 0 11 (182723316141030) box27034_6_gram395 box27034_6_gram398
private theorem box27034_6_gram394_checked : box27034_6_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram393_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram394_run box27034_6_gram394_left_eq box27034_6_gram394_right_eq box27034_6_gram395_checked box27034_6_gram398_checked

private def box27034_6_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram393_right.bind (run row27034Orientation.signs 6 0xb364b4636340631061436340))).map Grid.toRows)
private def box27034_6_gram399_run0 : Option (Grid 12) := box27034_6_gram399_run0Rows.map Grid.ofRows
private theorem box27034_6_gram399_run0_eq : (box27034_6_gram393_right.bind (run row27034Orientation.signs 6 0xb364b4636340631061436340)) = box27034_6_gram399_run0 := by decide +kernel

private theorem box27034_6_gram399_run : box27034_6_gram393_right.bind (run row27034Orientation.signs 6 0xb364b4636340631061436340) = box27034_6_gram399_run0 :=
  box27034_6_gram399_run0_eq

def box27034_6_gram399 : Tree 12 := .close 6 0xb364b4636340631061436340
private theorem box27034_6_gram399_checked : box27034_6_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram393_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram399_run (by decide +kernel)

def box27034_6_gram393 : Tree 12 := .split 2 0x63b06140 4 6 (-159796477886777) box27034_6_gram394 box27034_6_gram399
private theorem box27034_6_gram393_checked : box27034_6_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram392_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram393_run box27034_6_gram393_left_eq box27034_6_gram393_right_eq box27034_6_gram394_checked box27034_6_gram399_checked

private theorem box27034_6_gram400_run : box27034_6_gram392_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram392_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram392_right

private def box27034_6_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram392_right 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram400_left : Option (Grid 12) := box27034_6_gram400_leftRows.map Grid.ofRows
private theorem box27034_6_gram400_left_eq : splitChild? row27034Orientation.signs box27034_6_gram392_right 0 0 4 6 (-159796477886777) false = box27034_6_gram400_left := by decide +kernel

private def box27034_6_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram392_right 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram400_right : Option (Grid 12) := box27034_6_gram400_rightRows.map Grid.ofRows
private theorem box27034_6_gram400_right_eq : splitChild? row27034Orientation.signs box27034_6_gram392_right 0 0 4 6 (-159796477886777) true = box27034_6_gram400_right := by decide +kernel

private def box27034_6_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram400_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_6_gram401_run0 : Option (Grid 12) := box27034_6_gram401_run0Rows.map Grid.ofRows
private theorem box27034_6_gram401_run0_eq : (box27034_6_gram400_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_6_gram401_run0 := by decide +kernel

private theorem box27034_6_gram401_run : box27034_6_gram400_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_6_gram401_run0 :=
  box27034_6_gram401_run0_eq

private def box27034_6_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram401_run0 0 0 0 11 (182723316141030) false).map Grid.toRows)
private def box27034_6_gram401_left : Option (Grid 12) := box27034_6_gram401_leftRows.map Grid.ofRows
private theorem box27034_6_gram401_left_eq : splitChild? row27034Orientation.signs box27034_6_gram401_run0 0 0 0 11 (182723316141030) false = box27034_6_gram401_left := by decide +kernel

private def box27034_6_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram401_run0 0 0 0 11 (182723316141030) true).map Grid.toRows)
private def box27034_6_gram401_right : Option (Grid 12) := box27034_6_gram401_rightRows.map Grid.ofRows
private theorem box27034_6_gram401_right_eq : splitChild? row27034Orientation.signs box27034_6_gram401_run0 0 0 0 11 (182723316141030) true = box27034_6_gram401_right := by decide +kernel

private def box27034_6_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram401_left.bind (run row27034Orientation.signs 3 0xb430b130b310))).map Grid.toRows)
private def box27034_6_gram402_run0 : Option (Grid 12) := box27034_6_gram402_run0Rows.map Grid.ofRows
private theorem box27034_6_gram402_run0_eq : (box27034_6_gram401_left.bind (run row27034Orientation.signs 3 0xb430b130b310)) = box27034_6_gram402_run0 := by decide +kernel

private theorem box27034_6_gram402_run : box27034_6_gram401_left.bind (run row27034Orientation.signs 3 0xb430b130b310) = box27034_6_gram402_run0 :=
  box27034_6_gram402_run0_eq

private def box27034_6_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram402_run0 0 0 0 6 (89930292986377) false).map Grid.toRows)
private def box27034_6_gram402_left : Option (Grid 12) := box27034_6_gram402_leftRows.map Grid.ofRows
private theorem box27034_6_gram402_left_eq : splitChild? row27034Orientation.signs box27034_6_gram402_run0 0 0 0 6 (89930292986377) false = box27034_6_gram402_left := by decide +kernel

private def box27034_6_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram402_run0 0 0 0 6 (89930292986377) true).map Grid.toRows)
private def box27034_6_gram402_right : Option (Grid 12) := box27034_6_gram402_rightRows.map Grid.ofRows
private theorem box27034_6_gram402_right_eq : splitChild? row27034Orientation.signs box27034_6_gram402_run0 0 0 0 6 (89930292986377) true = box27034_6_gram402_right := by decide +kernel

private def box27034_6_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram402_left.bind (run row27034Orientation.signs 6 0xb396639493b663b4b943b460))).map Grid.toRows)
private def box27034_6_gram403_run0 : Option (Grid 12) := box27034_6_gram403_run0Rows.map Grid.ofRows
private theorem box27034_6_gram403_run0_eq : (box27034_6_gram402_left.bind (run row27034Orientation.signs 6 0xb396639493b663b4b943b460)) = box27034_6_gram403_run0 := by decide +kernel

private theorem box27034_6_gram403_run : box27034_6_gram402_left.bind (run row27034Orientation.signs 6 0xb396639493b663b4b943b460) = box27034_6_gram403_run0 :=
  box27034_6_gram403_run0_eq

def box27034_6_gram403 : Tree 12 := .close 6 0xb396639493b663b4b943b460
private theorem box27034_6_gram403_checked : box27034_6_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram402_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram403_run (by decide +kernel)

private def box27034_6_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram402_right.bind (run row27034Orientation.signs 23 0x429692b3b96342606420321093b463b4b964b462426064204260423121404231b410b310321021b0b12042b6b260))).map Grid.toRows)
private def box27034_6_gram404_run0 : Option (Grid 12) := box27034_6_gram404_run0Rows.map Grid.ofRows
private theorem box27034_6_gram404_run0_eq : (box27034_6_gram402_right.bind (run row27034Orientation.signs 23 0x429692b3b96342606420321093b463b4b964b462426064204260423121404231b410b310321021b0b12042b6b260)) = box27034_6_gram404_run0 := by decide +kernel

private theorem box27034_6_gram404_run : box27034_6_gram402_right.bind (run row27034Orientation.signs 23 0x429692b3b96342606420321093b463b4b964b462426064204260423121404231b410b310321021b0b12042b6b260) = box27034_6_gram404_run0 :=
  box27034_6_gram404_run0_eq

def box27034_6_gram404 : Tree 12 := .close 23 0x429692b3b96342606420321093b463b4b964b462426064204260423121404231b410b310321021b0b12042b6b260
private theorem box27034_6_gram404_checked : box27034_6_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram402_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram404_run (by decide +kernel)

def box27034_6_gram402 : Tree 12 := .split 3 0xb430b130b310 0 6 (89930292986377) box27034_6_gram403 box27034_6_gram404
private theorem box27034_6_gram402_checked : box27034_6_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram401_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram402_run box27034_6_gram402_left_eq box27034_6_gram402_right_eq box27034_6_gram403_checked box27034_6_gram404_checked

private def box27034_6_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram401_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_6_gram405_run0 : Option (Grid 12) := box27034_6_gram405_run0Rows.map Grid.ofRows
private theorem box27034_6_gram405_run0_eq : (box27034_6_gram401_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_6_gram405_run0 := by decide +kernel

private theorem box27034_6_gram405_run : box27034_6_gram401_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_6_gram405_run0 :=
  box27034_6_gram405_run0_eq

def box27034_6_gram405 : Tree 12 := .close 1 0xb130
private theorem box27034_6_gram405_checked : box27034_6_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram401_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram405_run (by decide +kernel)

def box27034_6_gram401 : Tree 12 := .split 3 0x936463946340 0 11 (182723316141030) box27034_6_gram402 box27034_6_gram405
private theorem box27034_6_gram401_checked : box27034_6_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram400_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram401_run box27034_6_gram401_left_eq box27034_6_gram401_right_eq box27034_6_gram402_checked box27034_6_gram405_checked

private theorem box27034_6_gram406_run : box27034_6_gram400_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram400_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram400_right

private def box27034_6_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram400_right 0 0 0 11 (182723316141030) false).map Grid.toRows)
private def box27034_6_gram406_left : Option (Grid 12) := box27034_6_gram406_leftRows.map Grid.ofRows
private theorem box27034_6_gram406_left_eq : splitChild? row27034Orientation.signs box27034_6_gram400_right 0 0 0 11 (182723316141030) false = box27034_6_gram406_left := by decide +kernel

private def box27034_6_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram400_right 0 0 0 11 (182723316141030) true).map Grid.toRows)
private def box27034_6_gram406_right : Option (Grid 12) := box27034_6_gram406_rightRows.map Grid.ofRows
private theorem box27034_6_gram406_right_eq : splitChild? row27034Orientation.signs box27034_6_gram400_right 0 0 0 11 (182723316141030) true = box27034_6_gram406_right := by decide +kernel

private def box27034_6_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram406_left.bind (run row27034Orientation.signs 11 0x5041546050b665b36540541063b465b054b0b460b310))).map Grid.toRows)
private def box27034_6_gram407_run0 : Option (Grid 12) := box27034_6_gram407_run0Rows.map Grid.ofRows
private theorem box27034_6_gram407_run0_eq : (box27034_6_gram406_left.bind (run row27034Orientation.signs 11 0x5041546050b665b36540541063b465b054b0b460b310)) = box27034_6_gram407_run0 := by decide +kernel

private theorem box27034_6_gram407_run : box27034_6_gram406_left.bind (run row27034Orientation.signs 11 0x5041546050b665b36540541063b465b054b0b460b310) = box27034_6_gram407_run0 :=
  box27034_6_gram407_run0_eq

def box27034_6_gram407 : Tree 12 := .close 11 0x5041546050b665b36540541063b465b054b0b460b310
private theorem box27034_6_gram407_checked : box27034_6_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram406_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram407_run (by decide +kernel)

private def box27034_6_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram406_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_6_gram408_run0 : Option (Grid 12) := box27034_6_gram408_run0Rows.map Grid.ofRows
private theorem box27034_6_gram408_run0_eq : (box27034_6_gram406_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_6_gram408_run0 := by decide +kernel

private theorem box27034_6_gram408_run : box27034_6_gram406_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_6_gram408_run0 :=
  box27034_6_gram408_run0_eq

def box27034_6_gram408 : Tree 12 := .close 1 0xb130
private theorem box27034_6_gram408_checked : box27034_6_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram406_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram408_run (by decide +kernel)

def box27034_6_gram406 : Tree 12 := .split 0 0x0 0 11 (182723316141030) box27034_6_gram407 box27034_6_gram408
private theorem box27034_6_gram406_checked : box27034_6_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram400_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram406_run box27034_6_gram406_left_eq box27034_6_gram406_right_eq box27034_6_gram407_checked box27034_6_gram408_checked

def box27034_6_gram400 : Tree 12 := .split 0 0x0 4 6 (-159796477886777) box27034_6_gram401 box27034_6_gram406
private theorem box27034_6_gram400_checked : box27034_6_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram392_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram400_run box27034_6_gram400_left_eq box27034_6_gram400_right_eq box27034_6_gram401_checked box27034_6_gram406_checked

def box27034_6_gram392 : Tree 12 := .split 4 0x50b3b430b120b310 0 6 (66641564686244) box27034_6_gram393 box27034_6_gram400
private theorem box27034_6_gram392_checked : box27034_6_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram346_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram392_run box27034_6_gram392_left_eq box27034_6_gram392_right_eq box27034_6_gram393_checked box27034_6_gram400_checked

def box27034_6_gram346 : Tree 12 := .split 1 0x6394 0 11 (159072697795018) box27034_6_gram347 box27034_6_gram392
private theorem box27034_6_gram346_checked : box27034_6_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram345_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram346_run box27034_6_gram346_left_eq box27034_6_gram346_right_eq box27034_6_gram347_checked box27034_6_gram392_checked

private theorem box27034_6_gram409_run : box27034_6_gram345_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram345_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram345_right

private def box27034_6_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram345_right 0 0 0 11 (159072697795018) false).map Grid.toRows)
private def box27034_6_gram409_left : Option (Grid 12) := box27034_6_gram409_leftRows.map Grid.ofRows
private theorem box27034_6_gram409_left_eq : splitChild? row27034Orientation.signs box27034_6_gram345_right 0 0 0 11 (159072697795018) false = box27034_6_gram409_left := by decide +kernel

private def box27034_6_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram345_right 0 0 0 11 (159072697795018) true).map Grid.toRows)
private def box27034_6_gram409_right : Option (Grid 12) := box27034_6_gram409_rightRows.map Grid.ofRows
private theorem box27034_6_gram409_right_eq : splitChild? row27034Orientation.signs box27034_6_gram345_right 0 0 0 11 (159072697795018) true = box27034_6_gram409_right := by decide +kernel

private def box27034_6_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram409_left.bind (run row27034Orientation.signs 3 0x61b0b430b310))).map Grid.toRows)
private def box27034_6_gram410_run0 : Option (Grid 12) := box27034_6_gram410_run0Rows.map Grid.ofRows
private theorem box27034_6_gram410_run0_eq : (box27034_6_gram409_left.bind (run row27034Orientation.signs 3 0x61b0b430b310)) = box27034_6_gram410_run0 := by decide +kernel

private theorem box27034_6_gram410_run : box27034_6_gram409_left.bind (run row27034Orientation.signs 3 0x61b0b430b310) = box27034_6_gram410_run0 :=
  box27034_6_gram410_run0_eq

private def box27034_6_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram410_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram410_left : Option (Grid 12) := box27034_6_gram410_leftRows.map Grid.ofRows
private theorem box27034_6_gram410_left_eq : splitChild? row27034Orientation.signs box27034_6_gram410_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram410_left := by decide +kernel

private def box27034_6_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram410_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram410_right : Option (Grid 12) := box27034_6_gram410_rightRows.map Grid.ofRows
private theorem box27034_6_gram410_right_eq : splitChild? row27034Orientation.signs box27034_6_gram410_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram410_right := by decide +kernel

private theorem box27034_6_gram411_run : box27034_6_gram410_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram410_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram410_left

private def box27034_6_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram410_left 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box27034_6_gram411_left : Option (Grid 12) := box27034_6_gram411_leftRows.map Grid.ofRows
private theorem box27034_6_gram411_left_eq : splitChild? row27034Orientation.signs box27034_6_gram410_left 0 0 0 6 (66641564686244) false = box27034_6_gram411_left := by decide +kernel

private def box27034_6_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram410_left 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box27034_6_gram411_right : Option (Grid 12) := box27034_6_gram411_rightRows.map Grid.ofRows
private theorem box27034_6_gram411_right_eq : splitChild? row27034Orientation.signs box27034_6_gram410_left 0 0 0 6 (66641564686244) true = box27034_6_gram411_right := by decide +kernel

private def box27034_6_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram411_left.bind (run row27034Orientation.signs 12 0x6041643161b0b1606340b140631063b46143b46063406320))).map Grid.toRows)
private def box27034_6_gram412_run0 : Option (Grid 12) := box27034_6_gram412_run0Rows.map Grid.ofRows
private theorem box27034_6_gram412_run0_eq : (box27034_6_gram411_left.bind (run row27034Orientation.signs 12 0x6041643161b0b1606340b140631063b46143b46063406320)) = box27034_6_gram412_run0 := by decide +kernel

private theorem box27034_6_gram412_run : box27034_6_gram411_left.bind (run row27034Orientation.signs 12 0x6041643161b0b1606340b140631063b46143b46063406320) = box27034_6_gram412_run0 :=
  box27034_6_gram412_run0_eq

def box27034_6_gram412 : Tree 12 := .close 12 0x6041643161b0b1606340b140631063b46143b46063406320
private theorem box27034_6_gram412_checked : box27034_6_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram411_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram412_run (by decide +kernel)

private def box27034_6_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram411_right.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340))).map Grid.toRows)
private def box27034_6_gram413_run0 : Option (Grid 12) := box27034_6_gram413_run0Rows.map Grid.ofRows
private theorem box27034_6_gram413_run0_eq : (box27034_6_gram411_right.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340)) = box27034_6_gram413_run0 := by decide +kernel

private theorem box27034_6_gram413_run : box27034_6_gram411_right.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340) = box27034_6_gram413_run0 :=
  box27034_6_gram413_run0_eq

def box27034_6_gram413 : Tree 12 := .close 7 0x61436341614061b0b140b4606340
private theorem box27034_6_gram413_checked : box27034_6_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram411_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram413_run (by decide +kernel)

def box27034_6_gram411 : Tree 12 := .split 0 0x0 0 6 (66641564686244) box27034_6_gram412 box27034_6_gram413
private theorem box27034_6_gram411_checked : box27034_6_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram410_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram411_run box27034_6_gram411_left_eq box27034_6_gram411_right_eq box27034_6_gram412_checked box27034_6_gram413_checked

private def box27034_6_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram410_right.bind (run row27034Orientation.signs 9 0xb463634161b06340b14063106143b4606340))).map Grid.toRows)
private def box27034_6_gram414_run0 : Option (Grid 12) := box27034_6_gram414_run0Rows.map Grid.ofRows
private theorem box27034_6_gram414_run0_eq : (box27034_6_gram410_right.bind (run row27034Orientation.signs 9 0xb463634161b06340b14063106143b4606340)) = box27034_6_gram414_run0 := by decide +kernel

private theorem box27034_6_gram414_run : box27034_6_gram410_right.bind (run row27034Orientation.signs 9 0xb463634161b06340b14063106143b4606340) = box27034_6_gram414_run0 :=
  box27034_6_gram414_run0_eq

def box27034_6_gram414 : Tree 12 := .close 9 0xb463634161b06340b14063106143b4606340
private theorem box27034_6_gram414_checked : box27034_6_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram410_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram414_run (by decide +kernel)

def box27034_6_gram410 : Tree 12 := .split 3 0x61b0b430b310 4 6 (-66641564686245) box27034_6_gram411 box27034_6_gram414
private theorem box27034_6_gram410_checked : box27034_6_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram409_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram410_run box27034_6_gram410_left_eq box27034_6_gram410_right_eq box27034_6_gram411_checked box27034_6_gram414_checked

private def box27034_6_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram409_right.bind (run row27034Orientation.signs 7 0x843080b3b31063b0b260b430b120))).map Grid.toRows)
private def box27034_6_gram415_run0 : Option (Grid 12) := box27034_6_gram415_run0Rows.map Grid.ofRows
private theorem box27034_6_gram415_run0_eq : (box27034_6_gram409_right.bind (run row27034Orientation.signs 7 0x843080b3b31063b0b260b430b120)) = box27034_6_gram415_run0 := by decide +kernel

private theorem box27034_6_gram415_run : box27034_6_gram409_right.bind (run row27034Orientation.signs 7 0x843080b3b31063b0b260b430b120) = box27034_6_gram415_run0 :=
  box27034_6_gram415_run0_eq

private def box27034_6_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram415_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box27034_6_gram415_left : Option (Grid 12) := box27034_6_gram415_leftRows.map Grid.ofRows
private theorem box27034_6_gram415_left_eq : splitChild? row27034Orientation.signs box27034_6_gram415_run0 0 0 4 6 (-66641564686245) false = box27034_6_gram415_left := by decide +kernel

private def box27034_6_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram415_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box27034_6_gram415_right : Option (Grid 12) := box27034_6_gram415_rightRows.map Grid.ofRows
private theorem box27034_6_gram415_right_eq : splitChild? row27034Orientation.signs box27034_6_gram415_run0 0 0 4 6 (-66641564686245) true = box27034_6_gram415_right := by decide +kernel

private def box27034_6_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram415_left.bind (run row27034Orientation.signs 15 0x432121402130321042b632b663b4b463214042b663b4b46363b863b48640))).map Grid.toRows)
private def box27034_6_gram416_run0 : Option (Grid 12) := box27034_6_gram416_run0Rows.map Grid.ofRows
private theorem box27034_6_gram416_run0_eq : (box27034_6_gram415_left.bind (run row27034Orientation.signs 15 0x432121402130321042b632b663b4b463214042b663b4b46363b863b48640)) = box27034_6_gram416_run0 := by decide +kernel

private theorem box27034_6_gram416_run : box27034_6_gram415_left.bind (run row27034Orientation.signs 15 0x432121402130321042b632b663b4b463214042b663b4b46363b863b48640) = box27034_6_gram416_run0 :=
  box27034_6_gram416_run0_eq

def box27034_6_gram416 : Tree 12 := .close 15 0x432121402130321042b632b663b4b463214042b663b4b46363b863b48640
private theorem box27034_6_gram416_checked : box27034_6_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram415_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram416_run (by decide +kernel)

private def box27034_6_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram415_right.bind (run row27034Orientation.signs 6 0x63b863b4b364b46386406340))).map Grid.toRows)
private def box27034_6_gram417_run0 : Option (Grid 12) := box27034_6_gram417_run0Rows.map Grid.ofRows
private theorem box27034_6_gram417_run0_eq : (box27034_6_gram415_right.bind (run row27034Orientation.signs 6 0x63b863b4b364b46386406340)) = box27034_6_gram417_run0 := by decide +kernel

private theorem box27034_6_gram417_run : box27034_6_gram415_right.bind (run row27034Orientation.signs 6 0x63b863b4b364b46386406340) = box27034_6_gram417_run0 :=
  box27034_6_gram417_run0_eq

def box27034_6_gram417 : Tree 12 := .close 6 0x63b863b4b364b46386406340
private theorem box27034_6_gram417_checked : box27034_6_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram415_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram417_run (by decide +kernel)

def box27034_6_gram415 : Tree 12 := .split 7 0x843080b3b31063b0b260b430b120 4 6 (-66641564686245) box27034_6_gram416 box27034_6_gram417
private theorem box27034_6_gram415_checked : box27034_6_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram409_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram415_run box27034_6_gram415_left_eq box27034_6_gram415_right_eq box27034_6_gram416_checked box27034_6_gram417_checked

def box27034_6_gram409 : Tree 12 := .split 0 0x0 0 11 (159072697795018) box27034_6_gram410 box27034_6_gram415
private theorem box27034_6_gram409_checked : box27034_6_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram345_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram409_run box27034_6_gram409_left_eq box27034_6_gram409_right_eq box27034_6_gram410_checked box27034_6_gram415_checked

def box27034_6_gram345 : Tree 12 := .split 1 0x6320 4 6 (-113219021286511) box27034_6_gram346 box27034_6_gram409
theorem box27034_6_gram345_checked : box27034_6_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram344_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram345_run box27034_6_gram345_left_eq box27034_6_gram345_right_eq box27034_6_gram346_checked box27034_6_gram409_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
