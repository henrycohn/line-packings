module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_8_gram353_run : box27034_8_gram352_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram352_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram352_left

private def box27034_8_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram352_left 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box27034_8_gram353_left : Option (Grid 12) := box27034_8_gram353_leftRows.map Grid.ofRows
private theorem box27034_8_gram353_left_eq : splitChild? row27034Orientation.signs box27034_8_gram352_left 0 0 4 6 (-114671920349500) false = box27034_8_gram353_left := by decide +kernel

private def box27034_8_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram352_left 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box27034_8_gram353_right : Option (Grid 12) := box27034_8_gram353_rightRows.map Grid.ofRows
private theorem box27034_8_gram353_right_eq : splitChild? row27034Orientation.signs box27034_8_gram352_left 0 0 4 6 (-114671920349500) true = box27034_8_gram353_right := by decide +kernel

private def box27034_8_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram353_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_8_gram354_run0 : Option (Grid 12) := box27034_8_gram354_run0Rows.map Grid.ofRows
private theorem box27034_8_gram354_run0_eq : (box27034_8_gram353_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_8_gram354_run0 := by decide +kernel

private theorem box27034_8_gram354_run : box27034_8_gram353_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_8_gram354_run0 :=
  box27034_8_gram354_run0_eq

private def box27034_8_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram354_run0 0 0 0 11 (160014801029818) false).map Grid.toRows)
private def box27034_8_gram354_left : Option (Grid 12) := box27034_8_gram354_leftRows.map Grid.ofRows
private theorem box27034_8_gram354_left_eq : splitChild? row27034Orientation.signs box27034_8_gram354_run0 0 0 0 11 (160014801029818) false = box27034_8_gram354_left := by decide +kernel

private def box27034_8_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram354_run0 0 0 0 11 (160014801029818) true).map Grid.toRows)
private def box27034_8_gram354_right : Option (Grid 12) := box27034_8_gram354_rightRows.map Grid.ofRows
private theorem box27034_8_gram354_right_eq : splitChild? row27034Orientation.signs box27034_8_gram354_run0 0 0 0 11 (160014801029818) true = box27034_8_gram354_right := by decide +kernel

private theorem box27034_8_gram355_run : box27034_8_gram354_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram354_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram354_left

private def box27034_8_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram354_left 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box27034_8_gram355_left : Option (Grid 12) := box27034_8_gram355_leftRows.map Grid.ofRows
private theorem box27034_8_gram355_left_eq : splitChild? row27034Orientation.signs box27034_8_gram354_left 0 0 0 6 (68451477373796) false = box27034_8_gram355_left := by decide +kernel

private def box27034_8_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram354_left 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box27034_8_gram355_right : Option (Grid 12) := box27034_8_gram355_rightRows.map Grid.ofRows
private theorem box27034_8_gram355_right_eq : splitChild? row27034Orientation.signs box27034_8_gram354_left 0 0 0 6 (68451477373796) true = box27034_8_gram355_right := by decide +kernel

private theorem box27034_8_gram356_run : box27034_8_gram355_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram355_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram355_left

private def box27034_8_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram355_left 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram356_left : Option (Grid 12) := box27034_8_gram356_leftRows.map Grid.ofRows
private theorem box27034_8_gram356_left_eq : splitChild? row27034Orientation.signs box27034_8_gram355_left 0 0 4 6 (-160892363325204) false = box27034_8_gram356_left := by decide +kernel

private def box27034_8_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram355_left 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram356_right : Option (Grid 12) := box27034_8_gram356_rightRows.map Grid.ofRows
private theorem box27034_8_gram356_right_eq : splitChild? row27034Orientation.signs box27034_8_gram355_left 0 0 4 6 (-160892363325204) true = box27034_8_gram356_right := by decide +kernel

private def box27034_8_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram356_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_8_gram357_run0 : Option (Grid 12) := box27034_8_gram357_run0Rows.map Grid.ofRows
private theorem box27034_8_gram357_run0_eq : (box27034_8_gram356_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_8_gram357_run0 := by decide +kernel

private theorem box27034_8_gram357_run : box27034_8_gram356_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_8_gram357_run0 :=
  box27034_8_gram357_run0_eq

private def box27034_8_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram357_run0 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram357_left : Option (Grid 12) := box27034_8_gram357_leftRows.map Grid.ofRows
private theorem box27034_8_gram357_left_eq : splitChild? row27034Orientation.signs box27034_8_gram357_run0 0 0 0 11 (136465798394273) false = box27034_8_gram357_left := by decide +kernel

private def box27034_8_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram357_run0 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram357_right : Option (Grid 12) := box27034_8_gram357_rightRows.map Grid.ofRows
private theorem box27034_8_gram357_right_eq : splitChild? row27034Orientation.signs box27034_8_gram357_run0 0 0 0 11 (136465798394273) true = box27034_8_gram357_right := by decide +kernel

private def box27034_8_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram357_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_8_gram358_run0 : Option (Grid 12) := box27034_8_gram358_run0Rows.map Grid.ofRows
private theorem box27034_8_gram358_run0_eq : (box27034_8_gram357_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_8_gram358_run0 := by decide +kernel

private theorem box27034_8_gram358_run : box27034_8_gram357_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_8_gram358_run0 :=
  box27034_8_gram358_run0_eq

private def box27034_8_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram358_run0 0 0 0 6 (45341255885944) false).map Grid.toRows)
private def box27034_8_gram358_left : Option (Grid 12) := box27034_8_gram358_leftRows.map Grid.ofRows
private theorem box27034_8_gram358_left_eq : splitChild? row27034Orientation.signs box27034_8_gram358_run0 0 0 0 6 (45341255885944) false = box27034_8_gram358_left := by decide +kernel

private def box27034_8_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram358_run0 0 0 0 6 (45341255885944) true).map Grid.toRows)
private def box27034_8_gram358_right : Option (Grid 12) := box27034_8_gram358_rightRows.map Grid.ofRows
private theorem box27034_8_gram358_right_eq : splitChild? row27034Orientation.signs box27034_8_gram358_run0 0 0 0 6 (45341255885944) true = box27034_8_gram358_right := by decide +kernel

private def box27034_8_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram358_left.bind (run row27034Orientation.signs 11 0x50b665b050b69043906265b092b650b69364b2606340))).map Grid.toRows)
private def box27034_8_gram359_run0 : Option (Grid 12) := box27034_8_gram359_run0Rows.map Grid.ofRows
private theorem box27034_8_gram359_run0_eq : (box27034_8_gram358_left.bind (run row27034Orientation.signs 11 0x50b665b050b69043906265b092b650b69364b2606340)) = box27034_8_gram359_run0 := by decide +kernel

private theorem box27034_8_gram359_run : box27034_8_gram358_left.bind (run row27034Orientation.signs 11 0x50b665b050b69043906265b092b650b69364b2606340) = box27034_8_gram359_run0 :=
  box27034_8_gram359_run0_eq

private def box27034_8_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram359_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram359_left : Option (Grid 12) := box27034_8_gram359_leftRows.map Grid.ofRows
private theorem box27034_8_gram359_left_eq : splitChild? row27034Orientation.signs box27034_8_gram359_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram359_left := by decide +kernel

private def box27034_8_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram359_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram359_right : Option (Grid 12) := box27034_8_gram359_rightRows.map Grid.ofRows
private theorem box27034_8_gram359_right_eq : splitChild? row27034Orientation.signs box27034_8_gram359_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram359_right := by decide +kernel

private def box27034_8_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram359_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_8_gram360_run0 : Option (Grid 12) := box27034_8_gram360_run0Rows.map Grid.ofRows
private theorem box27034_8_gram360_run0_eq : (box27034_8_gram359_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_8_gram360_run0 := by decide +kernel

private theorem box27034_8_gram360_run : box27034_8_gram359_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_8_gram360_run0 :=
  box27034_8_gram360_run0_eq

def box27034_8_gram360 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_8_gram360_checked : box27034_8_gram360.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram359_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram360_run (by decide +kernel)

private def box27034_8_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram359_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460))).map Grid.toRows)
private def box27034_8_gram361_run0 : Option (Grid 12) := box27034_8_gram361_run0Rows.map Grid.ofRows
private theorem box27034_8_gram361_run0_eq : (box27034_8_gram359_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460)) = box27034_8_gram361_run0 := by decide +kernel

private theorem box27034_8_gram361_run : box27034_8_gram359_right.bind (run row27034Orientation.signs 5 0x6054504154b0b4605460) = box27034_8_gram361_run0 :=
  box27034_8_gram361_run0_eq

def box27034_8_gram361 : Tree 12 := .close 5 0x6054504154b0b4605460
private theorem box27034_8_gram361_checked : box27034_8_gram361.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram359_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram361_run (by decide +kernel)

def box27034_8_gram359 : Tree 12 := .split 11 0x50b665b050b69043906265b092b650b69364b2606340 4 6 (-184002584813056) box27034_8_gram360 box27034_8_gram361
private theorem box27034_8_gram359_checked : box27034_8_gram359.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram358_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram359_run box27034_8_gram359_left_eq box27034_8_gram359_right_eq box27034_8_gram360_checked box27034_8_gram361_checked

private def box27034_8_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram358_right.bind (run row27034Orientation.signs 26 0xb16561b0b16561b021b0b16561b0b16561b0b16561b0b16565b061b050b6b16561b0b16561b0b16565b061b042b650b665b0b260))).map Grid.toRows)
private def box27034_8_gram362_run0 : Option (Grid 12) := box27034_8_gram362_run0Rows.map Grid.ofRows
private theorem box27034_8_gram362_run0_eq : (box27034_8_gram358_right.bind (run row27034Orientation.signs 26 0xb16561b0b16561b021b0b16561b0b16561b0b16561b0b16565b061b050b6b16561b0b16561b0b16565b061b042b650b665b0b260)) = box27034_8_gram362_run0 := by decide +kernel

private theorem box27034_8_gram362_run : box27034_8_gram358_right.bind (run row27034Orientation.signs 26 0xb16561b0b16561b021b0b16561b0b16561b0b16561b0b16565b061b050b6b16561b0b16561b0b16565b061b042b650b665b0b260) = box27034_8_gram362_run0 :=
  box27034_8_gram362_run0_eq

private def box27034_8_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram362_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram362_left : Option (Grid 12) := box27034_8_gram362_leftRows.map Grid.ofRows
private theorem box27034_8_gram362_left_eq : splitChild? row27034Orientation.signs box27034_8_gram362_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram362_left := by decide +kernel

private def box27034_8_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram362_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram362_right : Option (Grid 12) := box27034_8_gram362_rightRows.map Grid.ofRows
private theorem box27034_8_gram362_right_eq : splitChild? row27034Orientation.signs box27034_8_gram362_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram362_right := by decide +kernel

private def box27034_8_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram362_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210))).map Grid.toRows)
private def box27034_8_gram363_run0 : Option (Grid 12) := box27034_8_gram363_run0Rows.map Grid.ofRows
private theorem box27034_8_gram363_run0_eq : (box27034_8_gram362_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210)) = box27034_8_gram363_run0 := by decide +kernel

private theorem box27034_8_gram363_run : box27034_8_gram362_left.bind (run row27034Orientation.signs 13 0x403232414231426032606340214042b6b4966394423121b03210) = box27034_8_gram363_run0 :=
  box27034_8_gram363_run0_eq

def box27034_8_gram363 : Tree 12 := .close 13 0x403232414231426032606340214042b6b4966394423121b03210
private theorem box27034_8_gram363_checked : box27034_8_gram363.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram362_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram363_run (by decide +kernel)

private def box27034_8_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram362_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_8_gram364_run0 : Option (Grid 12) := box27034_8_gram364_run0Rows.map Grid.ofRows
private theorem box27034_8_gram364_run0_eq : (box27034_8_gram362_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_8_gram364_run0 := by decide +kernel

private theorem box27034_8_gram364_run : box27034_8_gram362_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_8_gram364_run0 :=
  box27034_8_gram364_run0_eq

def box27034_8_gram364 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_8_gram364_checked : box27034_8_gram364.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram362_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram364_run (by decide +kernel)

def box27034_8_gram362 : Tree 12 := .split 26 0xb16561b0b16561b021b0b16561b0b16561b0b16561b0b16565b061b050b6b16561b0b16561b0b16565b061b042b650b665b0b260 4 6 (-184002584813056) box27034_8_gram363 box27034_8_gram364
private theorem box27034_8_gram362_checked : box27034_8_gram362.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram358_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram362_run box27034_8_gram362_left_eq box27034_8_gram362_right_eq box27034_8_gram363_checked box27034_8_gram364_checked

def box27034_8_gram358 : Tree 12 := .split 1 0xb310 0 6 (45341255885944) box27034_8_gram359 box27034_8_gram362
private theorem box27034_8_gram358_checked : box27034_8_gram358.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram357_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram358_run box27034_8_gram358_left_eq box27034_8_gram358_right_eq box27034_8_gram359_checked box27034_8_gram362_checked

private def box27034_8_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram357_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_8_gram365_run0 : Option (Grid 12) := box27034_8_gram365_run0Rows.map Grid.ofRows
private theorem box27034_8_gram365_run0_eq : (box27034_8_gram357_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_8_gram365_run0 := by decide +kernel

private theorem box27034_8_gram365_run : box27034_8_gram357_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_8_gram365_run0 :=
  box27034_8_gram365_run0_eq

private def box27034_8_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram365_run0 0 0 0 6 (45341255885944) false).map Grid.toRows)
private def box27034_8_gram365_left : Option (Grid 12) := box27034_8_gram365_leftRows.map Grid.ofRows
private theorem box27034_8_gram365_left_eq : splitChild? row27034Orientation.signs box27034_8_gram365_run0 0 0 0 6 (45341255885944) false = box27034_8_gram365_left := by decide +kernel

private def box27034_8_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram365_run0 0 0 0 6 (45341255885944) true).map Grid.toRows)
private def box27034_8_gram365_right : Option (Grid 12) := box27034_8_gram365_rightRows.map Grid.ofRows
private theorem box27034_8_gram365_right_eq : splitChild? row27034Orientation.signs box27034_8_gram365_run0 0 0 0 6 (45341255885944) true = box27034_8_gram365_right := by decide +kernel

private def box27034_8_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram365_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340))).map Grid.toRows)
private def box27034_8_gram366_run0 : Option (Grid 12) := box27034_8_gram366_run0Rows.map Grid.ofRows
private theorem box27034_8_gram366_run0_eq : (box27034_8_gram365_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340)) = box27034_8_gram366_run0 := by decide +kernel

private theorem box27034_8_gram366_run : box27034_8_gram365_left.bind (run row27034Orientation.signs 6 0x9043906292b69364b2606340) = box27034_8_gram366_run0 :=
  box27034_8_gram366_run0_eq

private def box27034_8_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram366_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram366_left : Option (Grid 12) := box27034_8_gram366_leftRows.map Grid.ofRows
private theorem box27034_8_gram366_left_eq : splitChild? row27034Orientation.signs box27034_8_gram366_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram366_left := by decide +kernel

private def box27034_8_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram366_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram366_right : Option (Grid 12) := box27034_8_gram366_rightRows.map Grid.ofRows
private theorem box27034_8_gram366_right_eq : splitChild? row27034Orientation.signs box27034_8_gram366_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram366_right := by decide +kernel

private def box27034_8_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram366_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064))).map Grid.toRows)
private def box27034_8_gram367_run0 : Option (Grid 12) := box27034_8_gram367_run0Rows.map Grid.ofRows
private theorem box27034_8_gram367_run0_eq : (box27034_8_gram366_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064)) = box27034_8_gram367_run0 := by decide +kernel

private theorem box27034_8_gram367_run : box27034_8_gram366_left.bind (run row27034Orientation.signs 7 0x9031936063409140639493649064) = box27034_8_gram367_run0 :=
  box27034_8_gram367_run0_eq

def box27034_8_gram367 : Tree 12 := .close 7 0x9031936063409140639493649064
private theorem box27034_8_gram367_checked : box27034_8_gram367.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram366_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram367_run (by decide +kernel)

private def box27034_8_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram366_right.bind (run row27034Orientation.signs 2 0xb364b460))).map Grid.toRows)
private def box27034_8_gram368_run0 : Option (Grid 12) := box27034_8_gram368_run0Rows.map Grid.ofRows
private theorem box27034_8_gram368_run0_eq : (box27034_8_gram366_right.bind (run row27034Orientation.signs 2 0xb364b460)) = box27034_8_gram368_run0 := by decide +kernel

private theorem box27034_8_gram368_run : box27034_8_gram366_right.bind (run row27034Orientation.signs 2 0xb364b460) = box27034_8_gram368_run0 :=
  box27034_8_gram368_run0_eq

def box27034_8_gram368 : Tree 12 := .close 2 0xb364b460
private theorem box27034_8_gram368_checked : box27034_8_gram368.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram366_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram368_run (by decide +kernel)

def box27034_8_gram366 : Tree 12 := .split 6 0x9043906292b69364b2606340 4 6 (-184002584813056) box27034_8_gram367 box27034_8_gram368
private theorem box27034_8_gram366_checked : box27034_8_gram366.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram365_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram366_run box27034_8_gram366_left_eq box27034_8_gram366_right_eq box27034_8_gram367_checked box27034_8_gram368_checked

private theorem box27034_8_gram369_run : box27034_8_gram365_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram365_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram365_right

private def box27034_8_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram365_right 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram369_left : Option (Grid 12) := box27034_8_gram369_leftRows.map Grid.ofRows
private theorem box27034_8_gram369_left_eq : splitChild? row27034Orientation.signs box27034_8_gram365_right 0 0 4 6 (-184002584813056) false = box27034_8_gram369_left := by decide +kernel

private def box27034_8_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram365_right 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram369_right : Option (Grid 12) := box27034_8_gram369_rightRows.map Grid.ofRows
private theorem box27034_8_gram369_right_eq : splitChild? row27034Orientation.signs box27034_8_gram365_right 0 0 4 6 (-184002584813056) true = box27034_8_gram369_right := by decide +kernel

private def box27034_8_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram369_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394))).map Grid.toRows)
private def box27034_8_gram370_run0 : Option (Grid 12) := box27034_8_gram370_run0Rows.map Grid.ofRows
private theorem box27034_8_gram370_run0_eq : (box27034_8_gram369_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394)) = box27034_8_gram370_run0 := by decide +kernel

private theorem box27034_8_gram370_run : box27034_8_gram369_left.bind (run row27034Orientation.signs 5 0xb463b4606340b4966394) = box27034_8_gram370_run0 :=
  box27034_8_gram370_run0_eq

def box27034_8_gram370 : Tree 12 := .close 5 0xb463b4606340b4966394
private theorem box27034_8_gram370_checked : box27034_8_gram370.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram369_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram370_run (by decide +kernel)

private def box27034_8_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram369_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_8_gram371_run0 : Option (Grid 12) := box27034_8_gram371_run0Rows.map Grid.ofRows
private theorem box27034_8_gram371_run0_eq : (box27034_8_gram369_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_8_gram371_run0 := by decide +kernel

private theorem box27034_8_gram371_run : box27034_8_gram369_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_8_gram371_run0 :=
  box27034_8_gram371_run0_eq

def box27034_8_gram371 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_8_gram371_checked : box27034_8_gram371.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram369_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram371_run (by decide +kernel)

def box27034_8_gram369 : Tree 12 := .split 0 0x0 4 6 (-184002584813056) box27034_8_gram370 box27034_8_gram371
private theorem box27034_8_gram369_checked : box27034_8_gram369.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram365_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram369_run box27034_8_gram369_left_eq box27034_8_gram369_right_eq box27034_8_gram370_checked box27034_8_gram371_checked

def box27034_8_gram365 : Tree 12 := .split 1 0xb310 0 6 (45341255885944) box27034_8_gram366 box27034_8_gram369
private theorem box27034_8_gram365_checked : box27034_8_gram365.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram357_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram365_run box27034_8_gram365_left_eq box27034_8_gram365_right_eq box27034_8_gram366_checked box27034_8_gram369_checked

def box27034_8_gram357 : Tree 12 := .split 2 0xb4966394 0 11 (136465798394273) box27034_8_gram358 box27034_8_gram365
private theorem box27034_8_gram357_checked : box27034_8_gram357.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram356_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram357_run box27034_8_gram357_left_eq box27034_8_gram357_right_eq box27034_8_gram358_checked box27034_8_gram365_checked

private theorem box27034_8_gram372_run : box27034_8_gram356_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram356_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram356_right

private def box27034_8_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram356_right 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram372_left : Option (Grid 12) := box27034_8_gram372_leftRows.map Grid.ofRows
private theorem box27034_8_gram372_left_eq : splitChild? row27034Orientation.signs box27034_8_gram356_right 0 0 0 11 (136465798394273) false = box27034_8_gram372_left := by decide +kernel

private def box27034_8_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram356_right 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram372_right : Option (Grid 12) := box27034_8_gram372_rightRows.map Grid.ofRows
private theorem box27034_8_gram372_right_eq : splitChild? row27034Orientation.signs box27034_8_gram356_right 0 0 0 11 (136465798394273) true = box27034_8_gram372_right := by decide +kernel

private def box27034_8_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram372_left.bind (run row27034Orientation.signs 2 0xb430b130))).map Grid.toRows)
private def box27034_8_gram373_run0 : Option (Grid 12) := box27034_8_gram373_run0Rows.map Grid.ofRows
private theorem box27034_8_gram373_run0_eq : (box27034_8_gram372_left.bind (run row27034Orientation.signs 2 0xb430b130)) = box27034_8_gram373_run0 := by decide +kernel

private theorem box27034_8_gram373_run : box27034_8_gram372_left.bind (run row27034Orientation.signs 2 0xb430b130) = box27034_8_gram373_run0 :=
  box27034_8_gram373_run0_eq

private def box27034_8_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram373_run0 0 0 0 6 (45341255885944) false).map Grid.toRows)
private def box27034_8_gram373_left : Option (Grid 12) := box27034_8_gram373_leftRows.map Grid.ofRows
private theorem box27034_8_gram373_left_eq : splitChild? row27034Orientation.signs box27034_8_gram373_run0 0 0 0 6 (45341255885944) false = box27034_8_gram373_left := by decide +kernel

private def box27034_8_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram373_run0 0 0 0 6 (45341255885944) true).map Grid.toRows)
private def box27034_8_gram373_right : Option (Grid 12) := box27034_8_gram373_rightRows.map Grid.ofRows
private theorem box27034_8_gram373_right_eq : splitChild? row27034Orientation.signs box27034_8_gram373_run0 0 0 0 6 (45341255885944) true = box27034_8_gram373_right := by decide +kernel

private def box27034_8_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram373_left.bind (run row27034Orientation.signs 13 0x6054504154b0b4605460b410b16565b061b050b6b16565b061b0))).map Grid.toRows)
private def box27034_8_gram374_run0 : Option (Grid 12) := box27034_8_gram374_run0Rows.map Grid.ofRows
private theorem box27034_8_gram374_run0_eq : (box27034_8_gram373_left.bind (run row27034Orientation.signs 13 0x6054504154b0b4605460b410b16565b061b050b6b16565b061b0)) = box27034_8_gram374_run0 := by decide +kernel

private theorem box27034_8_gram374_run : box27034_8_gram373_left.bind (run row27034Orientation.signs 13 0x6054504154b0b4605460b410b16565b061b050b6b16565b061b0) = box27034_8_gram374_run0 :=
  box27034_8_gram374_run0_eq

def box27034_8_gram374 : Tree 12 := .close 13 0x6054504154b0b4605460b410b16565b061b050b6b16565b061b0
private theorem box27034_8_gram374_checked : box27034_8_gram374.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram373_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram374_run (by decide +kernel)

private def box27034_8_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram373_right.bind (run row27034Orientation.signs 15 0x4230321042b63241423121b0b460b140b420321042b6423121b0b2604260))).map Grid.toRows)
private def box27034_8_gram375_run0 : Option (Grid 12) := box27034_8_gram375_run0Rows.map Grid.ofRows
private theorem box27034_8_gram375_run0_eq : (box27034_8_gram373_right.bind (run row27034Orientation.signs 15 0x4230321042b63241423121b0b460b140b420321042b6423121b0b2604260)) = box27034_8_gram375_run0 := by decide +kernel

private theorem box27034_8_gram375_run : box27034_8_gram373_right.bind (run row27034Orientation.signs 15 0x4230321042b63241423121b0b460b140b420321042b6423121b0b2604260) = box27034_8_gram375_run0 :=
  box27034_8_gram375_run0_eq

def box27034_8_gram375 : Tree 12 := .close 15 0x4230321042b63241423121b0b460b140b420321042b6423121b0b2604260
private theorem box27034_8_gram375_checked : box27034_8_gram375.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram373_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram375_run (by decide +kernel)

def box27034_8_gram373 : Tree 12 := .split 2 0xb430b130 0 6 (45341255885944) box27034_8_gram374 box27034_8_gram375
private theorem box27034_8_gram373_checked : box27034_8_gram373.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram372_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram373_run box27034_8_gram373_left_eq box27034_8_gram373_right_eq box27034_8_gram374_checked box27034_8_gram375_checked

private def box27034_8_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram372_right.bind (run row27034Orientation.signs 15 0x32404230321042b6b4623241423121b0b140321042b621b0b460b260b430))).map Grid.toRows)
private def box27034_8_gram376_run0 : Option (Grid 12) := box27034_8_gram376_run0Rows.map Grid.ofRows
private theorem box27034_8_gram376_run0_eq : (box27034_8_gram372_right.bind (run row27034Orientation.signs 15 0x32404230321042b6b4623241423121b0b140321042b621b0b460b260b430)) = box27034_8_gram376_run0 := by decide +kernel

private theorem box27034_8_gram376_run : box27034_8_gram372_right.bind (run row27034Orientation.signs 15 0x32404230321042b6b4623241423121b0b140321042b621b0b460b260b430) = box27034_8_gram376_run0 :=
  box27034_8_gram376_run0_eq

def box27034_8_gram376 : Tree 12 := .close 15 0x32404230321042b6b4623241423121b0b140321042b621b0b460b260b430
private theorem box27034_8_gram376_checked : box27034_8_gram376.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram372_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram376_run (by decide +kernel)

def box27034_8_gram372 : Tree 12 := .split 0 0x0 0 11 (136465798394273) box27034_8_gram373 box27034_8_gram376
private theorem box27034_8_gram372_checked : box27034_8_gram372.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram356_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram372_run box27034_8_gram372_left_eq box27034_8_gram372_right_eq box27034_8_gram373_checked box27034_8_gram376_checked

def box27034_8_gram356 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box27034_8_gram357 box27034_8_gram372
private theorem box27034_8_gram356_checked : box27034_8_gram356.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram355_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram356_run box27034_8_gram356_left_eq box27034_8_gram356_right_eq box27034_8_gram357_checked box27034_8_gram372_checked

private def box27034_8_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram355_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_8_gram377_run0 : Option (Grid 12) := box27034_8_gram377_run0Rows.map Grid.ofRows
private theorem box27034_8_gram377_run0_eq : (box27034_8_gram355_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_8_gram377_run0 := by decide +kernel

private theorem box27034_8_gram377_run : box27034_8_gram355_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_8_gram377_run0 :=
  box27034_8_gram377_run0_eq

private def box27034_8_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram377_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram377_left : Option (Grid 12) := box27034_8_gram377_leftRows.map Grid.ofRows
private theorem box27034_8_gram377_left_eq : splitChild? row27034Orientation.signs box27034_8_gram377_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram377_left := by decide +kernel

private def box27034_8_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram377_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram377_right : Option (Grid 12) := box27034_8_gram377_rightRows.map Grid.ofRows
private theorem box27034_8_gram377_right_eq : splitChild? row27034Orientation.signs box27034_8_gram377_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram377_right := by decide +kernel

private def box27034_8_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram377_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_8_gram378_run0 : Option (Grid 12) := box27034_8_gram378_run0Rows.map Grid.ofRows
private theorem box27034_8_gram378_run0_eq : (box27034_8_gram377_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_8_gram378_run0 := by decide +kernel

private theorem box27034_8_gram378_run : box27034_8_gram377_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_8_gram378_run0 :=
  box27034_8_gram378_run0_eq

private def box27034_8_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram378_run0 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram378_left : Option (Grid 12) := box27034_8_gram378_leftRows.map Grid.ofRows
private theorem box27034_8_gram378_left_eq : splitChild? row27034Orientation.signs box27034_8_gram378_run0 0 0 0 11 (136465798394273) false = box27034_8_gram378_left := by decide +kernel

private def box27034_8_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram378_run0 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram378_right : Option (Grid 12) := box27034_8_gram378_rightRows.map Grid.ofRows
private theorem box27034_8_gram378_right_eq : splitChild? row27034Orientation.signs box27034_8_gram378_run0 0 0 0 11 (136465798394273) true = box27034_8_gram378_right := by decide +kernel

private def box27034_8_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram378_left.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_8_gram379_run0 : Option (Grid 12) := box27034_8_gram379_run0Rows.map Grid.ofRows
private theorem box27034_8_gram379_run0_eq : (box27034_8_gram378_left.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_8_gram379_run0 := by decide +kernel

private theorem box27034_8_gram379_run : box27034_8_gram378_left.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_8_gram379_run0 :=
  box27034_8_gram379_run0_eq

private def box27034_8_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram379_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram379_left : Option (Grid 12) := box27034_8_gram379_leftRows.map Grid.ofRows
private theorem box27034_8_gram379_left_eq : splitChild? row27034Orientation.signs box27034_8_gram379_run0 0 0 0 6 (91561698861648) false = box27034_8_gram379_left := by decide +kernel

private def box27034_8_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram379_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram379_right : Option (Grid 12) := box27034_8_gram379_rightRows.map Grid.ofRows
private theorem box27034_8_gram379_right_eq : splitChild? row27034Orientation.signs box27034_8_gram379_run0 0 0 0 6 (91561698861648) true = box27034_8_gram379_right := by decide +kernel

private theorem box27034_8_gram380_run : box27034_8_gram379_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram379_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram379_left

private def box27034_8_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram379_left 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram380_left : Option (Grid 12) := box27034_8_gram380_leftRows.map Grid.ofRows
private theorem box27034_8_gram380_left_eq : splitChild? row27034Orientation.signs box27034_8_gram379_left 0 0 4 6 (-184002584813056) false = box27034_8_gram380_left := by decide +kernel

private def box27034_8_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram379_left 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram380_right : Option (Grid 12) := box27034_8_gram380_rightRows.map Grid.ofRows
private theorem box27034_8_gram380_right_eq : splitChild? row27034Orientation.signs box27034_8_gram379_left 0 0 4 6 (-184002584813056) true = box27034_8_gram380_right := by decide +kernel

private def box27034_8_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram380_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394))).map Grid.toRows)
private def box27034_8_gram381_run0 : Option (Grid 12) := box27034_8_gram381_run0Rows.map Grid.ofRows
private theorem box27034_8_gram381_run0_eq : (box27034_8_gram380_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394)) = box27034_8_gram381_run0 := by decide +kernel

private theorem box27034_8_gram381_run : box27034_8_gram380_left.bind (run row27034Orientation.signs 9 0x9064904390b6b9649364b4636340b4966394) = box27034_8_gram381_run0 :=
  box27034_8_gram381_run0_eq

def box27034_8_gram381 : Tree 12 := .close 9 0x9064904390b6b9649364b4636340b4966394
private theorem box27034_8_gram381_checked : box27034_8_gram381.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram380_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram381_run (by decide +kernel)

private def box27034_8_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram380_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_8_gram382_run0 : Option (Grid 12) := box27034_8_gram382_run0Rows.map Grid.ofRows
private theorem box27034_8_gram382_run0_eq : (box27034_8_gram380_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_8_gram382_run0 := by decide +kernel

private theorem box27034_8_gram382_run : box27034_8_gram380_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_8_gram382_run0 :=
  box27034_8_gram382_run0_eq

def box27034_8_gram382 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_8_gram382_checked : box27034_8_gram382.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram380_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram382_run (by decide +kernel)

def box27034_8_gram380 : Tree 12 := .split 0 0x0 4 6 (-184002584813056) box27034_8_gram381 box27034_8_gram382
private theorem box27034_8_gram380_checked : box27034_8_gram380.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram379_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram380_run box27034_8_gram380_left_eq box27034_8_gram380_right_eq box27034_8_gram381_checked box27034_8_gram382_checked

private def box27034_8_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram379_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260))).map Grid.toRows)
private def box27034_8_gram383_run0 : Option (Grid 12) := box27034_8_gram383_run0Rows.map Grid.ofRows
private theorem box27034_8_gram383_run0_eq : (box27034_8_gram379_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260)) = box27034_8_gram383_run0 := by decide +kernel

private theorem box27034_8_gram383_run : box27034_8_gram379_right.bind (run row27034Orientation.signs 5 0xb310321021b0b120b260) = box27034_8_gram383_run0 :=
  box27034_8_gram383_run0_eq

private def box27034_8_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram383_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram383_left : Option (Grid 12) := box27034_8_gram383_leftRows.map Grid.ofRows
private theorem box27034_8_gram383_left_eq : splitChild? row27034Orientation.signs box27034_8_gram383_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram383_left := by decide +kernel

private def box27034_8_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram383_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram383_right : Option (Grid 12) := box27034_8_gram383_rightRows.map Grid.ofRows
private theorem box27034_8_gram383_right_eq : splitChild? row27034Orientation.signs box27034_8_gram383_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram383_right := by decide +kernel

private def box27034_8_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram383_left.bind (run row27034Orientation.signs 12 0x429692b3b963426032109364423121b06340b140b4966394))).map Grid.toRows)
private def box27034_8_gram384_run0 : Option (Grid 12) := box27034_8_gram384_run0Rows.map Grid.ofRows
private theorem box27034_8_gram384_run0_eq : (box27034_8_gram383_left.bind (run row27034Orientation.signs 12 0x429692b3b963426032109364423121b06340b140b4966394)) = box27034_8_gram384_run0 := by decide +kernel

private theorem box27034_8_gram384_run : box27034_8_gram383_left.bind (run row27034Orientation.signs 12 0x429692b3b963426032109364423121b06340b140b4966394) = box27034_8_gram384_run0 :=
  box27034_8_gram384_run0_eq

def box27034_8_gram384 : Tree 12 := .close 12 0x429692b3b963426032109364423121b06340b140b4966394
private theorem box27034_8_gram384_checked : box27034_8_gram384.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram383_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram384_run (by decide +kernel)

private def box27034_8_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram383_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340))).map Grid.toRows)
private def box27034_8_gram385_run0 : Option (Grid 12) := box27034_8_gram385_run0Rows.map Grid.ofRows
private theorem box27034_8_gram385_run0_eq : (box27034_8_gram383_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340)) = box27034_8_gram385_run0 := by decide +kernel

private theorem box27034_8_gram385_run : box27034_8_gram383_right.bind (run row27034Orientation.signs 9 0x9064904364b0b46090b6b9649364b4636340) = box27034_8_gram385_run0 :=
  box27034_8_gram385_run0_eq

def box27034_8_gram385 : Tree 12 := .close 9 0x9064904364b0b46090b6b9649364b4636340
private theorem box27034_8_gram385_checked : box27034_8_gram385.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram383_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram385_run (by decide +kernel)

def box27034_8_gram383 : Tree 12 := .split 5 0xb310321021b0b120b260 4 6 (-184002584813056) box27034_8_gram384 box27034_8_gram385
private theorem box27034_8_gram383_checked : box27034_8_gram383.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram379_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram383_run box27034_8_gram383_left_eq box27034_8_gram383_right_eq box27034_8_gram384_checked box27034_8_gram385_checked

def box27034_8_gram379 : Tree 12 := .split 2 0xb140b310 0 6 (91561698861648) box27034_8_gram380 box27034_8_gram383
private theorem box27034_8_gram379_checked : box27034_8_gram379.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram378_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram379_run box27034_8_gram379_left_eq box27034_8_gram379_right_eq box27034_8_gram380_checked box27034_8_gram383_checked

private def box27034_8_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram378_right.bind (run row27034Orientation.signs 1 0x50b3))).map Grid.toRows)
private def box27034_8_gram386_run0 : Option (Grid 12) := box27034_8_gram386_run0Rows.map Grid.ofRows
private theorem box27034_8_gram386_run0_eq : (box27034_8_gram378_right.bind (run row27034Orientation.signs 1 0x50b3)) = box27034_8_gram386_run0 := by decide +kernel

private theorem box27034_8_gram386_run : box27034_8_gram378_right.bind (run row27034Orientation.signs 1 0x50b3) = box27034_8_gram386_run0 :=
  box27034_8_gram386_run0_eq

private def box27034_8_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram386_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram386_left : Option (Grid 12) := box27034_8_gram386_leftRows.map Grid.ofRows
private theorem box27034_8_gram386_left_eq : splitChild? row27034Orientation.signs box27034_8_gram386_run0 0 0 0 6 (91561698861648) false = box27034_8_gram386_left := by decide +kernel

private def box27034_8_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram386_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram386_right : Option (Grid 12) := box27034_8_gram386_rightRows.map Grid.ofRows
private theorem box27034_8_gram386_right_eq : splitChild? row27034Orientation.signs box27034_8_gram386_run0 0 0 0 6 (91561698861648) true = box27034_8_gram386_right := by decide +kernel

private def box27034_8_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram386_left.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_8_gram387_run0 : Option (Grid 12) := box27034_8_gram387_run0Rows.map Grid.ofRows
private theorem box27034_8_gram387_run0_eq : (box27034_8_gram386_left.bind (run row27034Orientation.signs 1 0xb310)) = box27034_8_gram387_run0 := by decide +kernel

private theorem box27034_8_gram387_run : box27034_8_gram386_left.bind (run row27034Orientation.signs 1 0xb310) = box27034_8_gram387_run0 :=
  box27034_8_gram387_run0_eq

private def box27034_8_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram387_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram387_left : Option (Grid 12) := box27034_8_gram387_leftRows.map Grid.ofRows
private theorem box27034_8_gram387_left_eq : splitChild? row27034Orientation.signs box27034_8_gram387_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram387_left := by decide +kernel

private def box27034_8_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram387_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram387_right : Option (Grid 12) := box27034_8_gram387_rightRows.map Grid.ofRows
private theorem box27034_8_gram387_right_eq : splitChild? row27034Orientation.signs box27034_8_gram387_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram387_right := by decide +kernel

private def box27034_8_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram387_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394))).map Grid.toRows)
private def box27034_8_gram388_run0 : Option (Grid 12) := box27034_8_gram388_run0Rows.map Grid.ofRows
private theorem box27034_8_gram388_run0_eq : (box27034_8_gram387_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394)) = box27034_8_gram388_run0 := by decide +kernel

private theorem box27034_8_gram388_run : box27034_8_gram387_left.bind (run row27034Orientation.signs 4 0xb364b460b4966394) = box27034_8_gram388_run0 :=
  box27034_8_gram388_run0_eq

def box27034_8_gram388 : Tree 12 := .close 4 0xb364b460b4966394
private theorem box27034_8_gram388_checked : box27034_8_gram388.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram387_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram388_run (by decide +kernel)

private def box27034_8_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram387_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_8_gram389_run0 : Option (Grid 12) := box27034_8_gram389_run0Rows.map Grid.ofRows
private theorem box27034_8_gram389_run0_eq : (box27034_8_gram387_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_8_gram389_run0 := by decide +kernel

private theorem box27034_8_gram389_run : box27034_8_gram387_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_8_gram389_run0 :=
  box27034_8_gram389_run0_eq

def box27034_8_gram389 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_8_gram389_checked : box27034_8_gram389.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram387_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram389_run (by decide +kernel)

def box27034_8_gram387 : Tree 12 := .split 1 0xb310 4 6 (-184002584813056) box27034_8_gram388 box27034_8_gram389
private theorem box27034_8_gram387_checked : box27034_8_gram387.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram386_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram387_run box27034_8_gram387_left_eq box27034_8_gram387_right_eq box27034_8_gram388_checked box27034_8_gram389_checked

private def box27034_8_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram386_right.bind (run row27034Orientation.signs 18 0x21b0b165423161b021b03210b16561b0b16565b3b31021b0b120936465b0b26063406140))).map Grid.toRows)
private def box27034_8_gram390_run0 : Option (Grid 12) := box27034_8_gram390_run0Rows.map Grid.ofRows
private theorem box27034_8_gram390_run0_eq : (box27034_8_gram386_right.bind (run row27034Orientation.signs 18 0x21b0b165423161b021b03210b16561b0b16565b3b31021b0b120936465b0b26063406140)) = box27034_8_gram390_run0 := by decide +kernel

private theorem box27034_8_gram390_run : box27034_8_gram386_right.bind (run row27034Orientation.signs 18 0x21b0b165423161b021b03210b16561b0b16565b3b31021b0b120936465b0b26063406140) = box27034_8_gram390_run0 :=
  box27034_8_gram390_run0_eq

private def box27034_8_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram390_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram390_left : Option (Grid 12) := box27034_8_gram390_leftRows.map Grid.ofRows
private theorem box27034_8_gram390_left_eq : splitChild? row27034Orientation.signs box27034_8_gram390_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram390_left := by decide +kernel

private def box27034_8_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram390_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram390_right : Option (Grid 12) := box27034_8_gram390_rightRows.map Grid.ofRows
private theorem box27034_8_gram390_right_eq : splitChild? row27034Orientation.signs box27034_8_gram390_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram390_right := by decide +kernel

private def box27034_8_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram390_left.bind (run row27034Orientation.signs 15 0x3240429692b33241423121404296936492b3b96342316340321063949364))).map Grid.toRows)
private def box27034_8_gram391_run0 : Option (Grid 12) := box27034_8_gram391_run0Rows.map Grid.ofRows
private theorem box27034_8_gram391_run0_eq : (box27034_8_gram390_left.bind (run row27034Orientation.signs 15 0x3240429692b33241423121404296936492b3b96342316340321063949364)) = box27034_8_gram391_run0 := by decide +kernel

private theorem box27034_8_gram391_run : box27034_8_gram390_left.bind (run row27034Orientation.signs 15 0x3240429692b33241423121404296936492b3b96342316340321063949364) = box27034_8_gram391_run0 :=
  box27034_8_gram391_run0_eq

def box27034_8_gram391 : Tree 12 := .close 15 0x3240429692b33241423121404296936492b3b96342316340321063949364
private theorem box27034_8_gram391_checked : box27034_8_gram391.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram390_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram391_run (by decide +kernel)

private def box27034_8_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram390_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963426063403210))).map Grid.toRows)
private def box27034_8_gram392_run0 : Option (Grid 12) := box27034_8_gram392_run0Rows.map Grid.ofRows
private theorem box27034_8_gram392_run0_eq : (box27034_8_gram390_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963426063403210)) = box27034_8_gram392_run0 := by decide +kernel

private theorem box27034_8_gram392_run : box27034_8_gram390_right.bind (run row27034Orientation.signs 8 0x62406420429692b3b963426063403210) = box27034_8_gram392_run0 :=
  box27034_8_gram392_run0_eq

def box27034_8_gram392 : Tree 12 := .close 8 0x62406420429692b3b963426063403210
private theorem box27034_8_gram392_checked : box27034_8_gram392.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram390_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram392_run (by decide +kernel)

def box27034_8_gram390 : Tree 12 := .split 18 0x21b0b165423161b021b03210b16561b0b16565b3b31021b0b120936465b0b26063406140 4 6 (-184002584813056) box27034_8_gram391 box27034_8_gram392
private theorem box27034_8_gram390_checked : box27034_8_gram390.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram386_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram390_run box27034_8_gram390_left_eq box27034_8_gram390_right_eq box27034_8_gram391_checked box27034_8_gram392_checked

def box27034_8_gram386 : Tree 12 := .split 1 0x50b3 0 6 (91561698861648) box27034_8_gram387 box27034_8_gram390
private theorem box27034_8_gram386_checked : box27034_8_gram386.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram378_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram386_run box27034_8_gram386_left_eq box27034_8_gram386_right_eq box27034_8_gram387_checked box27034_8_gram390_checked

def box27034_8_gram378 : Tree 12 := .split 3 0xb49642966394 0 11 (136465798394273) box27034_8_gram379 box27034_8_gram386
private theorem box27034_8_gram378_checked : box27034_8_gram378.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram377_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram378_run box27034_8_gram378_left_eq box27034_8_gram378_right_eq box27034_8_gram379_checked box27034_8_gram386_checked

private theorem box27034_8_gram393_run : box27034_8_gram377_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram377_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram377_right

private def box27034_8_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram377_right 0 0 0 11 (136465798394273) false).map Grid.toRows)
private def box27034_8_gram393_left : Option (Grid 12) := box27034_8_gram393_leftRows.map Grid.ofRows
private theorem box27034_8_gram393_left_eq : splitChild? row27034Orientation.signs box27034_8_gram377_right 0 0 0 11 (136465798394273) false = box27034_8_gram393_left := by decide +kernel

private def box27034_8_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram377_right 0 0 0 11 (136465798394273) true).map Grid.toRows)
private def box27034_8_gram393_right : Option (Grid 12) := box27034_8_gram393_rightRows.map Grid.ofRows
private theorem box27034_8_gram393_right_eq : splitChild? row27034Orientation.signs box27034_8_gram377_right 0 0 0 11 (136465798394273) true = box27034_8_gram393_right := by decide +kernel

private def box27034_8_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram393_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130))).map Grid.toRows)
private def box27034_8_gram394_run0 : Option (Grid 12) := box27034_8_gram394_run0Rows.map Grid.ofRows
private theorem box27034_8_gram394_run0_eq : (box27034_8_gram393_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130)) = box27034_8_gram394_run0 := by decide +kernel

private theorem box27034_8_gram394_run : box27034_8_gram393_left.bind (run row27034Orientation.signs 6 0x4210321021b0b260b430b130) = box27034_8_gram394_run0 :=
  box27034_8_gram394_run0_eq

private def box27034_8_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram394_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram394_left : Option (Grid 12) := box27034_8_gram394_leftRows.map Grid.ofRows
private theorem box27034_8_gram394_left_eq : splitChild? row27034Orientation.signs box27034_8_gram394_run0 0 0 0 6 (91561698861648) false = box27034_8_gram394_left := by decide +kernel

private def box27034_8_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram394_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram394_right : Option (Grid 12) := box27034_8_gram394_rightRows.map Grid.ofRows
private theorem box27034_8_gram394_right_eq : splitChild? row27034Orientation.signs box27034_8_gram394_run0 0 0 0 6 (91561698861648) true = box27034_8_gram394_right := by decide +kernel

private def box27034_8_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram394_left.bind (run row27034Orientation.signs 15 0x654365b054b0b4606340642050b665b04260631042b6423161b021b0b260))).map Grid.toRows)
private def box27034_8_gram395_run0 : Option (Grid 12) := box27034_8_gram395_run0Rows.map Grid.ofRows
private theorem box27034_8_gram395_run0_eq : (box27034_8_gram394_left.bind (run row27034Orientation.signs 15 0x654365b054b0b4606340642050b665b04260631042b6423161b021b0b260)) = box27034_8_gram395_run0 := by decide +kernel

private theorem box27034_8_gram395_run : box27034_8_gram394_left.bind (run row27034Orientation.signs 15 0x654365b054b0b4606340642050b665b04260631042b6423161b021b0b260) = box27034_8_gram395_run0 :=
  box27034_8_gram395_run0_eq

def box27034_8_gram395 : Tree 12 := .close 15 0x654365b054b0b4606340642050b665b04260631042b6423161b021b0b260
private theorem box27034_8_gram395_checked : box27034_8_gram395.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram394_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram395_run (by decide +kernel)

private def box27034_8_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram394_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260))).map Grid.toRows)
private def box27034_8_gram396_run0 : Option (Grid 12) := box27034_8_gram396_run0Rows.map Grid.ofRows
private theorem box27034_8_gram396_run0_eq : (box27034_8_gram394_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260)) = box27034_8_gram396_run0 := by decide +kernel

private theorem box27034_8_gram396_run : box27034_8_gram394_right.bind (run row27034Orientation.signs 4 0xb410b310b120b260) = box27034_8_gram396_run0 :=
  box27034_8_gram396_run0_eq

private def box27034_8_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram396_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram396_left : Option (Grid 12) := box27034_8_gram396_leftRows.map Grid.ofRows
private theorem box27034_8_gram396_left_eq : splitChild? row27034Orientation.signs box27034_8_gram396_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram396_left := by decide +kernel

private def box27034_8_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram396_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram396_right : Option (Grid 12) := box27034_8_gram396_rightRows.map Grid.ofRows
private theorem box27034_8_gram396_right_eq : splitChild? row27034Orientation.signs box27034_8_gram396_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram396_right := by decide +kernel

private def box27034_8_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram396_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_8_gram397_run0 : Option (Grid 12) := box27034_8_gram397_run0Rows.map Grid.ofRows
private theorem box27034_8_gram397_run0_eq : (box27034_8_gram396_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_8_gram397_run0 := by decide +kernel

private theorem box27034_8_gram397_run : box27034_8_gram396_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_8_gram397_run0 :=
  box27034_8_gram397_run0_eq

def box27034_8_gram397 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_8_gram397_checked : box27034_8_gram397.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram396_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram397_run (by decide +kernel)

private def box27034_8_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram396_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_8_gram398_run0 : Option (Grid 12) := box27034_8_gram398_run0Rows.map Grid.ofRows
private theorem box27034_8_gram398_run0_eq : (box27034_8_gram396_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_8_gram398_run0 := by decide +kernel

private theorem box27034_8_gram398_run : box27034_8_gram396_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_8_gram398_run0 :=
  box27034_8_gram398_run0_eq

def box27034_8_gram398 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_8_gram398_checked : box27034_8_gram398.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram396_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram398_run (by decide +kernel)

def box27034_8_gram396 : Tree 12 := .split 4 0xb410b310b120b260 4 6 (-137782141837352) box27034_8_gram397 box27034_8_gram398
private theorem box27034_8_gram396_checked : box27034_8_gram396.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram394_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram396_run box27034_8_gram396_left_eq box27034_8_gram396_right_eq box27034_8_gram397_checked box27034_8_gram398_checked

def box27034_8_gram394 : Tree 12 := .split 6 0x4210321021b0b260b430b130 0 6 (91561698861648) box27034_8_gram395 box27034_8_gram396
private theorem box27034_8_gram394_checked : box27034_8_gram394.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram393_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram394_run box27034_8_gram394_left_eq box27034_8_gram394_right_eq box27034_8_gram395_checked box27034_8_gram396_checked

private def box27034_8_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram393_right.bind (run row27034Orientation.signs 14 0x426064206042423121b04210321042b6b14321b0b460b260b430b130))).map Grid.toRows)
private def box27034_8_gram399_run0 : Option (Grid 12) := box27034_8_gram399_run0Rows.map Grid.ofRows
private theorem box27034_8_gram399_run0_eq : (box27034_8_gram393_right.bind (run row27034Orientation.signs 14 0x426064206042423121b04210321042b6b14321b0b460b260b430b130)) = box27034_8_gram399_run0 := by decide +kernel

private theorem box27034_8_gram399_run : box27034_8_gram393_right.bind (run row27034Orientation.signs 14 0x426064206042423121b04210321042b6b14321b0b460b260b430b130) = box27034_8_gram399_run0 :=
  box27034_8_gram399_run0_eq

def box27034_8_gram399 : Tree 12 := .close 14 0x426064206042423121b04210321042b6b14321b0b460b260b430b130
private theorem box27034_8_gram399_checked : box27034_8_gram399.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram393_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram399_run (by decide +kernel)

def box27034_8_gram393 : Tree 12 := .split 0 0x0 0 11 (136465798394273) box27034_8_gram394 box27034_8_gram399
private theorem box27034_8_gram393_checked : box27034_8_gram393.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram377_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram393_run box27034_8_gram393_left_eq box27034_8_gram393_right_eq box27034_8_gram394_checked box27034_8_gram399_checked

def box27034_8_gram377 : Tree 12 := .split 1 0x6120 4 6 (-160892363325204) box27034_8_gram378 box27034_8_gram393
private theorem box27034_8_gram377_checked : box27034_8_gram377.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram355_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram377_run box27034_8_gram377_left_eq box27034_8_gram377_right_eq box27034_8_gram378_checked box27034_8_gram393_checked

def box27034_8_gram355 : Tree 12 := .split 0 0x0 0 6 (68451477373796) box27034_8_gram356 box27034_8_gram377
private theorem box27034_8_gram355_checked : box27034_8_gram355.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram354_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram355_run box27034_8_gram355_left_eq box27034_8_gram355_right_eq box27034_8_gram356_checked box27034_8_gram377_checked

private def box27034_8_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram354_right.bind (run row27034Orientation.signs 5 0x843080b3b31050b3b120))).map Grid.toRows)
private def box27034_8_gram400_run0 : Option (Grid 12) := box27034_8_gram400_run0Rows.map Grid.ofRows
private theorem box27034_8_gram400_run0_eq : (box27034_8_gram354_right.bind (run row27034Orientation.signs 5 0x843080b3b31050b3b120)) = box27034_8_gram400_run0 := by decide +kernel

private theorem box27034_8_gram400_run : box27034_8_gram354_right.bind (run row27034Orientation.signs 5 0x843080b3b31050b3b120) = box27034_8_gram400_run0 :=
  box27034_8_gram400_run0_eq

private def box27034_8_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram400_run0 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box27034_8_gram400_left : Option (Grid 12) := box27034_8_gram400_leftRows.map Grid.ofRows
private theorem box27034_8_gram400_left_eq : splitChild? row27034Orientation.signs box27034_8_gram400_run0 0 0 0 6 (68451477373796) false = box27034_8_gram400_left := by decide +kernel

private def box27034_8_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram400_run0 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box27034_8_gram400_right : Option (Grid 12) := box27034_8_gram400_rightRows.map Grid.ofRows
private theorem box27034_8_gram400_right_eq : splitChild? row27034Orientation.signs box27034_8_gram400_run0 0 0 0 6 (68451477373796) true = box27034_8_gram400_right := by decide +kernel

private theorem box27034_8_gram401_run : box27034_8_gram400_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram400_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram400_left

private def box27034_8_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram400_left 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram401_left : Option (Grid 12) := box27034_8_gram401_leftRows.map Grid.ofRows
private theorem box27034_8_gram401_left_eq : splitChild? row27034Orientation.signs box27034_8_gram400_left 0 0 4 6 (-160892363325204) false = box27034_8_gram401_left := by decide +kernel

private def box27034_8_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram400_left 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram401_right : Option (Grid 12) := box27034_8_gram401_rightRows.map Grid.ofRows
private theorem box27034_8_gram401_right_eq : splitChild? row27034Orientation.signs box27034_8_gram400_left 0 0 4 6 (-160892363325204) true = box27034_8_gram401_right := by decide +kernel

private def box27034_8_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram401_left.bind (run row27034Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27034_8_gram402_run0 : Option (Grid 12) := box27034_8_gram402_run0Rows.map Grid.ofRows
private theorem box27034_8_gram402_run0_eq : (box27034_8_gram401_left.bind (run row27034Orientation.signs 1 0x6394)) = box27034_8_gram402_run0 := by decide +kernel

private theorem box27034_8_gram402_run : box27034_8_gram401_left.bind (run row27034Orientation.signs 1 0x6394) = box27034_8_gram402_run0 :=
  box27034_8_gram402_run0_eq

private def box27034_8_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram402_run0 0 0 0 11 (183563803665363) false).map Grid.toRows)
private def box27034_8_gram402_left : Option (Grid 12) := box27034_8_gram402_leftRows.map Grid.ofRows
private theorem box27034_8_gram402_left_eq : splitChild? row27034Orientation.signs box27034_8_gram402_run0 0 0 0 11 (183563803665363) false = box27034_8_gram402_left := by decide +kernel

private def box27034_8_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram402_run0 0 0 0 11 (183563803665363) true).map Grid.toRows)
private def box27034_8_gram402_right : Option (Grid 12) := box27034_8_gram402_rightRows.map Grid.ofRows
private theorem box27034_8_gram402_right_eq : splitChild? row27034Orientation.signs box27034_8_gram402_run0 0 0 0 11 (183563803665363) true = box27034_8_gram402_right := by decide +kernel

private def box27034_8_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram402_left.bind (run row27034Orientation.signs 4 0x936463b4b430b310))).map Grid.toRows)
private def box27034_8_gram403_run0 : Option (Grid 12) := box27034_8_gram403_run0Rows.map Grid.ofRows
private theorem box27034_8_gram403_run0_eq : (box27034_8_gram402_left.bind (run row27034Orientation.signs 4 0x936463b4b430b310)) = box27034_8_gram403_run0 := by decide +kernel

private theorem box27034_8_gram403_run : box27034_8_gram402_left.bind (run row27034Orientation.signs 4 0x936463b4b430b310) = box27034_8_gram403_run0 :=
  box27034_8_gram403_run0_eq

private def box27034_8_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram403_run0 0 0 0 6 (45341255885944) false).map Grid.toRows)
private def box27034_8_gram403_left : Option (Grid 12) := box27034_8_gram403_leftRows.map Grid.ofRows
private theorem box27034_8_gram403_left_eq : splitChild? row27034Orientation.signs box27034_8_gram403_run0 0 0 0 6 (45341255885944) false = box27034_8_gram403_left := by decide +kernel

private def box27034_8_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram403_run0 0 0 0 6 (45341255885944) true).map Grid.toRows)
private def box27034_8_gram403_right : Option (Grid 12) := box27034_8_gram403_rightRows.map Grid.ofRows
private theorem box27034_8_gram403_right_eq : splitChild? row27034Orientation.signs box27034_8_gram403_run0 0 0 0 6 (45341255885944) true = box27034_8_gram403_right := by decide +kernel

private def box27034_8_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram403_left.bind (run row27034Orientation.signs 7 0x806480438460864086b084b0b460))).map Grid.toRows)
private def box27034_8_gram404_run0 : Option (Grid 12) := box27034_8_gram404_run0Rows.map Grid.ofRows
private theorem box27034_8_gram404_run0_eq : (box27034_8_gram403_left.bind (run row27034Orientation.signs 7 0x806480438460864086b084b0b460)) = box27034_8_gram404_run0 := by decide +kernel

private theorem box27034_8_gram404_run : box27034_8_gram403_left.bind (run row27034Orientation.signs 7 0x806480438460864086b084b0b460) = box27034_8_gram404_run0 :=
  box27034_8_gram404_run0_eq

def box27034_8_gram404 : Tree 12 := .close 7 0x806480438460864086b084b0b460
private theorem box27034_8_gram404_checked : box27034_8_gram404.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram403_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram404_run (by decide +kernel)

private def box27034_8_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram403_right.bind (run row27034Orientation.signs 10 0xb39663949364b94393b663b49364b943b4606340))).map Grid.toRows)
private def box27034_8_gram405_run0 : Option (Grid 12) := box27034_8_gram405_run0Rows.map Grid.ofRows
private theorem box27034_8_gram405_run0_eq : (box27034_8_gram403_right.bind (run row27034Orientation.signs 10 0xb39663949364b94393b663b49364b943b4606340)) = box27034_8_gram405_run0 := by decide +kernel

private theorem box27034_8_gram405_run : box27034_8_gram403_right.bind (run row27034Orientation.signs 10 0xb39663949364b94393b663b49364b943b4606340) = box27034_8_gram405_run0 :=
  box27034_8_gram405_run0_eq

def box27034_8_gram405 : Tree 12 := .close 10 0xb39663949364b94393b663b49364b943b4606340
private theorem box27034_8_gram405_checked : box27034_8_gram405.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram403_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram405_run (by decide +kernel)

def box27034_8_gram403 : Tree 12 := .split 4 0x936463b4b430b310 0 6 (45341255885944) box27034_8_gram404 box27034_8_gram405
private theorem box27034_8_gram403_checked : box27034_8_gram403.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram402_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram403_run box27034_8_gram403_left_eq box27034_8_gram403_right_eq box27034_8_gram404_checked box27034_8_gram405_checked

private def box27034_8_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram402_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_8_gram406_run0 : Option (Grid 12) := box27034_8_gram406_run0Rows.map Grid.ofRows
private theorem box27034_8_gram406_run0_eq : (box27034_8_gram402_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_8_gram406_run0 := by decide +kernel

private theorem box27034_8_gram406_run : box27034_8_gram402_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_8_gram406_run0 :=
  box27034_8_gram406_run0_eq

def box27034_8_gram406 : Tree 12 := .close 1 0xb130
private theorem box27034_8_gram406_checked : box27034_8_gram406.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram402_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram406_run (by decide +kernel)

def box27034_8_gram402 : Tree 12 := .split 1 0x6394 0 11 (183563803665363) box27034_8_gram403 box27034_8_gram406
private theorem box27034_8_gram402_checked : box27034_8_gram402.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram401_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram402_run box27034_8_gram402_left_eq box27034_8_gram402_right_eq box27034_8_gram403_checked box27034_8_gram406_checked

private def box27034_8_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram401_right.bind (run row27034Orientation.signs 5 0x64808640804384608640))).map Grid.toRows)
private def box27034_8_gram407_run0 : Option (Grid 12) := box27034_8_gram407_run0Rows.map Grid.ofRows
private theorem box27034_8_gram407_run0_eq : (box27034_8_gram401_right.bind (run row27034Orientation.signs 5 0x64808640804384608640)) = box27034_8_gram407_run0 := by decide +kernel

private theorem box27034_8_gram407_run : box27034_8_gram401_right.bind (run row27034Orientation.signs 5 0x64808640804384608640) = box27034_8_gram407_run0 :=
  box27034_8_gram407_run0_eq

def box27034_8_gram407 : Tree 12 := .close 5 0x64808640804384608640
private theorem box27034_8_gram407_checked : box27034_8_gram407.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram401_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram407_run (by decide +kernel)

def box27034_8_gram401 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box27034_8_gram402 box27034_8_gram407
private theorem box27034_8_gram401_checked : box27034_8_gram401.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram400_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram401_run box27034_8_gram401_left_eq box27034_8_gram401_right_eq box27034_8_gram402_checked box27034_8_gram407_checked

private theorem box27034_8_gram408_run : box27034_8_gram400_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram400_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram400_right

private def box27034_8_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram400_right 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram408_left : Option (Grid 12) := box27034_8_gram408_leftRows.map Grid.ofRows
private theorem box27034_8_gram408_left_eq : splitChild? row27034Orientation.signs box27034_8_gram400_right 0 0 4 6 (-160892363325204) false = box27034_8_gram408_left := by decide +kernel

private def box27034_8_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram400_right 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram408_right : Option (Grid 12) := box27034_8_gram408_rightRows.map Grid.ofRows
private theorem box27034_8_gram408_right_eq : splitChild? row27034Orientation.signs box27034_8_gram400_right 0 0 4 6 (-160892363325204) true = box27034_8_gram408_right := by decide +kernel

private def box27034_8_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram408_left.bind (run row27034Orientation.signs 3 0x936463946340))).map Grid.toRows)
private def box27034_8_gram409_run0 : Option (Grid 12) := box27034_8_gram409_run0Rows.map Grid.ofRows
private theorem box27034_8_gram409_run0_eq : (box27034_8_gram408_left.bind (run row27034Orientation.signs 3 0x936463946340)) = box27034_8_gram409_run0 := by decide +kernel

private theorem box27034_8_gram409_run : box27034_8_gram408_left.bind (run row27034Orientation.signs 3 0x936463946340) = box27034_8_gram409_run0 :=
  box27034_8_gram409_run0_eq

private def box27034_8_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram409_run0 0 0 0 11 (183563803665363) false).map Grid.toRows)
private def box27034_8_gram409_left : Option (Grid 12) := box27034_8_gram409_leftRows.map Grid.ofRows
private theorem box27034_8_gram409_left_eq : splitChild? row27034Orientation.signs box27034_8_gram409_run0 0 0 0 11 (183563803665363) false = box27034_8_gram409_left := by decide +kernel

private def box27034_8_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram409_run0 0 0 0 11 (183563803665363) true).map Grid.toRows)
private def box27034_8_gram409_right : Option (Grid 12) := box27034_8_gram409_rightRows.map Grid.ofRows
private theorem box27034_8_gram409_right_eq : splitChild? row27034Orientation.signs box27034_8_gram409_run0 0 0 0 11 (183563803665363) true = box27034_8_gram409_right := by decide +kernel

private def box27034_8_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram409_left.bind (run row27034Orientation.signs 7 0x321042b621b0b210b430b130b310))).map Grid.toRows)
private def box27034_8_gram410_run0 : Option (Grid 12) := box27034_8_gram410_run0Rows.map Grid.ofRows
private theorem box27034_8_gram410_run0_eq : (box27034_8_gram409_left.bind (run row27034Orientation.signs 7 0x321042b621b0b210b430b130b310)) = box27034_8_gram410_run0 := by decide +kernel

private theorem box27034_8_gram410_run : box27034_8_gram409_left.bind (run row27034Orientation.signs 7 0x321042b621b0b210b430b130b310) = box27034_8_gram410_run0 :=
  box27034_8_gram410_run0_eq

private def box27034_8_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram410_run0 0 0 0 6 (91561698861648) false).map Grid.toRows)
private def box27034_8_gram410_left : Option (Grid 12) := box27034_8_gram410_leftRows.map Grid.ofRows
private theorem box27034_8_gram410_left_eq : splitChild? row27034Orientation.signs box27034_8_gram410_run0 0 0 0 6 (91561698861648) false = box27034_8_gram410_left := by decide +kernel

private def box27034_8_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram410_run0 0 0 0 6 (91561698861648) true).map Grid.toRows)
private def box27034_8_gram410_right : Option (Grid 12) := box27034_8_gram410_rightRows.map Grid.ofRows
private theorem box27034_8_gram410_right_eq : splitChild? row27034Orientation.signs box27034_8_gram410_run0 0 0 0 6 (91561698861648) true = box27034_8_gram410_right := by decide +kernel

private def box27034_8_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram410_left.bind (run row27034Orientation.signs 7 0xb3966394936493b663b4b943b460))).map Grid.toRows)
private def box27034_8_gram411_run0 : Option (Grid 12) := box27034_8_gram411_run0Rows.map Grid.ofRows
private theorem box27034_8_gram411_run0_eq : (box27034_8_gram410_left.bind (run row27034Orientation.signs 7 0xb3966394936493b663b4b943b460)) = box27034_8_gram411_run0 := by decide +kernel

private theorem box27034_8_gram411_run : box27034_8_gram410_left.bind (run row27034Orientation.signs 7 0xb3966394936493b663b4b943b460) = box27034_8_gram411_run0 :=
  box27034_8_gram411_run0_eq

def box27034_8_gram411 : Tree 12 := .close 7 0xb3966394936493b663b4b943b460
private theorem box27034_8_gram411_checked : box27034_8_gram411.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram410_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram411_run (by decide +kernel)

private def box27034_8_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram410_right.bind (run row27034Orientation.signs 28 0x429692b4b963b46242306320321032402140324142312140321042312140b410321042312140b120321042b6b431423121b0b260b1606120))).map Grid.toRows)
private def box27034_8_gram412_run0 : Option (Grid 12) := box27034_8_gram412_run0Rows.map Grid.ofRows
private theorem box27034_8_gram412_run0_eq : (box27034_8_gram410_right.bind (run row27034Orientation.signs 28 0x429692b4b963b46242306320321032402140324142312140321042312140b410321042312140b120321042b6b431423121b0b260b1606120)) = box27034_8_gram412_run0 := by decide +kernel

private theorem box27034_8_gram412_run : box27034_8_gram410_right.bind (run row27034Orientation.signs 28 0x429692b4b963b46242306320321032402140324142312140321042312140b410321042312140b120321042b6b431423121b0b260b1606120) = box27034_8_gram412_run0 :=
  box27034_8_gram412_run0_eq

def box27034_8_gram412 : Tree 12 := .close 28 0x429692b4b963b46242306320321032402140324142312140321042312140b410321042312140b120321042b6b431423121b0b260b1606120
private theorem box27034_8_gram412_checked : box27034_8_gram412.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram410_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram412_run (by decide +kernel)

def box27034_8_gram410 : Tree 12 := .split 7 0x321042b621b0b210b430b130b310 0 6 (91561698861648) box27034_8_gram411 box27034_8_gram412
private theorem box27034_8_gram410_checked : box27034_8_gram410.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram409_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram410_run box27034_8_gram410_left_eq box27034_8_gram410_right_eq box27034_8_gram411_checked box27034_8_gram412_checked

private def box27034_8_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram409_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_8_gram413_run0 : Option (Grid 12) := box27034_8_gram413_run0Rows.map Grid.ofRows
private theorem box27034_8_gram413_run0_eq : (box27034_8_gram409_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_8_gram413_run0 := by decide +kernel

private theorem box27034_8_gram413_run : box27034_8_gram409_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_8_gram413_run0 :=
  box27034_8_gram413_run0_eq

def box27034_8_gram413 : Tree 12 := .close 1 0xb130
private theorem box27034_8_gram413_checked : box27034_8_gram413.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram409_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram413_run (by decide +kernel)

def box27034_8_gram409 : Tree 12 := .split 3 0x936463946340 0 11 (183563803665363) box27034_8_gram410 box27034_8_gram413
private theorem box27034_8_gram409_checked : box27034_8_gram409.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram408_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram409_run box27034_8_gram409_left_eq box27034_8_gram409_right_eq box27034_8_gram410_checked box27034_8_gram413_checked

private def box27034_8_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram408_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_8_gram414_run0 : Option (Grid 12) := box27034_8_gram414_run0Rows.map Grid.ofRows
private theorem box27034_8_gram414_run0_eq : (box27034_8_gram408_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_8_gram414_run0 := by decide +kernel

private theorem box27034_8_gram414_run : box27034_8_gram408_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_8_gram414_run0 :=
  box27034_8_gram414_run0_eq

private def box27034_8_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram414_run0 0 0 0 11 (183563803665363) false).map Grid.toRows)
private def box27034_8_gram414_left : Option (Grid 12) := box27034_8_gram414_leftRows.map Grid.ofRows
private theorem box27034_8_gram414_left_eq : splitChild? row27034Orientation.signs box27034_8_gram414_run0 0 0 0 11 (183563803665363) false = box27034_8_gram414_left := by decide +kernel

private def box27034_8_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram414_run0 0 0 0 11 (183563803665363) true).map Grid.toRows)
private def box27034_8_gram414_right : Option (Grid 12) := box27034_8_gram414_rightRows.map Grid.ofRows
private theorem box27034_8_gram414_right_eq : splitChild? row27034Orientation.signs box27034_8_gram414_run0 0 0 0 11 (183563803665363) true = box27034_8_gram414_right := by decide +kernel

private def box27034_8_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram414_left.bind (run row27034Orientation.signs 21 0x54205410521042b650b660b565b3b4535041546065405410b21063b465b354b3b14365b0b460b430b310))).map Grid.toRows)
private def box27034_8_gram415_run0 : Option (Grid 12) := box27034_8_gram415_run0Rows.map Grid.ofRows
private theorem box27034_8_gram415_run0_eq : (box27034_8_gram414_left.bind (run row27034Orientation.signs 21 0x54205410521042b650b660b565b3b4535041546065405410b21063b465b354b3b14365b0b460b430b310)) = box27034_8_gram415_run0 := by decide +kernel

private theorem box27034_8_gram415_run : box27034_8_gram414_left.bind (run row27034Orientation.signs 21 0x54205410521042b650b660b565b3b4535041546065405410b21063b465b354b3b14365b0b460b430b310) = box27034_8_gram415_run0 :=
  box27034_8_gram415_run0_eq

def box27034_8_gram415 : Tree 12 := .close 21 0x54205410521042b650b660b565b3b4535041546065405410b21063b465b354b3b14365b0b460b430b310
private theorem box27034_8_gram415_checked : box27034_8_gram415.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram414_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram415_run (by decide +kernel)

private def box27034_8_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram414_right.bind (run row27034Orientation.signs 1 0xb130))).map Grid.toRows)
private def box27034_8_gram416_run0 : Option (Grid 12) := box27034_8_gram416_run0Rows.map Grid.ofRows
private theorem box27034_8_gram416_run0_eq : (box27034_8_gram414_right.bind (run row27034Orientation.signs 1 0xb130)) = box27034_8_gram416_run0 := by decide +kernel

private theorem box27034_8_gram416_run : box27034_8_gram414_right.bind (run row27034Orientation.signs 1 0xb130) = box27034_8_gram416_run0 :=
  box27034_8_gram416_run0_eq

def box27034_8_gram416 : Tree 12 := .close 1 0xb130
private theorem box27034_8_gram416_checked : box27034_8_gram416.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram414_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram416_run (by decide +kernel)

def box27034_8_gram414 : Tree 12 := .split 1 0x6340 0 11 (183563803665363) box27034_8_gram415 box27034_8_gram416
private theorem box27034_8_gram414_checked : box27034_8_gram414.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram408_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram414_run box27034_8_gram414_left_eq box27034_8_gram414_right_eq box27034_8_gram415_checked box27034_8_gram416_checked

def box27034_8_gram408 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box27034_8_gram409 box27034_8_gram414
private theorem box27034_8_gram408_checked : box27034_8_gram408.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram400_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram408_run box27034_8_gram408_left_eq box27034_8_gram408_right_eq box27034_8_gram409_checked box27034_8_gram414_checked

def box27034_8_gram400 : Tree 12 := .split 5 0x843080b3b31050b3b120 0 6 (68451477373796) box27034_8_gram401 box27034_8_gram408
private theorem box27034_8_gram400_checked : box27034_8_gram400.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram354_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram400_run box27034_8_gram400_left_eq box27034_8_gram400_right_eq box27034_8_gram401_checked box27034_8_gram408_checked

def box27034_8_gram354 : Tree 12 := .split 1 0x6394 0 11 (160014801029818) box27034_8_gram355 box27034_8_gram400
private theorem box27034_8_gram354_checked : box27034_8_gram354.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram353_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram354_run box27034_8_gram354_left_eq box27034_8_gram354_right_eq box27034_8_gram355_checked box27034_8_gram400_checked

private theorem box27034_8_gram417_run : box27034_8_gram353_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram353_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram353_right

private def box27034_8_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram353_right 0 0 0 11 (160014801029818) false).map Grid.toRows)
private def box27034_8_gram417_left : Option (Grid 12) := box27034_8_gram417_leftRows.map Grid.ofRows
private theorem box27034_8_gram417_left_eq : splitChild? row27034Orientation.signs box27034_8_gram353_right 0 0 0 11 (160014801029818) false = box27034_8_gram417_left := by decide +kernel

private def box27034_8_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram353_right 0 0 0 11 (160014801029818) true).map Grid.toRows)
private def box27034_8_gram417_right : Option (Grid 12) := box27034_8_gram417_rightRows.map Grid.ofRows
private theorem box27034_8_gram417_right_eq : splitChild? row27034Orientation.signs box27034_8_gram353_right 0 0 0 11 (160014801029818) true = box27034_8_gram417_right := by decide +kernel

private def box27034_8_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram417_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_8_gram418_run0 : Option (Grid 12) := box27034_8_gram418_run0Rows.map Grid.ofRows
private theorem box27034_8_gram418_run0_eq : (box27034_8_gram417_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_8_gram418_run0 := by decide +kernel

private theorem box27034_8_gram418_run : box27034_8_gram417_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_8_gram418_run0 :=
  box27034_8_gram418_run0_eq

private def box27034_8_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram418_run0 0 0 0 6 (68451477373796) false).map Grid.toRows)
private def box27034_8_gram418_left : Option (Grid 12) := box27034_8_gram418_leftRows.map Grid.ofRows
private theorem box27034_8_gram418_left_eq : splitChild? row27034Orientation.signs box27034_8_gram418_run0 0 0 0 6 (68451477373796) false = box27034_8_gram418_left := by decide +kernel

private def box27034_8_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram418_run0 0 0 0 6 (68451477373796) true).map Grid.toRows)
private def box27034_8_gram418_right : Option (Grid 12) := box27034_8_gram418_rightRows.map Grid.ofRows
private theorem box27034_8_gram418_right_eq : splitChild? row27034Orientation.signs box27034_8_gram418_run0 0 0 0 6 (68451477373796) true = box27034_8_gram418_right := by decide +kernel

private def box27034_8_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram418_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320))).map Grid.toRows)
private def box27034_8_gram419_run0 : Option (Grid 12) := box27034_8_gram419_run0Rows.map Grid.ofRows
private theorem box27034_8_gram419_run0_eq : (box27034_8_gram418_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320)) = box27034_8_gram419_run0 := by decide +kernel

private theorem box27034_8_gram419_run : box27034_8_gram418_left.bind (run row27034Orientation.signs 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320) = box27034_8_gram419_run0 :=
  box27034_8_gram419_run0_eq

def box27034_8_gram419 : Tree 12 := .close 13 0xb06464b3b463634161b06340b1406310614361b0b46063406320
private theorem box27034_8_gram419_checked : box27034_8_gram419.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram418_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram419_run (by decide +kernel)

private def box27034_8_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram418_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260))).map Grid.toRows)
private def box27034_8_gram420_run0 : Option (Grid 12) := box27034_8_gram420_run0Rows.map Grid.ofRows
private theorem box27034_8_gram420_run0_eq : (box27034_8_gram418_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260)) = box27034_8_gram420_run0 := by decide +kernel

private theorem box27034_8_gram420_run : box27034_8_gram418_right.bind (run row27034Orientation.signs 7 0x6320321061b021b0b140b460b260) = box27034_8_gram420_run0 :=
  box27034_8_gram420_run0_eq

private def box27034_8_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram420_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram420_left : Option (Grid 12) := box27034_8_gram420_leftRows.map Grid.ofRows
private theorem box27034_8_gram420_left_eq : splitChild? row27034Orientation.signs box27034_8_gram420_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram420_left := by decide +kernel

private def box27034_8_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram420_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram420_right : Option (Grid 12) := box27034_8_gram420_rightRows.map Grid.ofRows
private theorem box27034_8_gram420_right_eq : splitChild? row27034Orientation.signs box27034_8_gram420_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram420_right := by decide +kernel

private def box27034_8_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram420_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340))).map Grid.toRows)
private def box27034_8_gram421_run0 : Option (Grid 12) := box27034_8_gram421_run0Rows.map Grid.ofRows
private theorem box27034_8_gram421_run0_eq : (box27034_8_gram420_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340)) = box27034_8_gram421_run0 := by decide +kernel

private theorem box27034_8_gram421_run : box27034_8_gram420_left.bind (run row27034Orientation.signs 7 0x61436341614061b0b140b4606340) = box27034_8_gram421_run0 :=
  box27034_8_gram421_run0_eq

def box27034_8_gram421 : Tree 12 := .close 7 0x61436341614061b0b140b4606340
private theorem box27034_8_gram421_checked : box27034_8_gram421.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram420_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram421_run (by decide +kernel)

private def box27034_8_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram420_right.bind (run row27034Orientation.signs 3 0x643163406140))).map Grid.toRows)
private def box27034_8_gram422_run0 : Option (Grid 12) := box27034_8_gram422_run0Rows.map Grid.ofRows
private theorem box27034_8_gram422_run0_eq : (box27034_8_gram420_right.bind (run row27034Orientation.signs 3 0x643163406140)) = box27034_8_gram422_run0 := by decide +kernel

private theorem box27034_8_gram422_run : box27034_8_gram420_right.bind (run row27034Orientation.signs 3 0x643163406140) = box27034_8_gram422_run0 :=
  box27034_8_gram422_run0_eq

def box27034_8_gram422 : Tree 12 := .close 3 0x643163406140
private theorem box27034_8_gram422_checked : box27034_8_gram422.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram420_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram422_run (by decide +kernel)

def box27034_8_gram420 : Tree 12 := .split 7 0x6320321061b021b0b140b460b260 4 6 (-68451477373796) box27034_8_gram421 box27034_8_gram422
private theorem box27034_8_gram420_checked : box27034_8_gram420.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram418_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram420_run box27034_8_gram420_left_eq box27034_8_gram420_right_eq box27034_8_gram421_checked box27034_8_gram422_checked

def box27034_8_gram418 : Tree 12 := .split 2 0xb430b310 0 6 (68451477373796) box27034_8_gram419 box27034_8_gram420
private theorem box27034_8_gram418_checked : box27034_8_gram418.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram417_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram418_run box27034_8_gram418_left_eq box27034_8_gram418_right_eq box27034_8_gram419_checked box27034_8_gram420_checked

private def box27034_8_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram417_right.bind (run row27034Orientation.signs 18 0x30b4b36464b3b463631063b4b463614361b063b4b463b143b31063b463b0b430b120b310))).map Grid.toRows)
private def box27034_8_gram423_run0 : Option (Grid 12) := box27034_8_gram423_run0Rows.map Grid.ofRows
private theorem box27034_8_gram423_run0_eq : (box27034_8_gram417_right.bind (run row27034Orientation.signs 18 0x30b4b36464b3b463631063b4b463614361b063b4b463b143b31063b463b0b430b120b310)) = box27034_8_gram423_run0 := by decide +kernel

private theorem box27034_8_gram423_run : box27034_8_gram417_right.bind (run row27034Orientation.signs 18 0x30b4b36464b3b463631063b4b463614361b063b4b463b143b31063b463b0b430b120b310) = box27034_8_gram423_run0 :=
  box27034_8_gram423_run0_eq

def box27034_8_gram423 : Tree 12 := .close 18 0x30b4b36464b3b463631063b4b463614361b063b4b463b143b31063b463b0b430b120b310
private theorem box27034_8_gram423_checked : box27034_8_gram423.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram417_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram423_run (by decide +kernel)

def box27034_8_gram417 : Tree 12 := .split 0 0x0 0 11 (160014801029818) box27034_8_gram418 box27034_8_gram423
private theorem box27034_8_gram417_checked : box27034_8_gram417.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram353_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram417_run box27034_8_gram417_left_eq box27034_8_gram417_right_eq box27034_8_gram418_checked box27034_8_gram423_checked

def box27034_8_gram353 : Tree 12 := .split 0 0x0 4 6 (-114671920349500) box27034_8_gram354 box27034_8_gram417
theorem box27034_8_gram353_checked : box27034_8_gram353.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram352_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram353_run box27034_8_gram353_left_eq box27034_8_gram353_right_eq box27034_8_gram354_checked box27034_8_gram417_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
