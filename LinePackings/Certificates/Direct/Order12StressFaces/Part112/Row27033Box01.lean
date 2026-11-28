module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27033_1_start : Option (Grid 12) := box27033_1_startRows.map Grid.ofRows
private theorem box27033_1_start_eq : (some (angleStart row27033Pattern row27033Cuts (204157319045446, 204526754952379))) = box27033_1_start := by decide +kernel

private def box27033_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_start.bind (run row27033Orientation.signs 12 0x54919341904150412130321092b7915476b2549121303210))).map Grid.toRows)
private def box27033_1_gram0_run0 : Option (Grid 12) := box27033_1_gram0_run0Rows.map Grid.ofRows
private theorem box27033_1_gram0_run0_eq : (box27033_1_start.bind (run row27033Orientation.signs 12 0x54919341904150412130321092b7915476b2549121303210)) = box27033_1_gram0_run0 := by decide +kernel

private theorem box27033_1_gram0_run : box27033_1_start.bind (run row27033Orientation.signs 12 0x54919341904150412130321092b7915476b2549121303210) = box27033_1_gram0_run0 :=
  box27033_1_gram0_run0_eq

private def box27033_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram0_run0 0 0 0 7 (109603744591009) false).map Grid.toRows)
private def box27033_1_gram0_left : Option (Grid 12) := box27033_1_gram0_leftRows.map Grid.ofRows
private theorem box27033_1_gram0_left_eq : splitChild? row27033Orientation.signs box27033_1_gram0_run0 0 0 0 7 (109603744591009) false = box27033_1_gram0_left := by decide +kernel

private def box27033_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram0_run0 0 0 0 7 (109603744591009) true).map Grid.toRows)
private def box27033_1_gram0_right : Option (Grid 12) := box27033_1_gram0_rightRows.map Grid.ofRows
private theorem box27033_1_gram0_right_eq : splitChild? row27033Orientation.signs box27033_1_gram0_run0 0 0 0 7 (109603744591009) true = box27033_1_gram0_right := by decide +kernel

private theorem box27033_1_gram1_run : box27033_1_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_1_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_1_gram0_left

private def box27033_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram0_left 0 0 4 7 (-112343550473023) false).map Grid.toRows)
private def box27033_1_gram1_left : Option (Grid 12) := box27033_1_gram1_leftRows.map Grid.ofRows
private theorem box27033_1_gram1_left_eq : splitChild? row27033Orientation.signs box27033_1_gram0_left 0 0 4 7 (-112343550473023) false = box27033_1_gram1_left := by decide +kernel

private def box27033_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram0_left 0 0 4 7 (-112343550473023) true).map Grid.toRows)
private def box27033_1_gram1_right : Option (Grid 12) := box27033_1_gram1_rightRows.map Grid.ofRows
private theorem box27033_1_gram1_right_eq : splitChild? row27033Orientation.signs box27033_1_gram0_left 0 0 4 7 (-112343550473023) true = box27033_1_gram1_right := by decide +kernel

private theorem box27033_1_gram2_run : box27033_1_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_1_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_1_gram1_left

private def box27033_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram1_left 0 0 0 7 (62142239410324) false).map Grid.toRows)
private def box27033_1_gram2_left : Option (Grid 12) := box27033_1_gram2_leftRows.map Grid.ofRows
private theorem box27033_1_gram2_left_eq : splitChild? row27033Orientation.signs box27033_1_gram1_left 0 0 0 7 (62142239410324) false = box27033_1_gram2_left := by decide +kernel

private def box27033_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram1_left 0 0 0 7 (62142239410324) true).map Grid.toRows)
private def box27033_1_gram2_right : Option (Grid 12) := box27033_1_gram2_rightRows.map Grid.ofRows
private theorem box27033_1_gram2_right_eq : splitChild? row27033Orientation.signs box27033_1_gram1_left 0 0 0 7 (62142239410324) true = box27033_1_gram2_right := by decide +kernel

private def box27033_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram2_left.bind (run row27033Orientation.signs 3 0x607242707640))).map Grid.toRows)
private def box27033_1_gram3_run0 : Option (Grid 12) := box27033_1_gram3_run0Rows.map Grid.ofRows
private theorem box27033_1_gram3_run0_eq : (box27033_1_gram2_left.bind (run row27033Orientation.signs 3 0x607242707640)) = box27033_1_gram3_run0 := by decide +kernel

private theorem box27033_1_gram3_run : box27033_1_gram2_left.bind (run row27033Orientation.signs 3 0x607242707640) = box27033_1_gram3_run0 :=
  box27033_1_gram3_run0_eq

private def box27033_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram3_run0 0 0 4 7 (-158435152712701) false).map Grid.toRows)
private def box27033_1_gram3_left : Option (Grid 12) := box27033_1_gram3_leftRows.map Grid.ofRows
private theorem box27033_1_gram3_left_eq : splitChild? row27033Orientation.signs box27033_1_gram3_run0 0 0 4 7 (-158435152712701) false = box27033_1_gram3_left := by decide +kernel

private def box27033_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram3_run0 0 0 4 7 (-158435152712701) true).map Grid.toRows)
private def box27033_1_gram3_right : Option (Grid 12) := box27033_1_gram3_rightRows.map Grid.ofRows
private theorem box27033_1_gram3_right_eq : splitChild? row27033Orientation.signs box27033_1_gram3_run0 0 0 4 7 (-158435152712701) true = box27033_1_gram3_right := by decide +kernel

private def box27033_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram3_left.bind (run row27033Orientation.signs 18 0x607276406072764060727640607276406072764060727640607276406072764060727640))).map Grid.toRows)
private def box27033_1_gram4_run0 : Option (Grid 12) := box27033_1_gram4_run0Rows.map Grid.ofRows
private theorem box27033_1_gram4_run0_eq : (box27033_1_gram3_left.bind (run row27033Orientation.signs 18 0x607276406072764060727640607276406072764060727640607276406072764060727640)) = box27033_1_gram4_run0 := by decide +kernel

private theorem box27033_1_gram4_run : box27033_1_gram3_left.bind (run row27033Orientation.signs 18 0x607276406072764060727640607276406072764060727640607276406072764060727640) = box27033_1_gram4_run0 :=
  box27033_1_gram4_run0_eq

private def box27033_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram4_run0 0 0 0 7 (38411486819982) false).map Grid.toRows)
private def box27033_1_gram4_left : Option (Grid 12) := box27033_1_gram4_leftRows.map Grid.ofRows
private theorem box27033_1_gram4_left_eq : splitChild? row27033Orientation.signs box27033_1_gram4_run0 0 0 0 7 (38411486819982) false = box27033_1_gram4_left := by decide +kernel

private def box27033_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram4_run0 0 0 0 7 (38411486819982) true).map Grid.toRows)
private def box27033_1_gram4_right : Option (Grid 12) := box27033_1_gram4_rightRows.map Grid.ofRows
private theorem box27033_1_gram4_right_eq : splitChild? row27033Orientation.signs box27033_1_gram4_run0 0 0 0 7 (38411486819982) true = box27033_1_gram4_right := by decide +kernel

private def box27033_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram4_left.bind (run row27033Orientation.signs 19 0x642042b9927660755074b4707640754075965074b0626042764042977596b072607242707640))).map Grid.toRows)
private def box27033_1_gram5_run0 : Option (Grid 12) := box27033_1_gram5_run0Rows.map Grid.ofRows
private theorem box27033_1_gram5_run0_eq : (box27033_1_gram4_left.bind (run row27033Orientation.signs 19 0x642042b9927660755074b4707640754075965074b0626042764042977596b072607242707640)) = box27033_1_gram5_run0 := by decide +kernel

private theorem box27033_1_gram5_run : box27033_1_gram4_left.bind (run row27033Orientation.signs 19 0x642042b9927660755074b4707640754075965074b0626042764042977596b072607242707640) = box27033_1_gram5_run0 :=
  box27033_1_gram5_run0_eq

def box27033_1_gram5 : Tree 12 := .close 19 0x642042b9927660755074b4707640754075965074b0626042764042977596b072607242707640
private theorem box27033_1_gram5_checked : box27033_1_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27033_1_gram5_run (by decide +kernel)

private def box27033_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram4_right.bind (run row27033Orientation.signs 28 0x5043504254715261506175416170217075607160764071406140713054974297759652969276735460727560764060724270764073407320))).map Grid.toRows)
private def box27033_1_gram6_run0 : Option (Grid 12) := box27033_1_gram6_run0Rows.map Grid.ofRows
private theorem box27033_1_gram6_run0_eq : (box27033_1_gram4_right.bind (run row27033Orientation.signs 28 0x5043504254715261506175416170217075607160764071406140713054974297759652969276735460727560764060724270764073407320)) = box27033_1_gram6_run0 := by decide +kernel

private theorem box27033_1_gram6_run : box27033_1_gram4_right.bind (run row27033Orientation.signs 28 0x5043504254715261506175416170217075607160764071406140713054974297759652969276735460727560764060724270764073407320) = box27033_1_gram6_run0 :=
  box27033_1_gram6_run0_eq

def box27033_1_gram6 : Tree 12 := .close 28 0x5043504254715261506175416170217075607160764071406140713054974297759652969276735460727560764060724270764073407320
private theorem box27033_1_gram6_checked : box27033_1_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27033_1_gram6_run (by decide +kernel)

def box27033_1_gram4 : Tree 12 := .split 18 0x607276406072764060727640607276406072764060727640607276406072764060727640 0 7 (38411486819982) box27033_1_gram5 box27033_1_gram6
private theorem box27033_1_gram4_checked : box27033_1_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_1_gram4_run box27033_1_gram4_left_eq box27033_1_gram4_right_eq box27033_1_gram5_checked box27033_1_gram6_checked

private def box27033_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram3_right.bind (run row27033Orientation.signs 6 0x642042979276607460727640))).map Grid.toRows)
private def box27033_1_gram7_run0 : Option (Grid 12) := box27033_1_gram7_run0Rows.map Grid.ofRows
private theorem box27033_1_gram7_run0_eq : (box27033_1_gram3_right.bind (run row27033Orientation.signs 6 0x642042979276607460727640)) = box27033_1_gram7_run0 := by decide +kernel

private theorem box27033_1_gram7_run : box27033_1_gram3_right.bind (run row27033Orientation.signs 6 0x642042979276607460727640) = box27033_1_gram7_run0 :=
  box27033_1_gram7_run0_eq

def box27033_1_gram7 : Tree 12 := .close 6 0x642042979276607460727640
private theorem box27033_1_gram7_checked : box27033_1_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_1_gram7_run (by decide +kernel)

def box27033_1_gram3 : Tree 12 := .split 3 0x607242707640 4 7 (-158435152712701) box27033_1_gram4 box27033_1_gram7
private theorem box27033_1_gram3_checked : box27033_1_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_1_gram3_run box27033_1_gram3_left_eq box27033_1_gram3_right_eq box27033_1_gram4_checked box27033_1_gram7_checked

private def box27033_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320))).map Grid.toRows)
private def box27033_1_gram8_run0 : Option (Grid 12) := box27033_1_gram8_run0Rows.map Grid.ofRows
private theorem box27033_1_gram8_run0_eq : (box27033_1_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320)) = box27033_1_gram8_run0 := by decide +kernel

private theorem box27033_1_gram8_run : box27033_1_gram2_right.bind (run row27033Orientation.signs 3 0x607273407320) = box27033_1_gram8_run0 :=
  box27033_1_gram8_run0_eq

private def box27033_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram8_run0 0 0 4 7 (-158435152712701) false).map Grid.toRows)
private def box27033_1_gram8_left : Option (Grid 12) := box27033_1_gram8_leftRows.map Grid.ofRows
private theorem box27033_1_gram8_left_eq : splitChild? row27033Orientation.signs box27033_1_gram8_run0 0 0 4 7 (-158435152712701) false = box27033_1_gram8_left := by decide +kernel

private def box27033_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram8_run0 0 0 4 7 (-158435152712701) true).map Grid.toRows)
private def box27033_1_gram8_right : Option (Grid 12) := box27033_1_gram8_rightRows.map Grid.ofRows
private theorem box27033_1_gram8_right_eq : splitChild? row27033Orientation.signs box27033_1_gram8_run0 0 0 4 7 (-158435152712701) true = box27033_1_gram8_right := by decide +kernel

private theorem box27033_1_gram9_run : box27033_1_gram8_left.bind (run row27033Orientation.signs 0 0x0) = box27033_1_gram8_left :=
  run_from_zero row27033Orientation.signs 0 box27033_1_gram8_left

private def box27033_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram8_left 0 0 0 7 (85872992000666) false).map Grid.toRows)
private def box27033_1_gram9_left : Option (Grid 12) := box27033_1_gram9_leftRows.map Grid.ofRows
private theorem box27033_1_gram9_left_eq : splitChild? row27033Orientation.signs box27033_1_gram8_left 0 0 0 7 (85872992000666) false = box27033_1_gram9_left := by decide +kernel

private def box27033_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram8_left 0 0 0 7 (85872992000666) true).map Grid.toRows)
private def box27033_1_gram9_right : Option (Grid 12) := box27033_1_gram9_rightRows.map Grid.ofRows
private theorem box27033_1_gram9_right_eq : splitChild? row27033Orientation.signs box27033_1_gram8_left 0 0 0 7 (85872992000666) true = box27033_1_gram9_right := by decide +kernel

private def box27033_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram9_left.bind (run row27033Orientation.signs 13 0x9140913093109074936463406320907690726072327076407340))).map Grid.toRows)
private def box27033_1_gram10_run0 : Option (Grid 12) := box27033_1_gram10_run0Rows.map Grid.ofRows
private theorem box27033_1_gram10_run0_eq : (box27033_1_gram9_left.bind (run row27033Orientation.signs 13 0x9140913093109074936463406320907690726072327076407340)) = box27033_1_gram10_run0 := by decide +kernel

private theorem box27033_1_gram10_run : box27033_1_gram9_left.bind (run row27033Orientation.signs 13 0x9140913093109074936463406320907690726072327076407340) = box27033_1_gram10_run0 :=
  box27033_1_gram10_run0_eq

def box27033_1_gram10 : Tree 12 := .close 13 0x9140913093109074936463406320907690726072327076407340
private theorem box27033_1_gram10_checked : box27033_1_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27033_1_gram10_run (by decide +kernel)

private def box27033_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram9_right.bind (run row27033Orientation.signs 13 0x312032b773949364736421607640634061406320607276406072))).map Grid.toRows)
private def box27033_1_gram11_run0 : Option (Grid 12) := box27033_1_gram11_run0Rows.map Grid.ofRows
private theorem box27033_1_gram11_run0_eq : (box27033_1_gram9_right.bind (run row27033Orientation.signs 13 0x312032b773949364736421607640634061406320607276406072)) = box27033_1_gram11_run0 := by decide +kernel

private theorem box27033_1_gram11_run : box27033_1_gram9_right.bind (run row27033Orientation.signs 13 0x312032b773949364736421607640634061406320607276406072) = box27033_1_gram11_run0 :=
  box27033_1_gram11_run0_eq

def box27033_1_gram11 : Tree 12 := .close 13 0x312032b773949364736421607640634061406320607276406072
private theorem box27033_1_gram11_checked : box27033_1_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box27033_1_gram11_run (by decide +kernel)

def box27033_1_gram9 : Tree 12 := .split 0 0x0 0 7 (85872992000666) box27033_1_gram10 box27033_1_gram11
private theorem box27033_1_gram9_checked : box27033_1_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box27033_1_gram9_run box27033_1_gram9_left_eq box27033_1_gram9_right_eq box27033_1_gram10_checked box27033_1_gram11_checked

private def box27033_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram8_right.bind (run row27033Orientation.signs 11 0x71607640714061407130607470647354607275627640))).map Grid.toRows)
private def box27033_1_gram12_run0 : Option (Grid 12) := box27033_1_gram12_run0Rows.map Grid.ofRows
private theorem box27033_1_gram12_run0_eq : (box27033_1_gram8_right.bind (run row27033Orientation.signs 11 0x71607640714061407130607470647354607275627640)) = box27033_1_gram12_run0 := by decide +kernel

private theorem box27033_1_gram12_run : box27033_1_gram8_right.bind (run row27033Orientation.signs 11 0x71607640714061407130607470647354607275627640) = box27033_1_gram12_run0 :=
  box27033_1_gram12_run0_eq

def box27033_1_gram12 : Tree 12 := .close 11 0x71607640714061407130607470647354607275627640
private theorem box27033_1_gram12_checked : box27033_1_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_1_gram12_run (by decide +kernel)

def box27033_1_gram8 : Tree 12 := .split 3 0x607273407320 4 7 (-158435152712701) box27033_1_gram9 box27033_1_gram12
private theorem box27033_1_gram8_checked : box27033_1_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_1_gram8_run box27033_1_gram8_left_eq box27033_1_gram8_right_eq box27033_1_gram9_checked box27033_1_gram12_checked

def box27033_1_gram2 : Tree 12 := .split 0 0x0 0 7 (62142239410324) box27033_1_gram3 box27033_1_gram8
private theorem box27033_1_gram2_checked : box27033_1_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_1_gram2_run box27033_1_gram2_left_eq box27033_1_gram2_right_eq box27033_1_gram3_checked box27033_1_gram8_checked

private def box27033_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram1_right.bind (run row27033Orientation.signs 5 0x70647460607460727640))).map Grid.toRows)
private def box27033_1_gram13_run0 : Option (Grid 12) := box27033_1_gram13_run0Rows.map Grid.ofRows
private theorem box27033_1_gram13_run0_eq : (box27033_1_gram1_right.bind (run row27033Orientation.signs 5 0x70647460607460727640)) = box27033_1_gram13_run0 := by decide +kernel

private theorem box27033_1_gram13_run : box27033_1_gram1_right.bind (run row27033Orientation.signs 5 0x70647460607460727640) = box27033_1_gram13_run0 :=
  box27033_1_gram13_run0_eq

def box27033_1_gram13 : Tree 12 := .close 5 0x70647460607460727640
private theorem box27033_1_gram13_checked : box27033_1_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27033_1_gram13_run (by decide +kernel)

def box27033_1_gram1 : Tree 12 := .split 0 0x0 4 7 (-112343550473023) box27033_1_gram2 box27033_1_gram13
private theorem box27033_1_gram1_checked : box27033_1_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_1_gram1_run box27033_1_gram1_left_eq box27033_1_gram1_right_eq box27033_1_gram2_checked box27033_1_gram13_checked

private def box27033_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram0_right.bind (run row27033Orientation.signs 9 0x90419143936463406310b072b06261406072))).map Grid.toRows)
private def box27033_1_gram14_run0 : Option (Grid 12) := box27033_1_gram14_run0Rows.map Grid.ofRows
private theorem box27033_1_gram14_run0_eq : (box27033_1_gram0_right.bind (run row27033Orientation.signs 9 0x90419143936463406310b072b06261406072)) = box27033_1_gram14_run0 := by decide +kernel

private theorem box27033_1_gram14_run : box27033_1_gram0_right.bind (run row27033Orientation.signs 9 0x90419143936463406310b072b06261406072) = box27033_1_gram14_run0 :=
  box27033_1_gram14_run0_eq

private def box27033_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram14_run0 0 0 4 7 (-112343550473023) false).map Grid.toRows)
private def box27033_1_gram14_left : Option (Grid 12) := box27033_1_gram14_leftRows.map Grid.ofRows
private theorem box27033_1_gram14_left_eq : splitChild? row27033Orientation.signs box27033_1_gram14_run0 0 0 4 7 (-112343550473023) false = box27033_1_gram14_left := by decide +kernel

private def box27033_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram14_run0 0 0 4 7 (-112343550473023) true).map Grid.toRows)
private def box27033_1_gram14_right : Option (Grid 12) := box27033_1_gram14_rightRows.map Grid.ofRows
private theorem box27033_1_gram14_right_eq : splitChild? row27033Orientation.signs box27033_1_gram14_run0 0 0 4 7 (-112343550473023) true = box27033_1_gram14_right := by decide +kernel

private def box27033_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram14_left.bind (run row27033Orientation.signs 16 0xb1949341b4909143934190319143934191439341914393417194736491439341))).map Grid.toRows)
private def box27033_1_gram15_run0 : Option (Grid 12) := box27033_1_gram15_run0Rows.map Grid.ofRows
private theorem box27033_1_gram15_run0_eq : (box27033_1_gram14_left.bind (run row27033Orientation.signs 16 0xb1949341b4909143934190319143934191439341914393417194736491439341)) = box27033_1_gram15_run0 := by decide +kernel

private theorem box27033_1_gram15_run : box27033_1_gram14_left.bind (run row27033Orientation.signs 16 0xb1949341b4909143934190319143934191439341914393417194736491439341) = box27033_1_gram15_run0 :=
  box27033_1_gram15_run0_eq

private def box27033_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram15_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27033_1_gram15_left : Option (Grid 12) := box27033_1_gram15_leftRows.map Grid.ofRows
private theorem box27033_1_gram15_left_eq : splitChild? row27033Orientation.signs box27033_1_gram15_run0 0 0 0 7 (157065249771694) false = box27033_1_gram15_left := by decide +kernel

private def box27033_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_1_gram15_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27033_1_gram15_right : Option (Grid 12) := box27033_1_gram15_rightRows.map Grid.ofRows
private theorem box27033_1_gram15_right_eq : splitChild? row27033Orientation.signs box27033_1_gram15_run0 0 0 0 7 (157065249771694) true = box27033_1_gram15_right := by decide +kernel

private def box27033_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram15_left.bind (run row27033Orientation.signs 23 0x93419340914093109043907292b19031b140914021303210936493419031b490216063409140b072907260729031))).map Grid.toRows)
private def box27033_1_gram16_run0 : Option (Grid 12) := box27033_1_gram16_run0Rows.map Grid.ofRows
private theorem box27033_1_gram16_run0_eq : (box27033_1_gram15_left.bind (run row27033Orientation.signs 23 0x93419340914093109043907292b19031b140914021303210936493419031b490216063409140b072907260729031)) = box27033_1_gram16_run0 := by decide +kernel

private theorem box27033_1_gram16_run : box27033_1_gram15_left.bind (run row27033Orientation.signs 23 0x93419340914093109043907292b19031b140914021303210936493419031b490216063409140b072907260729031) = box27033_1_gram16_run0 :=
  box27033_1_gram16_run0_eq

def box27033_1_gram16 : Tree 12 := .close 23 0x93419340914093109043907292b19031b140914021303210936493419031b490216063409140b072907260729031
private theorem box27033_1_gram16_checked : box27033_1_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box27033_1_gram16_run (by decide +kernel)

private def box27033_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram15_right.bind (run row27033Orientation.signs 21 0x9173914373b271b29362b132923163402130321063b921b7b194914371b2b37260723270b14071307320))).map Grid.toRows)
private def box27033_1_gram17_run0 : Option (Grid 12) := box27033_1_gram17_run0Rows.map Grid.ofRows
private theorem box27033_1_gram17_run0_eq : (box27033_1_gram15_right.bind (run row27033Orientation.signs 21 0x9173914373b271b29362b132923163402130321063b921b7b194914371b2b37260723270b14071307320)) = box27033_1_gram17_run0 := by decide +kernel

private theorem box27033_1_gram17_run : box27033_1_gram15_right.bind (run row27033Orientation.signs 21 0x9173914373b271b29362b132923163402130321063b921b7b194914371b2b37260723270b14071307320) = box27033_1_gram17_run0 :=
  box27033_1_gram17_run0_eq

def box27033_1_gram17 : Tree 12 := .close 21 0x9173914373b271b29362b132923163402130321063b921b7b194914371b2b37260723270b14071307320
private theorem box27033_1_gram17_checked : box27033_1_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box27033_1_gram17_run (by decide +kernel)

def box27033_1_gram15 : Tree 12 := .split 16 0xb1949341b4909143934190319143934191439341914393417194736491439341 0 7 (157065249771694) box27033_1_gram16 box27033_1_gram17
private theorem box27033_1_gram15_checked : box27033_1_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27033_1_gram15_run box27033_1_gram15_left_eq box27033_1_gram15_right_eq box27033_1_gram16_checked box27033_1_gram17_checked

private def box27033_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_1_gram14_right.bind (run row27033Orientation.signs 14 0x76424231426021602130321021b7b1946072716270627640b1407140))).map Grid.toRows)
private def box27033_1_gram18_run0 : Option (Grid 12) := box27033_1_gram18_run0Rows.map Grid.ofRows
private theorem box27033_1_gram18_run0_eq : (box27033_1_gram14_right.bind (run row27033Orientation.signs 14 0x76424231426021602130321021b7b1946072716270627640b1407140)) = box27033_1_gram18_run0 := by decide +kernel

private theorem box27033_1_gram18_run : box27033_1_gram14_right.bind (run row27033Orientation.signs 14 0x76424231426021602130321021b7b1946072716270627640b1407140) = box27033_1_gram18_run0 :=
  box27033_1_gram18_run0_eq

def box27033_1_gram18 : Tree 12 := .close 14 0x76424231426021602130321021b7b1946072716270627640b1407140
private theorem box27033_1_gram18_checked : box27033_1_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27033_1_gram18_run (by decide +kernel)

def box27033_1_gram14 : Tree 12 := .split 9 0x90419143936463406310b072b06261406072 4 7 (-112343550473023) box27033_1_gram15 box27033_1_gram18
private theorem box27033_1_gram14_checked : box27033_1_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_1_gram14_run box27033_1_gram14_left_eq box27033_1_gram14_right_eq box27033_1_gram15_checked box27033_1_gram18_checked

def box27033_1_gram0 : Tree 12 := .split 12 0x54919341904150412130321092b7915476b2549121303210 0 7 (109603744591009) box27033_1_gram1 box27033_1_gram14
private theorem box27033_1_gram0_checked : box27033_1_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_1_start = true :=
  Tree.checkToFrom_split_eq box27033_1_gram0_run box27033_1_gram0_left_eq box27033_1_gram0_right_eq box27033_1_gram1_checked box27033_1_gram14_checked

def box27033_1 : CoherenceTree 12 := .box box27033_1_gram0

theorem box27033_1_checked : box27033_1.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27033_1_gram0)
    box27033_1_start_eq box27033_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
