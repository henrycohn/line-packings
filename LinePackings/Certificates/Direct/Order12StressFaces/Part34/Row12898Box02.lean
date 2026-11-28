module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12898_2_start : Option (Grid 12) := box12898_2_startRows.map Grid.ofRows
private theorem box12898_2_start_eq : (some (angleStart row12898Pattern row12898Cuts (204526754952379, 204896190859312))) = box12898_2_start := by decide +kernel

private def box12898_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_start.bind (run row12898Orientation.signs 7 0x613021306032326060323260b295))).map Grid.toRows)
private def box12898_2_gram0_run0 : Option (Grid 12) := box12898_2_gram0_run0Rows.map Grid.ofRows
private theorem box12898_2_gram0_run0_eq : (box12898_2_start.bind (run row12898Orientation.signs 7 0x613021306032326060323260b295)) = box12898_2_gram0_run0 := by decide +kernel

private theorem box12898_2_gram0_run : box12898_2_start.bind (run row12898Orientation.signs 7 0x613021306032326060323260b295) = box12898_2_gram0_run0 :=
  box12898_2_gram0_run0_eq

private def box12898_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram0_run0 0 0 6 7 (110324860391599) false).map Grid.toRows)
private def box12898_2_gram0_left : Option (Grid 12) := box12898_2_gram0_leftRows.map Grid.ofRows
private theorem box12898_2_gram0_left_eq : splitChild? row12898Orientation.signs box12898_2_gram0_run0 0 0 6 7 (110324860391599) false = box12898_2_gram0_left := by decide +kernel

private def box12898_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram0_run0 0 0 6 7 (110324860391599) true).map Grid.toRows)
private def box12898_2_gram0_right : Option (Grid 12) := box12898_2_gram0_rightRows.map Grid.ofRows
private theorem box12898_2_gram0_right_eq : splitChild? row12898Orientation.signs box12898_2_gram0_run0 0 0 6 7 (110324860391599) true = box12898_2_gram0_right := by decide +kernel

private theorem box12898_2_gram1_run : box12898_2_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_2_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_2_gram0_left

private def box12898_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram0_left 0 0 7 8 (126613898143223) false).map Grid.toRows)
private def box12898_2_gram1_left : Option (Grid 12) := box12898_2_gram1_leftRows.map Grid.ofRows
private theorem box12898_2_gram1_left_eq : splitChild? row12898Orientation.signs box12898_2_gram0_left 0 0 7 8 (126613898143223) false = box12898_2_gram1_left := by decide +kernel

private def box12898_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram0_left 0 0 7 8 (126613898143223) true).map Grid.toRows)
private def box12898_2_gram1_right : Option (Grid 12) := box12898_2_gram1_rightRows.map Grid.ofRows
private theorem box12898_2_gram1_right_eq : splitChild? row12898Orientation.signs box12898_2_gram0_left 0 0 7 8 (126613898143223) true = box12898_2_gram1_right := by decide +kernel

private def box12898_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173))).map Grid.toRows)
private def box12898_2_gram2_run0 : Option (Grid 12) := box12898_2_gram2_run0Rows.map Grid.ofRows
private theorem box12898_2_gram2_run0_eq : (box12898_2_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173)) = box12898_2_gram2_run0 := by decide +kernel

private theorem box12898_2_gram2_run : box12898_2_gram1_left.bind (run row12898Orientation.signs 3 0x87a170838173) = box12898_2_gram2_run0 :=
  box12898_2_gram2_run0_eq

private def box12898_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram2_run0 0 0 6 7 (63039195157742) false).map Grid.toRows)
private def box12898_2_gram2_left : Option (Grid 12) := box12898_2_gram2_leftRows.map Grid.ofRows
private theorem box12898_2_gram2_left_eq : splitChild? row12898Orientation.signs box12898_2_gram2_run0 0 0 6 7 (63039195157742) false = box12898_2_gram2_left := by decide +kernel

private def box12898_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram2_run0 0 0 6 7 (63039195157742) true).map Grid.toRows)
private def box12898_2_gram2_right : Option (Grid 12) := box12898_2_gram2_rightRows.map Grid.ofRows
private theorem box12898_2_gram2_right_eq : splitChild? row12898Orientation.signs box12898_2_gram2_run0 0 0 6 7 (63039195157742) true = box12898_2_gram2_right := by decide +kernel

private theorem box12898_2_gram3_run : box12898_2_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_2_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_2_gram2_left

private def box12898_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram2_left 0 0 7 8 (89730909331224) false).map Grid.toRows)
private def box12898_2_gram3_left : Option (Grid 12) := box12898_2_gram3_leftRows.map Grid.ofRows
private theorem box12898_2_gram3_left_eq : splitChild? row12898Orientation.signs box12898_2_gram2_left 0 0 7 8 (89730909331224) false = box12898_2_gram3_left := by decide +kernel

private def box12898_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram2_left 0 0 7 8 (89730909331224) true).map Grid.toRows)
private def box12898_2_gram3_right : Option (Grid 12) := box12898_2_gram3_rightRows.map Grid.ofRows
private theorem box12898_2_gram3_right_eq : splitChild? row12898Orientation.signs box12898_2_gram2_left 0 0 7 8 (89730909331224) true = box12898_2_gram3_right := by decide +kernel

private def box12898_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7))).map Grid.toRows)
private def box12898_2_gram4_run0 : Option (Grid 12) := box12898_2_gram4_run0Rows.map Grid.ofRows
private theorem box12898_2_gram4_run0_eq : (box12898_2_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7)) = box12898_2_gram4_run0 := by decide +kernel

private theorem box12898_2_gram4_run : box12898_2_gram3_left.bind (run row12898Orientation.signs 2 0x71a881a7) = box12898_2_gram4_run0 :=
  box12898_2_gram4_run0_eq

def box12898_2_gram4 : Tree 12 := .close 2 0x71a881a7
private theorem box12898_2_gram4_checked : box12898_2_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_2_gram4_run (by decide +kernel)

private def box12898_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram3_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783))).map Grid.toRows)
private def box12898_2_gram5_run0 : Option (Grid 12) := box12898_2_gram5_run0Rows.map Grid.ofRows
private theorem box12898_2_gram5_run0_eq : (box12898_2_gram3_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783)) = box12898_2_gram5_run0 := by decide +kernel

private theorem box12898_2_gram5_run : box12898_2_gram3_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783) = box12898_2_gram5_run0 :=
  box12898_2_gram5_run0_eq

private def box12898_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram5_run0 0 0 6 7 (39396362540814) false).map Grid.toRows)
private def box12898_2_gram5_left : Option (Grid 12) := box12898_2_gram5_leftRows.map Grid.ofRows
private theorem box12898_2_gram5_left_eq : splitChild? row12898Orientation.signs box12898_2_gram5_run0 0 0 6 7 (39396362540814) false = box12898_2_gram5_left := by decide +kernel

private def box12898_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram5_run0 0 0 6 7 (39396362540814) true).map Grid.toRows)
private def box12898_2_gram5_right : Option (Grid 12) := box12898_2_gram5_rightRows.map Grid.ofRows
private theorem box12898_2_gram5_right_eq : splitChild? row12898Orientation.signs box12898_2_gram5_run0 0 0 6 7 (39396362540814) true = box12898_2_gram5_right := by decide +kernel

private def box12898_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram5_left.bind (run row12898Orientation.signs 29 0x923193219380913021303210219732767295726390b29031326060879376907672b5b0737063b062906275b963b8b687608797a69786b6737063))).map Grid.toRows)
private def box12898_2_gram6_run0 : Option (Grid 12) := box12898_2_gram6_run0Rows.map Grid.ofRows
private theorem box12898_2_gram6_run0_eq : (box12898_2_gram5_left.bind (run row12898Orientation.signs 29 0x923193219380913021303210219732767295726390b29031326060879376907672b5b0737063b062906275b963b8b687608797a69786b6737063)) = box12898_2_gram6_run0 := by decide +kernel

private theorem box12898_2_gram6_run : box12898_2_gram5_left.bind (run row12898Orientation.signs 29 0x923193219380913021303210219732767295726390b29031326060879376907672b5b0737063b062906275b963b8b687608797a69786b6737063) = box12898_2_gram6_run0 :=
  box12898_2_gram6_run0_eq

def box12898_2_gram6 : Tree 12 := .close 29 0x923193219380913021303210219732767295726390b29031326060879376907672b5b0737063b062906275b963b8b687608797a69786b6737063
private theorem box12898_2_gram6_checked : box12898_2_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12898_2_gram6_run (by decide +kernel)

private def box12898_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram5_right.bind (run row12898Orientation.signs 23 0x72612130321072b997a621769783726393b2a942a2312130321021767263326061a76031619891b2b18781a3a376))).map Grid.toRows)
private def box12898_2_gram7_run0 : Option (Grid 12) := box12898_2_gram7_run0Rows.map Grid.ofRows
private theorem box12898_2_gram7_run0_eq : (box12898_2_gram5_right.bind (run row12898Orientation.signs 23 0x72612130321072b997a621769783726393b2a942a2312130321021767263326061a76031619891b2b18781a3a376)) = box12898_2_gram7_run0 := by decide +kernel

private theorem box12898_2_gram7_run : box12898_2_gram5_right.bind (run row12898Orientation.signs 23 0x72612130321072b997a621769783726393b2a942a2312130321021767263326061a76031619891b2b18781a3a376) = box12898_2_gram7_run0 :=
  box12898_2_gram7_run0_eq

def box12898_2_gram7 : Tree 12 := .close 23 0x72612130321072b997a621769783726393b2a942a2312130321021767263326061a76031619891b2b18781a3a376
private theorem box12898_2_gram7_checked : box12898_2_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram7_run (by decide +kernel)

def box12898_2_gram5 : Tree 12 := .split 4 0x91b2b183b3879783 6 7 (39396362540814) box12898_2_gram6 box12898_2_gram7
private theorem box12898_2_gram5_checked : box12898_2_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_2_gram5_run box12898_2_gram5_left_eq box12898_2_gram5_right_eq box12898_2_gram6_checked box12898_2_gram7_checked

def box12898_2_gram3 : Tree 12 := .split 0 0x0 7 8 (89730909331224) box12898_2_gram4 box12898_2_gram5
private theorem box12898_2_gram3_checked : box12898_2_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_2_gram3_run box12898_2_gram3_left_eq box12898_2_gram3_right_eq box12898_2_gram4_checked box12898_2_gram5_checked

private theorem box12898_2_gram8_run : box12898_2_gram2_right.bind (run row12898Orientation.signs 0 0x0) = box12898_2_gram2_right :=
  run_from_zero row12898Orientation.signs 0 box12898_2_gram2_right

private def box12898_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram2_right 0 0 7 8 (89730909331224) false).map Grid.toRows)
private def box12898_2_gram8_left : Option (Grid 12) := box12898_2_gram8_leftRows.map Grid.ofRows
private theorem box12898_2_gram8_left_eq : splitChild? row12898Orientation.signs box12898_2_gram2_right 0 0 7 8 (89730909331224) false = box12898_2_gram8_left := by decide +kernel

private def box12898_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram2_right 0 0 7 8 (89730909331224) true).map Grid.toRows)
private def box12898_2_gram8_right : Option (Grid 12) := box12898_2_gram8_rightRows.map Grid.ofRows
private theorem box12898_2_gram8_right_eq : splitChild? row12898Orientation.signs box12898_2_gram2_right 0 0 7 8 (89730909331224) true = box12898_2_gram8_right := by decide +kernel

private def box12898_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram8_left.bind (run row12898Orientation.signs 2 0x71a881a7))).map Grid.toRows)
private def box12898_2_gram9_run0 : Option (Grid 12) := box12898_2_gram9_run0Rows.map Grid.ofRows
private theorem box12898_2_gram9_run0_eq : (box12898_2_gram8_left.bind (run row12898Orientation.signs 2 0x71a881a7)) = box12898_2_gram9_run0 := by decide +kernel

private theorem box12898_2_gram9_run : box12898_2_gram8_left.bind (run row12898Orientation.signs 2 0x71a881a7) = box12898_2_gram9_run0 :=
  box12898_2_gram9_run0_eq

def box12898_2_gram9 : Tree 12 := .close 2 0x71a881a7
private theorem box12898_2_gram9_checked : box12898_2_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box12898_2_gram9_run (by decide +kernel)

private def box12898_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram8_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783))).map Grid.toRows)
private def box12898_2_gram10_run0 : Option (Grid 12) := box12898_2_gram10_run0Rows.map Grid.ofRows
private theorem box12898_2_gram10_run0_eq : (box12898_2_gram8_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783)) = box12898_2_gram10_run0 := by decide +kernel

private theorem box12898_2_gram10_run : box12898_2_gram8_right.bind (run row12898Orientation.signs 4 0x91b2b183b3879783) = box12898_2_gram10_run0 :=
  box12898_2_gram10_run0_eq

private def box12898_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram10_run0 0 0 6 7 (86682027774670) false).map Grid.toRows)
private def box12898_2_gram10_left : Option (Grid 12) := box12898_2_gram10_leftRows.map Grid.ofRows
private theorem box12898_2_gram10_left_eq : splitChild? row12898Orientation.signs box12898_2_gram10_run0 0 0 6 7 (86682027774670) false = box12898_2_gram10_left := by decide +kernel

private def box12898_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram10_run0 0 0 6 7 (86682027774670) true).map Grid.toRows)
private def box12898_2_gram10_right : Option (Grid 12) := box12898_2_gram10_rightRows.map Grid.ofRows
private theorem box12898_2_gram10_right_eq : splitChild? row12898Orientation.signs box12898_2_gram10_run0 0 0 6 7 (86682027774670) true = box12898_2_gram10_right := by decide +kernel

private def box12898_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram10_left.bind (run row12898Orientation.signs 17 0x21602130612032102176726360313260613061a76031619881a372b997a6a3767263))).map Grid.toRows)
private def box12898_2_gram11_run0 : Option (Grid 12) := box12898_2_gram11_run0Rows.map Grid.ofRows
private theorem box12898_2_gram11_run0_eq : (box12898_2_gram10_left.bind (run row12898Orientation.signs 17 0x21602130612032102176726360313260613061a76031619881a372b997a6a3767263)) = box12898_2_gram11_run0 := by decide +kernel

private theorem box12898_2_gram11_run : box12898_2_gram10_left.bind (run row12898Orientation.signs 17 0x21602130612032102176726360313260613061a76031619881a372b997a6a3767263) = box12898_2_gram11_run0 :=
  box12898_2_gram11_run0_eq

def box12898_2_gram11 : Tree 12 := .close 17 0x21602130612032102176726360313260613061a76031619881a372b997a6a3767263
private theorem box12898_2_gram11_checked : box12898_2_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box12898_2_gram11_run (by decide +kernel)

private def box12898_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram10_right.bind (run row12898Orientation.signs 23 0x603232a1a261326160313260a2306130631061a7a187a376a27676a1a081603171a8619881a3a063a37661737263))).map Grid.toRows)
private def box12898_2_gram12_run0 : Option (Grid 12) := box12898_2_gram12_run0Rows.map Grid.ofRows
private theorem box12898_2_gram12_run0_eq : (box12898_2_gram10_right.bind (run row12898Orientation.signs 23 0x603232a1a261326160313260a2306130631061a7a187a376a27676a1a081603171a8619881a3a063a37661737263)) = box12898_2_gram12_run0 := by decide +kernel

private theorem box12898_2_gram12_run : box12898_2_gram10_right.bind (run row12898Orientation.signs 23 0x603232a1a261326160313260a2306130631061a7a187a376a27676a1a081603171a8619881a3a063a37661737263) = box12898_2_gram12_run0 :=
  box12898_2_gram12_run0_eq

def box12898_2_gram12 : Tree 12 := .close 23 0x603232a1a261326160313260a2306130631061a7a187a376a27676a1a081603171a8619881a3a063a37661737263
private theorem box12898_2_gram12_checked : box12898_2_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram12_run (by decide +kernel)

def box12898_2_gram10 : Tree 12 := .split 4 0x91b2b183b3879783 6 7 (86682027774670) box12898_2_gram11 box12898_2_gram12
private theorem box12898_2_gram10_checked : box12898_2_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box12898_2_gram10_run box12898_2_gram10_left_eq box12898_2_gram10_right_eq box12898_2_gram11_checked box12898_2_gram12_checked

def box12898_2_gram8 : Tree 12 := .split 0 0x0 7 8 (89730909331224) box12898_2_gram9 box12898_2_gram10
private theorem box12898_2_gram8_checked : box12898_2_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_2_gram8_run box12898_2_gram8_left_eq box12898_2_gram8_right_eq box12898_2_gram9_checked box12898_2_gram10_checked

def box12898_2_gram2 : Tree 12 := .split 3 0x87a170838173 6 7 (63039195157742) box12898_2_gram3 box12898_2_gram8
private theorem box12898_2_gram2_checked : box12898_2_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_2_gram2_run box12898_2_gram2_left_eq box12898_2_gram2_right_eq box12898_2_gram3_checked box12898_2_gram8_checked

private theorem box12898_2_gram13_run : box12898_2_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_2_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_2_gram1_right

private def box12898_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram1_right 0 0 6 7 (63039195157742) false).map Grid.toRows)
private def box12898_2_gram13_left : Option (Grid 12) := box12898_2_gram13_leftRows.map Grid.ofRows
private theorem box12898_2_gram13_left_eq : splitChild? row12898Orientation.signs box12898_2_gram1_right 0 0 6 7 (63039195157742) false = box12898_2_gram13_left := by decide +kernel

private def box12898_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram1_right 0 0 6 7 (63039195157742) true).map Grid.toRows)
private def box12898_2_gram13_right : Option (Grid 12) := box12898_2_gram13_rightRows.map Grid.ofRows
private theorem box12898_2_gram13_right_eq : splitChild? row12898Orientation.signs box12898_2_gram1_right 0 0 6 7 (63039195157742) true = box12898_2_gram13_right := by decide +kernel

private theorem box12898_2_gram14_run : box12898_2_gram13_left.bind (run row12898Orientation.signs 0 0x0) = box12898_2_gram13_left :=
  run_from_zero row12898Orientation.signs 0 box12898_2_gram13_left

private def box12898_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram13_left 0 0 7 8 (165755044501267) false).map Grid.toRows)
private def box12898_2_gram14_left : Option (Grid 12) := box12898_2_gram14_leftRows.map Grid.ofRows
private theorem box12898_2_gram14_left_eq : splitChild? row12898Orientation.signs box12898_2_gram13_left 0 0 7 8 (165755044501267) false = box12898_2_gram14_left := by decide +kernel

private def box12898_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram13_left 0 0 7 8 (165755044501267) true).map Grid.toRows)
private def box12898_2_gram14_right : Option (Grid 12) := box12898_2_gram14_rightRows.map Grid.ofRows
private theorem box12898_2_gram14_right_eq : splitChild? row12898Orientation.signs box12898_2_gram13_left 0 0 7 8 (165755044501267) true = box12898_2_gram14_right := by decide +kernel

private def box12898_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram14_left.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_2_gram15_run0 : Option (Grid 12) := box12898_2_gram15_run0Rows.map Grid.ofRows
private theorem box12898_2_gram15_run0_eq : (box12898_2_gram14_left.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_2_gram15_run0 := by decide +kernel

private theorem box12898_2_gram15_run : box12898_2_gram14_left.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_2_gram15_run0 :=
  box12898_2_gram15_run0_eq

private def box12898_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram15_run0 0 0 6 7 (39396362540814) false).map Grid.toRows)
private def box12898_2_gram15_left : Option (Grid 12) := box12898_2_gram15_leftRows.map Grid.ofRows
private theorem box12898_2_gram15_left_eq : splitChild? row12898Orientation.signs box12898_2_gram15_run0 0 0 6 7 (39396362540814) false = box12898_2_gram15_left := by decide +kernel

private def box12898_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram15_run0 0 0 6 7 (39396362540814) true).map Grid.toRows)
private def box12898_2_gram15_right : Option (Grid 12) := box12898_2_gram15_rightRows.map Grid.ofRows
private theorem box12898_2_gram15_right_eq : splitChild? row12898Orientation.signs box12898_2_gram15_run0 0 0 6 7 (39396362540814) true = box12898_2_gram15_right := by decide +kernel

private def box12898_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram15_left.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_2_gram16_run0 : Option (Grid 12) := box12898_2_gram16_run0Rows.map Grid.ofRows
private theorem box12898_2_gram16_run0_eq : (box12898_2_gram15_left.bind (run row12898Orientation.signs 1 0x7263)) = box12898_2_gram16_run0 := by decide +kernel

private theorem box12898_2_gram16_run : box12898_2_gram15_left.bind (run row12898Orientation.signs 1 0x7263) = box12898_2_gram16_run0 :=
  box12898_2_gram16_run0_eq

private def box12898_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram16_run0 0 0 7 8 (146184471322245) false).map Grid.toRows)
private def box12898_2_gram16_left : Option (Grid 12) := box12898_2_gram16_leftRows.map Grid.ofRows
private theorem box12898_2_gram16_left_eq : splitChild? row12898Orientation.signs box12898_2_gram16_run0 0 0 7 8 (146184471322245) false = box12898_2_gram16_left := by decide +kernel

private def box12898_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram16_run0 0 0 7 8 (146184471322245) true).map Grid.toRows)
private def box12898_2_gram16_right : Option (Grid 12) := box12898_2_gram16_rightRows.map Grid.ofRows
private theorem box12898_2_gram16_right_eq : splitChild? row12898Orientation.signs box12898_2_gram16_run0 0 0 7 8 (146184471322245) true = box12898_2_gram16_right := by decide +kernel

private def box12898_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram16_left.bind (run row12898Orientation.signs 16 0x321032b993b72197729597217230213075b932b993b893b7b387978697837083))).map Grid.toRows)
private def box12898_2_gram17_run0 : Option (Grid 12) := box12898_2_gram17_run0Rows.map Grid.ofRows
private theorem box12898_2_gram17_run0_eq : (box12898_2_gram16_left.bind (run row12898Orientation.signs 16 0x321032b993b72197729597217230213075b932b993b893b7b387978697837083)) = box12898_2_gram17_run0 := by decide +kernel

private theorem box12898_2_gram17_run : box12898_2_gram16_left.bind (run row12898Orientation.signs 16 0x321032b993b72197729597217230213075b932b993b893b7b387978697837083) = box12898_2_gram17_run0 :=
  box12898_2_gram17_run0_eq

def box12898_2_gram17 : Tree 12 := .close 16 0x321032b993b72197729597217230213075b932b993b893b7b387978697837083
private theorem box12898_2_gram17_checked : box12898_2_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_2_gram17_run (by decide +kernel)

private def box12898_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram16_right.bind (run row12898Orientation.signs 12 0x97212130321032b92197978393b2917272b9b38797869783))).map Grid.toRows)
private def box12898_2_gram18_run0 : Option (Grid 12) := box12898_2_gram18_run0Rows.map Grid.ofRows
private theorem box12898_2_gram18_run0_eq : (box12898_2_gram16_right.bind (run row12898Orientation.signs 12 0x97212130321032b92197978393b2917272b9b38797869783)) = box12898_2_gram18_run0 := by decide +kernel

private theorem box12898_2_gram18_run : box12898_2_gram16_right.bind (run row12898Orientation.signs 12 0x97212130321032b92197978393b2917272b9b38797869783) = box12898_2_gram18_run0 :=
  box12898_2_gram18_run0_eq

def box12898_2_gram18 : Tree 12 := .close 12 0x97212130321032b92197978393b2917272b9b38797869783
private theorem box12898_2_gram18_checked : box12898_2_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram18_run (by decide +kernel)

def box12898_2_gram16 : Tree 12 := .split 1 0x7263 7 8 (146184471322245) box12898_2_gram17 box12898_2_gram18
private theorem box12898_2_gram16_checked : box12898_2_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box12898_2_gram16_run box12898_2_gram16_left_eq box12898_2_gram16_right_eq box12898_2_gram17_checked box12898_2_gram18_checked

private def box12898_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram15_right.bind (run row12898Orientation.signs 5 0xb18381a39786a3767263))).map Grid.toRows)
private def box12898_2_gram19_run0 : Option (Grid 12) := box12898_2_gram19_run0Rows.map Grid.ofRows
private theorem box12898_2_gram19_run0_eq : (box12898_2_gram15_right.bind (run row12898Orientation.signs 5 0xb18381a39786a3767263)) = box12898_2_gram19_run0 := by decide +kernel

private theorem box12898_2_gram19_run : box12898_2_gram15_right.bind (run row12898Orientation.signs 5 0xb18381a39786a3767263) = box12898_2_gram19_run0 :=
  box12898_2_gram19_run0_eq

private def box12898_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram19_run0 0 0 7 8 (146184471322245) false).map Grid.toRows)
private def box12898_2_gram19_left : Option (Grid 12) := box12898_2_gram19_leftRows.map Grid.ofRows
private theorem box12898_2_gram19_left_eq : splitChild? row12898Orientation.signs box12898_2_gram19_run0 0 0 7 8 (146184471322245) false = box12898_2_gram19_left := by decide +kernel

private def box12898_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram19_run0 0 0 7 8 (146184471322245) true).map Grid.toRows)
private def box12898_2_gram19_right : Option (Grid 12) := box12898_2_gram19_rightRows.map Grid.ofRows
private theorem box12898_2_gram19_right_eq : splitChild? row12898Orientation.signs box12898_2_gram19_run0 0 0 7 8 (146184471322245) true = box12898_2_gram19_right := by decide +kernel

private def box12898_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram19_left.bind (run row12898Orientation.signs 8 0x72b96198978393b291b2b387b1878173))).map Grid.toRows)
private def box12898_2_gram20_run0 : Option (Grid 12) := box12898_2_gram20_run0Rows.map Grid.ofRows
private theorem box12898_2_gram20_run0_eq : (box12898_2_gram19_left.bind (run row12898Orientation.signs 8 0x72b96198978393b291b2b387b1878173)) = box12898_2_gram20_run0 := by decide +kernel

private theorem box12898_2_gram20_run : box12898_2_gram19_left.bind (run row12898Orientation.signs 8 0x72b96198978393b291b2b387b1878173) = box12898_2_gram20_run0 :=
  box12898_2_gram20_run0_eq

private def box12898_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram20_run0 0 0 6 7 (51217778849278) false).map Grid.toRows)
private def box12898_2_gram20_left : Option (Grid 12) := box12898_2_gram20_leftRows.map Grid.ofRows
private theorem box12898_2_gram20_left_eq : splitChild? row12898Orientation.signs box12898_2_gram20_run0 0 0 6 7 (51217778849278) false = box12898_2_gram20_left := by decide +kernel

private def box12898_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram20_run0 0 0 6 7 (51217778849278) true).map Grid.toRows)
private def box12898_2_gram20_right : Option (Grid 12) := box12898_2_gram20_rightRows.map Grid.ofRows
private theorem box12898_2_gram20_right_eq : splitChild? row12898Orientation.signs box12898_2_gram20_run0 0 0 6 7 (51217778849278) true = box12898_2_gram20_right := by decide +kernel

private def box12898_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram20_left.bind (run row12898Orientation.signs 10 0x9271726197212130321032b993b7619721979786))).map Grid.toRows)
private def box12898_2_gram21_run0 : Option (Grid 12) := box12898_2_gram21_run0Rows.map Grid.ofRows
private theorem box12898_2_gram21_run0_eq : (box12898_2_gram20_left.bind (run row12898Orientation.signs 10 0x9271726197212130321032b993b7619721979786)) = box12898_2_gram21_run0 := by decide +kernel

private theorem box12898_2_gram21_run : box12898_2_gram20_left.bind (run row12898Orientation.signs 10 0x9271726197212130321032b993b7619721979786) = box12898_2_gram21_run0 :=
  box12898_2_gram21_run0_eq

def box12898_2_gram21 : Tree 12 := .close 10 0x9271726197212130321032b993b7619721979786
private theorem box12898_2_gram21_checked : box12898_2_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box12898_2_gram21_run (by decide +kernel)

private def box12898_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram20_right.bind (run row12898Orientation.signs 11 0x1063617260727062726160312130321061a721979786))).map Grid.toRows)
private def box12898_2_gram22_run0 : Option (Grid 12) := box12898_2_gram22_run0Rows.map Grid.ofRows
private theorem box12898_2_gram22_run0_eq : (box12898_2_gram20_right.bind (run row12898Orientation.signs 11 0x1063617260727062726160312130321061a721979786)) = box12898_2_gram22_run0 := by decide +kernel

private theorem box12898_2_gram22_run : box12898_2_gram20_right.bind (run row12898Orientation.signs 11 0x1063617260727062726160312130321061a721979786) = box12898_2_gram22_run0 :=
  box12898_2_gram22_run0_eq

def box12898_2_gram22 : Tree 12 := .close 11 0x1063617260727062726160312130321061a721979786
private theorem box12898_2_gram22_checked : box12898_2_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram22_run (by decide +kernel)

def box12898_2_gram20 : Tree 12 := .split 8 0x72b96198978393b291b2b387b1878173 6 7 (51217778849278) box12898_2_gram21 box12898_2_gram22
private theorem box12898_2_gram20_checked : box12898_2_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box12898_2_gram20_run box12898_2_gram20_left_eq box12898_2_gram20_right_eq box12898_2_gram21_checked box12898_2_gram22_checked

private def box12898_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram19_right.bind (run row12898Orientation.signs 18 0x72a17291a271a24197212130321032b92197978393b2a231213072b932b9b38797869783))).map Grid.toRows)
private def box12898_2_gram23_run0 : Option (Grid 12) := box12898_2_gram23_run0Rows.map Grid.ofRows
private theorem box12898_2_gram23_run0_eq : (box12898_2_gram19_right.bind (run row12898Orientation.signs 18 0x72a17291a271a24197212130321032b92197978393b2a231213072b932b9b38797869783)) = box12898_2_gram23_run0 := by decide +kernel

private theorem box12898_2_gram23_run : box12898_2_gram19_right.bind (run row12898Orientation.signs 18 0x72a17291a271a24197212130321032b92197978393b2a231213072b932b9b38797869783) = box12898_2_gram23_run0 :=
  box12898_2_gram23_run0_eq

def box12898_2_gram23 : Tree 12 := .close 18 0x72a17291a271a24197212130321032b92197978393b2a231213072b932b9b38797869783
private theorem box12898_2_gram23_checked : box12898_2_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram23_run (by decide +kernel)

def box12898_2_gram19 : Tree 12 := .split 5 0xb18381a39786a3767263 7 8 (146184471322245) box12898_2_gram20 box12898_2_gram23
private theorem box12898_2_gram19_checked : box12898_2_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box12898_2_gram19_run box12898_2_gram19_left_eq box12898_2_gram19_right_eq box12898_2_gram20_checked box12898_2_gram23_checked

def box12898_2_gram15 : Tree 12 := .split 2 0x93b8b387 6 7 (39396362540814) box12898_2_gram16 box12898_2_gram19
private theorem box12898_2_gram15_checked : box12898_2_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box12898_2_gram15_run box12898_2_gram15_left_eq box12898_2_gram15_right_eq box12898_2_gram16_checked box12898_2_gram19_checked

private def box12898_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram14_right.bind (run row12898Orientation.signs 28 0x21979783726393b22130321072b921979783726393b297212130321072b932b99783726393b22130321032b993b2213032b993b8b3879786))).map Grid.toRows)
private def box12898_2_gram24_run0 : Option (Grid 12) := box12898_2_gram24_run0Rows.map Grid.ofRows
private theorem box12898_2_gram24_run0_eq : (box12898_2_gram14_right.bind (run row12898Orientation.signs 28 0x21979783726393b22130321072b921979783726393b297212130321072b932b99783726393b22130321032b993b2213032b993b8b3879786)) = box12898_2_gram24_run0 := by decide +kernel

private theorem box12898_2_gram24_run : box12898_2_gram14_right.bind (run row12898Orientation.signs 28 0x21979783726393b22130321072b921979783726393b297212130321072b932b99783726393b22130321032b993b2213032b993b8b3879786) = box12898_2_gram24_run0 :=
  box12898_2_gram24_run0_eq

def box12898_2_gram24 : Tree 12 := .close 28 0x21979783726393b22130321072b921979783726393b297212130321072b932b99783726393b22130321032b993b2213032b993b8b3879786
private theorem box12898_2_gram24_checked : box12898_2_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram24_run (by decide +kernel)

def box12898_2_gram14 : Tree 12 := .split 0 0x0 7 8 (165755044501267) box12898_2_gram15 box12898_2_gram24
private theorem box12898_2_gram14_checked : box12898_2_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box12898_2_gram14_run box12898_2_gram14_left_eq box12898_2_gram14_right_eq box12898_2_gram15_checked box12898_2_gram24_checked

private theorem box12898_2_gram25_run : box12898_2_gram13_right.bind (run row12898Orientation.signs 0 0x0) = box12898_2_gram13_right :=
  run_from_zero row12898Orientation.signs 0 box12898_2_gram13_right

private def box12898_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram13_right 0 0 7 8 (152809264059370) false).map Grid.toRows)
private def box12898_2_gram25_left : Option (Grid 12) := box12898_2_gram25_leftRows.map Grid.ofRows
private theorem box12898_2_gram25_left_eq : splitChild? row12898Orientation.signs box12898_2_gram13_right 0 0 7 8 (152809264059370) false = box12898_2_gram25_left := by decide +kernel

private def box12898_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram13_right 0 0 7 8 (152809264059370) true).map Grid.toRows)
private def box12898_2_gram25_right : Option (Grid 12) := box12898_2_gram25_rightRows.map Grid.ofRows
private theorem box12898_2_gram25_right_eq : splitChild? row12898Orientation.signs box12898_2_gram13_right 0 0 7 8 (152809264059370) true = box12898_2_gram25_right := by decide +kernel

private def box12898_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram25_left.bind (run row12898Orientation.signs 5 0x91b2b183b387b1878173))).map Grid.toRows)
private def box12898_2_gram26_run0 : Option (Grid 12) := box12898_2_gram26_run0Rows.map Grid.ofRows
private theorem box12898_2_gram26_run0_eq : (box12898_2_gram25_left.bind (run row12898Orientation.signs 5 0x91b2b183b387b1878173)) = box12898_2_gram26_run0 := by decide +kernel

private theorem box12898_2_gram26_run : box12898_2_gram25_left.bind (run row12898Orientation.signs 5 0x91b2b183b387b1878173) = box12898_2_gram26_run0 :=
  box12898_2_gram26_run0_eq

private def box12898_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram26_run0 0 0 6 7 (86682027774670) false).map Grid.toRows)
private def box12898_2_gram26_left : Option (Grid 12) := box12898_2_gram26_leftRows.map Grid.ofRows
private theorem box12898_2_gram26_left_eq : splitChild? row12898Orientation.signs box12898_2_gram26_run0 0 0 6 7 (86682027774670) false = box12898_2_gram26_left := by decide +kernel

private def box12898_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_2_gram26_run0 0 0 6 7 (86682027774670) true).map Grid.toRows)
private def box12898_2_gram26_right : Option (Grid 12) := box12898_2_gram26_rightRows.map Grid.ofRows
private theorem box12898_2_gram26_right_eq : splitChild? row12898Orientation.signs box12898_2_gram26_run0 0 0 6 7 (86682027774670) true = box12898_2_gram26_right := by decide +kernel

private def box12898_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram26_left.bind (run row12898Orientation.signs 19 0x80b7b073807370636072b062706272616031613061a76031619881a372b9b6879786a3767263))).map Grid.toRows)
private def box12898_2_gram27_run0 : Option (Grid 12) := box12898_2_gram27_run0Rows.map Grid.ofRows
private theorem box12898_2_gram27_run0_eq : (box12898_2_gram26_left.bind (run row12898Orientation.signs 19 0x80b7b073807370636072b062706272616031613061a76031619881a372b9b6879786a3767263)) = box12898_2_gram27_run0 := by decide +kernel

private theorem box12898_2_gram27_run : box12898_2_gram26_left.bind (run row12898Orientation.signs 19 0x80b7b073807370636072b062706272616031613061a76031619881a372b9b6879786a3767263) = box12898_2_gram27_run0 :=
  box12898_2_gram27_run0_eq

def box12898_2_gram27 : Tree 12 := .close 19 0x80b7b073807370636072b062706272616031613061a76031619881a372b9b6879786a3767263
private theorem box12898_2_gram27_checked : box12898_2_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box12898_2_gram27_run (by decide +kernel)

private def box12898_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram26_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_2_gram28_run0 : Option (Grid 12) := box12898_2_gram28_run0Rows.map Grid.ofRows
private theorem box12898_2_gram28_run0_eq : (box12898_2_gram26_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_2_gram28_run0 := by decide +kernel

private theorem box12898_2_gram28_run : box12898_2_gram26_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_2_gram28_run0 :=
  box12898_2_gram28_run0_eq

def box12898_2_gram28 : Tree 12 := .close 1 0x8076
private theorem box12898_2_gram28_checked : box12898_2_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram28_run (by decide +kernel)

def box12898_2_gram26 : Tree 12 := .split 5 0x91b2b183b387b1878173 6 7 (86682027774670) box12898_2_gram27 box12898_2_gram28
private theorem box12898_2_gram26_checked : box12898_2_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box12898_2_gram26_run box12898_2_gram26_left_eq box12898_2_gram26_right_eq box12898_2_gram27_checked box12898_2_gram28_checked

private def box12898_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram25_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_2_gram29_run0 : Option (Grid 12) := box12898_2_gram29_run0Rows.map Grid.ofRows
private theorem box12898_2_gram29_run0_eq : (box12898_2_gram25_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_2_gram29_run0 := by decide +kernel

private theorem box12898_2_gram29_run : box12898_2_gram25_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_2_gram29_run0 :=
  box12898_2_gram29_run0_eq

def box12898_2_gram29 : Tree 12 := .close 1 0x8076
private theorem box12898_2_gram29_checked : box12898_2_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram29_run (by decide +kernel)

def box12898_2_gram25 : Tree 12 := .split 0 0x0 7 8 (152809264059370) box12898_2_gram26 box12898_2_gram29
private theorem box12898_2_gram25_checked : box12898_2_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box12898_2_gram25_run box12898_2_gram25_left_eq box12898_2_gram25_right_eq box12898_2_gram26_checked box12898_2_gram29_checked

def box12898_2_gram13 : Tree 12 := .split 0 0x0 6 7 (63039195157742) box12898_2_gram14 box12898_2_gram25
private theorem box12898_2_gram13_checked : box12898_2_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_2_gram13_run box12898_2_gram13_left_eq box12898_2_gram13_right_eq box12898_2_gram14_checked box12898_2_gram25_checked

def box12898_2_gram1 : Tree 12 := .split 0 0x0 7 8 (126613898143223) box12898_2_gram2 box12898_2_gram13
private theorem box12898_2_gram1_checked : box12898_2_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_2_gram1_run box12898_2_gram1_left_eq box12898_2_gram1_right_eq box12898_2_gram2_checked box12898_2_gram13_checked

private def box12898_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_2_gram0_right.bind (run row12898Orientation.signs 13 0x619491b264a1649884966194b18364a161a7b376817361738763))).map Grid.toRows)
private def box12898_2_gram30_run0 : Option (Grid 12) := box12898_2_gram30_run0Rows.map Grid.ofRows
private theorem box12898_2_gram30_run0_eq : (box12898_2_gram0_right.bind (run row12898Orientation.signs 13 0x619491b264a1649884966194b18364a161a7b376817361738763)) = box12898_2_gram30_run0 := by decide +kernel

private theorem box12898_2_gram30_run : box12898_2_gram0_right.bind (run row12898Orientation.signs 13 0x619491b264a1649884966194b18364a161a7b376817361738763) = box12898_2_gram30_run0 :=
  box12898_2_gram30_run0_eq

def box12898_2_gram30 : Tree 12 := .close 13 0x619491b264a1649884966194b18364a161a7b376817361738763
private theorem box12898_2_gram30_checked : box12898_2_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_2_gram30_run (by decide +kernel)

def box12898_2_gram0 : Tree 12 := .split 7 0x613021306032326060323260b295 6 7 (110324860391599) box12898_2_gram1 box12898_2_gram30
private theorem box12898_2_gram0_checked : box12898_2_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_2_start = true :=
  Tree.checkToFrom_split_eq box12898_2_gram0_run box12898_2_gram0_left_eq box12898_2_gram0_right_eq box12898_2_gram1_checked box12898_2_gram30_checked

def box12898_2 : CoherenceTree 12 := .box box12898_2_gram0

theorem box12898_2_checked : box12898_2.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12898_2_gram0)
    box12898_2_start_eq box12898_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
