module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds

/-! # Gram checks for row 12898 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173))).map Grid.toRows)
private def box12898_15_gram2_run0 : Option (Grid 12) := box12898_15_gram2_run0Rows.map Grid.ofRows
private theorem box12898_15_gram2_run0_eq : (box12898_15_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173)) = box12898_15_gram2_run0 := by decide +kernel

private theorem box12898_15_gram2_run : box12898_15_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173) = box12898_15_gram2_run0 :=
  box12898_15_gram2_run0_eq

private def box12898_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram2_run0 0 0 6 7 (74831993377561) false).map Grid.toRows)
private def box12898_15_gram2_left : Option (Grid 12) := box12898_15_gram2_leftRows.map Grid.ofRows
private theorem box12898_15_gram2_left_eq : splitChild? row12898Orientation.signs box12898_15_gram2_run0 0 0 6 7 (74831993377561) false = box12898_15_gram2_left := by decide +kernel

private def box12898_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram2_run0 0 0 6 7 (74831993377561) true).map Grid.toRows)
private def box12898_15_gram2_right : Option (Grid 12) := box12898_15_gram2_rightRows.map Grid.ofRows
private theorem box12898_15_gram2_right_eq : splitChild? row12898Orientation.signs box12898_15_gram2_run0 0 0 6 7 (74831993377561) true = box12898_15_gram2_right := by decide +kernel

private theorem box12898_15_gram3_run : box12898_15_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram2_left

private def box12898_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram2_left 0 0 7 8 (75518390487554) false).map Grid.toRows)
private def box12898_15_gram3_left : Option (Grid 12) := box12898_15_gram3_leftRows.map Grid.ofRows
private theorem box12898_15_gram3_left_eq : splitChild? row12898Orientation.signs box12898_15_gram2_left 0 0 7 8 (75518390487554) false = box12898_15_gram3_left := by decide +kernel

private def box12898_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram2_left 0 0 7 8 (75518390487554) true).map Grid.toRows)
private def box12898_15_gram3_right : Option (Grid 12) := box12898_15_gram3_rightRows.map Grid.ofRows
private theorem box12898_15_gram3_right_eq : splitChild? row12898Orientation.signs box12898_15_gram2_left 0 0 7 8 (75518390487554) true = box12898_15_gram3_right := by decide +kernel

private def box12898_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram3_left.bind (run row12898Orientation.signs 8 0x71a881a7a18787b3a87171a881a7b387))).map Grid.toRows)
private def box12898_15_gram4_run0 : Option (Grid 12) := box12898_15_gram4_run0Rows.map Grid.ofRows
private theorem box12898_15_gram4_run0_eq : (box12898_15_gram3_left.bind (run row12898Orientation.signs 8 0x71a881a7a18787b3a87171a881a7b387)) = box12898_15_gram4_run0 := by decide +kernel

private theorem box12898_15_gram4_run : box12898_15_gram3_left.bind (run row12898Orientation.signs 8 0x71a881a7a18787b3a87171a881a7b387) = box12898_15_gram4_run0 :=
  box12898_15_gram4_run0_eq

def box12898_15_gram4 : Tree 12 := .close 8 0x71a881a7a18787b3a87171a881a7b387
private theorem box12898_15_gram4_checked : box12898_15_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram4_run (by decide +kernel)

private theorem box12898_15_gram5_run : box12898_15_gram3_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram3_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram3_right

private def box12898_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram3_right 0 0 6 7 (52354182665581) false).map Grid.toRows)
private def box12898_15_gram5_left : Option (Grid 12) := box12898_15_gram5_leftRows.map Grid.ofRows
private theorem box12898_15_gram5_left_eq : splitChild? row12898Orientation.signs box12898_15_gram3_right 0 0 6 7 (52354182665581) false = box12898_15_gram5_left := by decide +kernel

private def box12898_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram3_right 0 0 6 7 (52354182665581) true).map Grid.toRows)
private def box12898_15_gram5_right : Option (Grid 12) := box12898_15_gram5_rightRows.map Grid.ofRows
private theorem box12898_15_gram5_right_eq : splitChild? row12898Orientation.signs box12898_15_gram3_right 0 0 6 7 (52354182665581) true = box12898_15_gram5_right := by decide +kernel

private theorem box12898_15_gram6_run : box12898_15_gram5_left.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram5_left :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram5_left

private def box12898_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram5_left 0 0 7 8 (96400643942885) false).map Grid.toRows)
private def box12898_15_gram6_left : Option (Grid 12) := box12898_15_gram6_leftRows.map Grid.ofRows
private theorem box12898_15_gram6_left_eq : splitChild? row12898Orientation.signs box12898_15_gram5_left 0 0 7 8 (96400643942885) false = box12898_15_gram6_left := by decide +kernel

private def box12898_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram5_left 0 0 7 8 (96400643942885) true).map Grid.toRows)
private def box12898_15_gram6_right : Option (Grid 12) := box12898_15_gram6_rightRows.map Grid.ofRows
private theorem box12898_15_gram6_right_eq : splitChild? row12898Orientation.signs box12898_15_gram5_left 0 0 7 8 (96400643942885) true = box12898_15_gram6_right := by decide +kernel

private def box12898_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram6_left.bind (run row12898Orientation.signs 13 0x64988496649884966498849664a3a37663b8b687b673b3879786))).map Grid.toRows)
private def box12898_15_gram7_run0 : Option (Grid 12) := box12898_15_gram7_run0Rows.map Grid.ofRows
private theorem box12898_15_gram7_run0_eq : (box12898_15_gram6_left.bind (run row12898Orientation.signs 13 0x64988496649884966498849664a3a37663b8b687b673b3879786)) = box12898_15_gram7_run0 := by decide +kernel

private theorem box12898_15_gram7_run : box12898_15_gram6_left.bind (run row12898Orientation.signs 13 0x64988496649884966498849664a3a37663b8b687b673b3879786) = box12898_15_gram7_run0 :=
  box12898_15_gram7_run0_eq

private def box12898_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram7_run0 0 0 6 7 (41115277309591) false).map Grid.toRows)
private def box12898_15_gram7_left : Option (Grid 12) := box12898_15_gram7_leftRows.map Grid.ofRows
private theorem box12898_15_gram7_left_eq : splitChild? row12898Orientation.signs box12898_15_gram7_run0 0 0 6 7 (41115277309591) false = box12898_15_gram7_left := by decide +kernel

private def box12898_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram7_run0 0 0 6 7 (41115277309591) true).map Grid.toRows)
private def box12898_15_gram7_right : Option (Grid 12) := box12898_15_gram7_rightRows.map Grid.ofRows
private theorem box12898_15_gram7_right_eq : splitChild? row12898Orientation.signs box12898_15_gram7_run0 0 0 6 7 (41115277309591) true = box12898_15_gram7_right := by decide +kernel

private def box12898_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram7_left.bind (run row12898Orientation.signs 22 0x976464a37463a3b863b8649884a7ba87b687879684967496ba7664a364a9b68797a674a69786a976a876a376))).map Grid.toRows)
private def box12898_15_gram8_run0 : Option (Grid 12) := box12898_15_gram8_run0Rows.map Grid.ofRows
private theorem box12898_15_gram8_run0_eq : (box12898_15_gram7_left.bind (run row12898Orientation.signs 22 0x976464a37463a3b863b8649884a7ba87b687879684967496ba7664a364a9b68797a674a69786a976a876a376)) = box12898_15_gram8_run0 := by decide +kernel

private theorem box12898_15_gram8_run : box12898_15_gram7_left.bind (run row12898Orientation.signs 22 0x976464a37463a3b863b8649884a7ba87b687879684967496ba7664a364a9b68797a674a69786a976a876a376) = box12898_15_gram8_run0 :=
  box12898_15_gram8_run0_eq

def box12898_15_gram8 : Tree 12 := .close 22 0x976464a37463a3b863b8649884a7ba87b687879684967496ba7664a364a9b68797a674a69786a976a876a376
private theorem box12898_15_gram8_checked : box12898_15_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram8_run (by decide +kernel)

private def box12898_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram7_right.bind (run row12898Orientation.signs 2 0x97a6a976))).map Grid.toRows)
private def box12898_15_gram9_run0 : Option (Grid 12) := box12898_15_gram9_run0Rows.map Grid.ofRows
private theorem box12898_15_gram9_run0_eq : (box12898_15_gram7_right.bind (run row12898Orientation.signs 2 0x97a6a976)) = box12898_15_gram9_run0 := by decide +kernel

private theorem box12898_15_gram9_run : box12898_15_gram7_right.bind (run row12898Orientation.signs 2 0x97a6a976) = box12898_15_gram9_run0 :=
  box12898_15_gram9_run0_eq

def box12898_15_gram9 : Tree 12 := .close 2 0x97a6a976
private theorem box12898_15_gram9_checked : box12898_15_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram9_run (by decide +kernel)

def box12898_15_gram7 : Tree 12 := .split 13 0x64988496649884966498849664a3a37663b8b687b673b3879786 6 7 (41115277309591) box12898_15_gram8 box12898_15_gram9
private theorem box12898_15_gram7_checked : box12898_15_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram7_run box12898_15_gram7_left_eq box12898_15_gram7_right_eq box12898_15_gram8_checked box12898_15_gram9_checked

private def box12898_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram6_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_15_gram10_run0 : Option (Grid 12) := box12898_15_gram10_run0Rows.map Grid.ofRows
private theorem box12898_15_gram10_run0_eq : (box12898_15_gram6_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_15_gram10_run0 := by decide +kernel

private theorem box12898_15_gram10_run : box12898_15_gram6_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_15_gram10_run0 :=
  box12898_15_gram10_run0_eq

private def box12898_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram10_run0 0 0 6 7 (41115277309591) false).map Grid.toRows)
private def box12898_15_gram10_left : Option (Grid 12) := box12898_15_gram10_leftRows.map Grid.ofRows
private theorem box12898_15_gram10_left_eq : splitChild? row12898Orientation.signs box12898_15_gram10_run0 0 0 6 7 (41115277309591) false = box12898_15_gram10_left := by decide +kernel

private def box12898_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram10_run0 0 0 6 7 (41115277309591) true).map Grid.toRows)
private def box12898_15_gram10_right : Option (Grid 12) := box12898_15_gram10_rightRows.map Grid.ofRows
private theorem box12898_15_gram10_right_eq : splitChild? row12898Orientation.signs box12898_15_gram10_run0 0 0 6 7 (41115277309591) true = box12898_15_gram10_right := by decide +kernel

private def box12898_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram10_left.bind (run row12898Orientation.signs 23 0x769464a37483847384967496a37697a4a964649363b8649843a784967496937664a3b673a37663b8b6879786b673))).map Grid.toRows)
private def box12898_15_gram11_run0 : Option (Grid 12) := box12898_15_gram11_run0Rows.map Grid.ofRows
private theorem box12898_15_gram11_run0_eq : (box12898_15_gram10_left.bind (run row12898Orientation.signs 23 0x769464a37483847384967496a37697a4a964649363b8649843a784967496937664a3b673a37663b8b6879786b673)) = box12898_15_gram11_run0 := by decide +kernel

private theorem box12898_15_gram11_run : box12898_15_gram10_left.bind (run row12898Orientation.signs 23 0x769464a37483847384967496a37697a4a964649363b8649843a784967496937664a3b673a37663b8b6879786b673) = box12898_15_gram11_run0 :=
  box12898_15_gram11_run0_eq

def box12898_15_gram11 : Tree 12 := .close 23 0x769464a37483847384967496a37697a4a964649363b8649843a784967496937664a3b673a37663b8b6879786b673
private theorem box12898_15_gram11_checked : box12898_15_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram11_run (by decide +kernel)

private def box12898_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram10_right.bind (run row12898Orientation.signs 32 0x31203276217672957263321075b963b8b987b687b38787962176619797a6a97691766194917264a77496978664a397837263326061309386a376607363b8b68797a6b673))).map Grid.toRows)
private def box12898_15_gram12_run0 : Option (Grid 12) := box12898_15_gram12_run0Rows.map Grid.ofRows
private theorem box12898_15_gram12_run0_eq : (box12898_15_gram10_right.bind (run row12898Orientation.signs 32 0x31203276217672957263321075b963b8b987b687b38787962176619797a6a97691766194917264a77496978664a397837263326061309386a376607363b8b68797a6b673)) = box12898_15_gram12_run0 := by decide +kernel

private def box12898_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram12_run0.bind (run row12898Orientation.signs 2 0x31203276))).map Grid.toRows)
private def box12898_15_gram12_run32 : Option (Grid 12) := box12898_15_gram12_run32Rows.map Grid.ofRows
private theorem box12898_15_gram12_run32_eq : (box12898_15_gram12_run0.bind (run row12898Orientation.signs 2 0x31203276)) = box12898_15_gram12_run32 := by decide +kernel

private theorem box12898_15_gram12_run : box12898_15_gram10_right.bind (run row12898Orientation.signs 34 0x31203276217672957263321075b963b8b987b687b38787962176619797a6a97691766194917264a77496978664a397837263326061309386a376607363b8b68797a6b673) = box12898_15_gram12_run32 :=
  run_from_eq row12898Orientation.signs 32 2 0x31203276217672957263321075b963b8b987b687b38787962176619797a6a97691766194917264a77496978664a397837263326061309386a376607363b8b68797a6b673 box12898_15_gram12_run0_eq (box12898_15_gram12_run32_eq)

def box12898_15_gram12 : Tree 12 := .close 34 0x31203276217672957263321075b963b8b987b687b38787962176619797a6a97691766194917264a77496978664a397837263326061309386a376607363b8b68797a6b673
private theorem box12898_15_gram12_checked : box12898_15_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram12_run (by decide +kernel)

def box12898_15_gram10 : Tree 12 := .split 1 0xb387 6 7 (41115277309591) box12898_15_gram11 box12898_15_gram12
private theorem box12898_15_gram10_checked : box12898_15_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram10_run box12898_15_gram10_left_eq box12898_15_gram10_right_eq box12898_15_gram11_checked box12898_15_gram12_checked

def box12898_15_gram6 : Tree 12 := .split 0 0x0 7 8 (96400643942885) box12898_15_gram7 box12898_15_gram10
private theorem box12898_15_gram6_checked : box12898_15_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram6_run box12898_15_gram6_left_eq box12898_15_gram6_right_eq box12898_15_gram7_checked box12898_15_gram10_checked

private theorem box12898_15_gram13_run : box12898_15_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram5_right

private def box12898_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram5_right 0 0 7 8 (96400643942885) false).map Grid.toRows)
private def box12898_15_gram13_left : Option (Grid 12) := box12898_15_gram13_leftRows.map Grid.ofRows
private theorem box12898_15_gram13_left_eq : splitChild? row12898Orientation.signs box12898_15_gram5_right 0 0 7 8 (96400643942885) false = box12898_15_gram13_left := by decide +kernel

private def box12898_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram5_right 0 0 7 8 (96400643942885) true).map Grid.toRows)
private def box12898_15_gram13_right : Option (Grid 12) := box12898_15_gram13_rightRows.map Grid.ofRows
private theorem box12898_15_gram13_right_eq : splitChild? row12898Orientation.signs box12898_15_gram5_right 0 0 7 8 (96400643942885) true = box12898_15_gram13_right := by decide +kernel

private def box12898_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram13_left.bind (run row12898Orientation.signs 8 0xa1877183817371a881a7a187a8768173))).map Grid.toRows)
private def box12898_15_gram14_run0 : Option (Grid 12) := box12898_15_gram14_run0Rows.map Grid.ofRows
private theorem box12898_15_gram14_run0_eq : (box12898_15_gram13_left.bind (run row12898Orientation.signs 8 0xa1877183817371a881a7a187a8768173)) = box12898_15_gram14_run0 := by decide +kernel

private theorem box12898_15_gram14_run : box12898_15_gram13_left.bind (run row12898Orientation.signs 8 0xa1877183817371a881a7a187a8768173) = box12898_15_gram14_run0 :=
  box12898_15_gram14_run0_eq

def box12898_15_gram14 : Tree 12 := .close 8 0xa1877183817371a881a7a187a8768173
private theorem box12898_15_gram14_checked : box12898_15_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram14_run (by decide +kernel)

private def box12898_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram13_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_15_gram15_run0 : Option (Grid 12) := box12898_15_gram15_run0Rows.map Grid.ofRows
private theorem box12898_15_gram15_run0_eq : (box12898_15_gram13_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_15_gram15_run0 := by decide +kernel

private theorem box12898_15_gram15_run : box12898_15_gram13_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_15_gram15_run0 :=
  box12898_15_gram15_run0_eq

private def box12898_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram15_run0 0 0 6 7 (63593088021571) false).map Grid.toRows)
private def box12898_15_gram15_left : Option (Grid 12) := box12898_15_gram15_leftRows.map Grid.ofRows
private theorem box12898_15_gram15_left_eq : splitChild? row12898Orientation.signs box12898_15_gram15_run0 0 0 6 7 (63593088021571) false = box12898_15_gram15_left := by decide +kernel

private def box12898_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram15_run0 0 0 6 7 (63593088021571) true).map Grid.toRows)
private def box12898_15_gram15_right : Option (Grid 12) := box12898_15_gram15_rightRows.map Grid.ofRows
private theorem box12898_15_gram15_right_eq : splitChild? row12898Orientation.signs box12898_15_gram15_run0 0 0 6 7 (63593088021571) true = box12898_15_gram15_right := by decide +kernel

private def box12898_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram15_left.bind (run row12898Orientation.signs 4 0x93b7b673638797a6))).map Grid.toRows)
private def box12898_15_gram16_run0 : Option (Grid 12) := box12898_15_gram16_run0Rows.map Grid.ofRows
private theorem box12898_15_gram16_run0_eq : (box12898_15_gram15_left.bind (run row12898Orientation.signs 4 0x93b7b673638797a6)) = box12898_15_gram16_run0 := by decide +kernel

private theorem box12898_15_gram16_run : box12898_15_gram15_left.bind (run row12898Orientation.signs 4 0x93b7b673638797a6) = box12898_15_gram16_run0 :=
  box12898_15_gram16_run0_eq

private def box12898_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram16_run0 0 0 7 8 (106841770670551) false).map Grid.toRows)
private def box12898_15_gram16_left : Option (Grid 12) := box12898_15_gram16_leftRows.map Grid.ofRows
private theorem box12898_15_gram16_left_eq : splitChild? row12898Orientation.signs box12898_15_gram16_run0 0 0 7 8 (106841770670551) false = box12898_15_gram16_left := by decide +kernel

private def box12898_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram16_run0 0 0 7 8 (106841770670551) true).map Grid.toRows)
private def box12898_15_gram16_right : Option (Grid 12) := box12898_15_gram16_rightRows.map Grid.ofRows
private theorem box12898_15_gram16_right_eq : splitChild? row12898Orientation.signs box12898_15_gram16_run0 0 0 7 8 (106841770670551) true = box12898_15_gram16_right := by decide +kernel

private def box12898_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram16_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783))).map Grid.toRows)
private def box12898_15_gram17_run0 : Option (Grid 12) := box12898_15_gram17_run0Rows.map Grid.ofRows
private theorem box12898_15_gram17_run0_eq : (box12898_15_gram16_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783)) = box12898_15_gram17_run0 := by decide +kernel

private theorem box12898_15_gram17_run : box12898_15_gram16_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783) = box12898_15_gram17_run0 :=
  box12898_15_gram17_run0_eq

def box12898_15_gram17 : Tree 12 := .close 5 0x97a6a9869786a8769783
private theorem box12898_15_gram17_checked : box12898_15_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram17_run (by decide +kernel)

private def box12898_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram16_right.bind (run row12898Orientation.signs 32 0x3210219797a6927632767295a963726371632130321075b961972197b98797a6a9769376927691767295619464a3726391723260613075b964a77496b9869786a37697836073726363b893b7b687b387))).map Grid.toRows)
private def box12898_15_gram18_run0 : Option (Grid 12) := box12898_15_gram18_run0Rows.map Grid.ofRows
private theorem box12898_15_gram18_run0_eq : (box12898_15_gram16_right.bind (run row12898Orientation.signs 32 0x3210219797a6927632767295a963726371632130321075b961972197b98797a6a9769376927691767295619464a3726391723260613075b964a77496b9869786a37697836073726363b893b7b687b387)) = box12898_15_gram18_run0 := by decide +kernel

private def box12898_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram18_run0.bind (run row12898Orientation.signs 8 0x3210219797a6927632767295a9637263))).map Grid.toRows)
private def box12898_15_gram18_run32 : Option (Grid 12) := box12898_15_gram18_run32Rows.map Grid.ofRows
private theorem box12898_15_gram18_run32_eq : (box12898_15_gram18_run0.bind (run row12898Orientation.signs 8 0x3210219797a6927632767295a9637263)) = box12898_15_gram18_run32 := by decide +kernel

private theorem box12898_15_gram18_run : box12898_15_gram16_right.bind (run row12898Orientation.signs 40 0x3210219797a6927632767295a963726371632130321075b961972197b98797a6a9769376927691767295619464a3726391723260613075b964a77496b9869786a37697836073726363b893b7b687b387) = box12898_15_gram18_run32 :=
  run_from_eq row12898Orientation.signs 32 8 0x3210219797a6927632767295a963726371632130321075b961972197b98797a6a9769376927691767295619464a3726391723260613075b964a77496b9869786a37697836073726363b893b7b687b387 box12898_15_gram18_run0_eq (box12898_15_gram18_run32_eq)

def box12898_15_gram18 : Tree 12 := .close 40 0x3210219797a6927632767295a963726371632130321075b961972197b98797a6a9769376927691767295619464a3726391723260613075b964a77496b9869786a37697836073726363b893b7b687b387
private theorem box12898_15_gram18_checked : box12898_15_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram18_run (by decide +kernel)

def box12898_15_gram16 : Tree 12 := .split 4 0x93b7b673638797a6 7 8 (106841770670551) box12898_15_gram17 box12898_15_gram18
private theorem box12898_15_gram16_checked : box12898_15_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram16_run box12898_15_gram16_left_eq box12898_15_gram16_right_eq box12898_15_gram17_checked box12898_15_gram18_checked

private def box12898_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram15_right.bind (run row12898Orientation.signs 5 0x93b7978393b797a66173))).map Grid.toRows)
private def box12898_15_gram19_run0 : Option (Grid 12) := box12898_15_gram19_run0Rows.map Grid.ofRows
private theorem box12898_15_gram19_run0_eq : (box12898_15_gram15_right.bind (run row12898Orientation.signs 5 0x93b7978393b797a66173)) = box12898_15_gram19_run0 := by decide +kernel

private theorem box12898_15_gram19_run : box12898_15_gram15_right.bind (run row12898Orientation.signs 5 0x93b7978393b797a66173) = box12898_15_gram19_run0 :=
  box12898_15_gram19_run0_eq

private def box12898_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram19_run0 0 0 7 8 (106841770670551) false).map Grid.toRows)
private def box12898_15_gram19_left : Option (Grid 12) := box12898_15_gram19_leftRows.map Grid.ofRows
private theorem box12898_15_gram19_left_eq : splitChild? row12898Orientation.signs box12898_15_gram19_run0 0 0 7 8 (106841770670551) false = box12898_15_gram19_left := by decide +kernel

private def box12898_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram19_run0 0 0 7 8 (106841770670551) true).map Grid.toRows)
private def box12898_15_gram19_right : Option (Grid 12) := box12898_15_gram19_rightRows.map Grid.ofRows
private theorem box12898_15_gram19_right_eq : splitChild? row12898Orientation.signs box12898_15_gram19_run0 0 0 7 8 (106841770670551) true = box12898_15_gram19_right := by decide +kernel

private def box12898_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram19_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783))).map Grid.toRows)
private def box12898_15_gram20_run0 : Option (Grid 12) := box12898_15_gram20_run0Rows.map Grid.ofRows
private theorem box12898_15_gram20_run0_eq : (box12898_15_gram19_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783)) = box12898_15_gram20_run0 := by decide +kernel

private theorem box12898_15_gram20_run : box12898_15_gram19_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783) = box12898_15_gram20_run0 :=
  box12898_15_gram20_run0_eq

def box12898_15_gram20 : Tree 12 := .close 5 0x97a6a9869786a8769783
private theorem box12898_15_gram20_checked : box12898_15_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram20_run (by decide +kernel)

private def box12898_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram19_right.bind (run row12898Orientation.signs 32 0x9752729172612130321075b961972197b98797a692767263a97161302130321021767295a9837263326075b963b893b76197b987b68797a69176a983603193b7b6976197b9879387918797a6a983619893b797a6a9769376917671836183978681a3978393b69386a376b687b3876387))).map Grid.toRows)
private def box12898_15_gram21_run0 : Option (Grid 12) := box12898_15_gram21_run0Rows.map Grid.ofRows
private theorem box12898_15_gram21_run0_eq : (box12898_15_gram19_right.bind (run row12898Orientation.signs 32 0x9752729172612130321075b961972197b98797a692767263a97161302130321021767295a9837263326075b963b893b76197b987b68797a69176a983603193b7b6976197b9879387918797a6a983619893b797a6a9769376917671836183978681a3978393b69386a376b687b3876387)) = box12898_15_gram21_run0 := by decide +kernel

private def box12898_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram21_run0.bind (run row12898Orientation.signs 24 0x9752729172612130321075b961972197b98797a692767263a97161302130321021767295a9837263326075b963b893b7))).map Grid.toRows)
private def box12898_15_gram21_run32 : Option (Grid 12) := box12898_15_gram21_run32Rows.map Grid.ofRows
private theorem box12898_15_gram21_run32_eq : (box12898_15_gram21_run0.bind (run row12898Orientation.signs 24 0x9752729172612130321075b961972197b98797a692767263a97161302130321021767295a9837263326075b963b893b7)) = box12898_15_gram21_run32 := by decide +kernel

private theorem box12898_15_gram21_run : box12898_15_gram19_right.bind (run row12898Orientation.signs 56 0x9752729172612130321075b961972197b98797a692767263a97161302130321021767295a9837263326075b963b893b76197b987b68797a69176a983603193b7b6976197b9879387918797a6a983619893b797a6a9769376917671836183978681a3978393b69386a376b687b3876387) = box12898_15_gram21_run32 :=
  run_from_eq row12898Orientation.signs 32 24 0x9752729172612130321075b961972197b98797a692767263a97161302130321021767295a9837263326075b963b893b76197b987b68797a69176a983603193b7b6976197b9879387918797a6a983619893b797a6a9769376917671836183978681a3978393b69386a376b687b3876387 box12898_15_gram21_run0_eq (box12898_15_gram21_run32_eq)

def box12898_15_gram21 : Tree 12 := .close 56 0x9752729172612130321075b961972197b98797a692767263a97161302130321021767295a9837263326075b963b893b76197b987b68797a69176a983603193b7b6976197b9879387918797a6a983619893b797a6a9769376917671836183978681a3978393b69386a376b687b3876387
private theorem box12898_15_gram21_checked : box12898_15_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram21_run (by decide +kernel)

def box12898_15_gram19 : Tree 12 := .split 5 0x93b7978393b797a66173 7 8 (106841770670551) box12898_15_gram20 box12898_15_gram21
private theorem box12898_15_gram19_checked : box12898_15_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram19_run box12898_15_gram19_left_eq box12898_15_gram19_right_eq box12898_15_gram20_checked box12898_15_gram21_checked

def box12898_15_gram15 : Tree 12 := .split 1 0xb387 6 7 (63593088021571) box12898_15_gram16 box12898_15_gram19
private theorem box12898_15_gram15_checked : box12898_15_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram15_run box12898_15_gram15_left_eq box12898_15_gram15_right_eq box12898_15_gram16_checked box12898_15_gram19_checked

def box12898_15_gram13 : Tree 12 := .split 0 0x0 7 8 (96400643942885) box12898_15_gram14 box12898_15_gram15
private theorem box12898_15_gram13_checked : box12898_15_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram13_run box12898_15_gram13_left_eq box12898_15_gram13_right_eq box12898_15_gram14_checked box12898_15_gram15_checked

def box12898_15_gram5 : Tree 12 := .split 0 0x0 6 7 (52354182665581) box12898_15_gram6 box12898_15_gram13
private theorem box12898_15_gram5_checked : box12898_15_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram5_run box12898_15_gram5_left_eq box12898_15_gram5_right_eq box12898_15_gram6_checked box12898_15_gram13_checked

def box12898_15_gram3 : Tree 12 := .split 0 0x0 7 8 (75518390487554) box12898_15_gram4 box12898_15_gram5
private theorem box12898_15_gram3_checked : box12898_15_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram3_run box12898_15_gram3_left_eq box12898_15_gram3_right_eq box12898_15_gram4_checked box12898_15_gram5_checked

private def box12898_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram2_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_15_gram22_run0 : Option (Grid 12) := box12898_15_gram22_run0Rows.map Grid.ofRows
private theorem box12898_15_gram22_run0_eq : (box12898_15_gram2_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_15_gram22_run0 := by decide +kernel

private theorem box12898_15_gram22_run : box12898_15_gram2_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_15_gram22_run0 :=
  box12898_15_gram22_run0_eq

private def box12898_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram22_run0 0 0 7 8 (75518390487554) false).map Grid.toRows)
private def box12898_15_gram22_left : Option (Grid 12) := box12898_15_gram22_leftRows.map Grid.ofRows
private theorem box12898_15_gram22_left_eq : splitChild? row12898Orientation.signs box12898_15_gram22_run0 0 0 7 8 (75518390487554) false = box12898_15_gram22_left := by decide +kernel

private def box12898_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram22_run0 0 0 7 8 (75518390487554) true).map Grid.toRows)
private def box12898_15_gram22_right : Option (Grid 12) := box12898_15_gram22_rightRows.map Grid.ofRows
private theorem box12898_15_gram22_right_eq : splitChild? row12898Orientation.signs box12898_15_gram22_run0 0 0 7 8 (75518390487554) true = box12898_15_gram22_right := by decide +kernel

private def box12898_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram22_left.bind (run row12898Orientation.signs 8 0x71a881a7a18787b3a87171a881a7b387))).map Grid.toRows)
private def box12898_15_gram23_run0 : Option (Grid 12) := box12898_15_gram23_run0Rows.map Grid.ofRows
private theorem box12898_15_gram23_run0_eq : (box12898_15_gram22_left.bind (run row12898Orientation.signs 8 0x71a881a7a18787b3a87171a881a7b387)) = box12898_15_gram23_run0 := by decide +kernel

private theorem box12898_15_gram23_run : box12898_15_gram22_left.bind (run row12898Orientation.signs 8 0x71a881a7a18787b3a87171a881a7b387) = box12898_15_gram23_run0 :=
  box12898_15_gram23_run0_eq

def box12898_15_gram23 : Tree 12 := .close 8 0x71a881a7a18787b3a87171a881a7b387
private theorem box12898_15_gram23_checked : box12898_15_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram23_run (by decide +kernel)

private theorem box12898_15_gram24_run : box12898_15_gram22_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram22_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram22_right

private def box12898_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram22_right 0 0 6 7 (97309804089540) false).map Grid.toRows)
private def box12898_15_gram24_left : Option (Grid 12) := box12898_15_gram24_leftRows.map Grid.ofRows
private theorem box12898_15_gram24_left_eq : splitChild? row12898Orientation.signs box12898_15_gram22_right 0 0 6 7 (97309804089540) false = box12898_15_gram24_left := by decide +kernel

private def box12898_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram22_right 0 0 6 7 (97309804089540) true).map Grid.toRows)
private def box12898_15_gram24_right : Option (Grid 12) := box12898_15_gram24_rightRows.map Grid.ofRows
private theorem box12898_15_gram24_right_eq : splitChild? row12898Orientation.signs box12898_15_gram22_right 0 0 6 7 (97309804089540) true = box12898_15_gram24_right := by decide +kernel

private def box12898_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram24_left.bind (run row12898Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12898_15_gram25_run0 : Option (Grid 12) := box12898_15_gram25_run0Rows.map Grid.ofRows
private theorem box12898_15_gram25_run0_eq : (box12898_15_gram24_left.bind (run row12898Orientation.signs 1 0xa376)) = box12898_15_gram25_run0 := by decide +kernel

private theorem box12898_15_gram25_run : box12898_15_gram24_left.bind (run row12898Orientation.signs 1 0xa376) = box12898_15_gram25_run0 :=
  box12898_15_gram25_run0_eq

private def box12898_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram25_run0 0 0 7 8 (96400643942885) false).map Grid.toRows)
private def box12898_15_gram25_left : Option (Grid 12) := box12898_15_gram25_leftRows.map Grid.ofRows
private theorem box12898_15_gram25_left_eq : splitChild? row12898Orientation.signs box12898_15_gram25_run0 0 0 7 8 (96400643942885) false = box12898_15_gram25_left := by decide +kernel

private def box12898_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram25_run0 0 0 7 8 (96400643942885) true).map Grid.toRows)
private def box12898_15_gram25_right : Option (Grid 12) := box12898_15_gram25_rightRows.map Grid.ofRows
private theorem box12898_15_gram25_right_eq : splitChild? row12898Orientation.signs box12898_15_gram25_run0 0 0 7 8 (96400643942885) true = box12898_15_gram25_right := by decide +kernel

private def box12898_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram25_left.bind (run row12898Orientation.signs 9 0x817387a171a881a7a18781a381a7a3878173))).map Grid.toRows)
private def box12898_15_gram26_run0 : Option (Grid 12) := box12898_15_gram26_run0Rows.map Grid.ofRows
private theorem box12898_15_gram26_run0_eq : (box12898_15_gram25_left.bind (run row12898Orientation.signs 9 0x817387a171a881a7a18781a381a7a3878173)) = box12898_15_gram26_run0 := by decide +kernel

private theorem box12898_15_gram26_run : box12898_15_gram25_left.bind (run row12898Orientation.signs 9 0x817387a171a881a7a18781a381a7a3878173) = box12898_15_gram26_run0 :=
  box12898_15_gram26_run0_eq

def box12898_15_gram26 : Tree 12 := .close 9 0x817387a171a881a7a18781a381a7a3878173
private theorem box12898_15_gram26_checked : box12898_15_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram26_run (by decide +kernel)

private theorem box12898_15_gram27_run : box12898_15_gram25_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram25_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram25_right

private def box12898_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram25_right 0 0 6 7 (86070898733550) false).map Grid.toRows)
private def box12898_15_gram27_left : Option (Grid 12) := box12898_15_gram27_leftRows.map Grid.ofRows
private theorem box12898_15_gram27_left_eq : splitChild? row12898Orientation.signs box12898_15_gram25_right 0 0 6 7 (86070898733550) false = box12898_15_gram27_left := by decide +kernel

private def box12898_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram25_right 0 0 6 7 (86070898733550) true).map Grid.toRows)
private def box12898_15_gram27_right : Option (Grid 12) := box12898_15_gram27_rightRows.map Grid.ofRows
private theorem box12898_15_gram27_right_eq : splitChild? row12898Orientation.signs box12898_15_gram25_right 0 0 6 7 (86070898733550) true = box12898_15_gram27_right := by decide +kernel

private def box12898_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram27_left.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_15_gram28_run0 : Option (Grid 12) := box12898_15_gram28_run0Rows.map Grid.ofRows
private theorem box12898_15_gram28_run0_eq : (box12898_15_gram27_left.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_15_gram28_run0 := by decide +kernel

private theorem box12898_15_gram28_run : box12898_15_gram27_left.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_15_gram28_run0 :=
  box12898_15_gram28_run0_eq

private def box12898_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram28_run0 0 0 7 8 (106841770670551) false).map Grid.toRows)
private def box12898_15_gram28_left : Option (Grid 12) := box12898_15_gram28_leftRows.map Grid.ofRows
private theorem box12898_15_gram28_left_eq : splitChild? row12898Orientation.signs box12898_15_gram28_run0 0 0 7 8 (106841770670551) false = box12898_15_gram28_left := by decide +kernel

private def box12898_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram28_run0 0 0 7 8 (106841770670551) true).map Grid.toRows)
private def box12898_15_gram28_right : Option (Grid 12) := box12898_15_gram28_rightRows.map Grid.ofRows
private theorem box12898_15_gram28_right_eq : splitChild? row12898Orientation.signs box12898_15_gram28_run0 0 0 7 8 (106841770670551) true = box12898_15_gram28_right := by decide +kernel

private def box12898_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram28_left.bind (run row12898Orientation.signs 32 0x923193212130321021979387918797a69276729572632130321075b921b9a9b7b987918797a6978681a3a9839783b1839183a9b1ba7193b69386a37681a3ba83b183b673b687b387a38763878173))).map Grid.toRows)
private def box12898_15_gram29_run0 : Option (Grid 12) := box12898_15_gram29_run0Rows.map Grid.ofRows
private theorem box12898_15_gram29_run0_eq : (box12898_15_gram28_left.bind (run row12898Orientation.signs 32 0x923193212130321021979387918797a69276729572632130321075b921b9a9b7b987918797a6978681a3a9839783b1839183a9b1ba7193b69386a37681a3ba83b183b673b687b387a38763878173)) = box12898_15_gram29_run0 := by decide +kernel

private def box12898_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram29_run0.bind (run row12898Orientation.signs 7 0x9231932121303210219793879187))).map Grid.toRows)
private def box12898_15_gram29_run32 : Option (Grid 12) := box12898_15_gram29_run32Rows.map Grid.ofRows
private theorem box12898_15_gram29_run32_eq : (box12898_15_gram29_run0.bind (run row12898Orientation.signs 7 0x9231932121303210219793879187)) = box12898_15_gram29_run32 := by decide +kernel

private theorem box12898_15_gram29_run : box12898_15_gram28_left.bind (run row12898Orientation.signs 39 0x923193212130321021979387918797a69276729572632130321075b921b9a9b7b987918797a6978681a3a9839783b1839183a9b1ba7193b69386a37681a3ba83b183b673b687b387a38763878173) = box12898_15_gram29_run32 :=
  run_from_eq row12898Orientation.signs 32 7 0x923193212130321021979387918797a69276729572632130321075b921b9a9b7b987918797a6978681a3a9839783b1839183a9b1ba7193b69386a37681a3ba83b183b673b687b387a38763878173 box12898_15_gram29_run0_eq (box12898_15_gram29_run32_eq)

def box12898_15_gram29 : Tree 12 := .close 39 0x923193212130321021979387918797a69276729572632130321075b921b9a9b7b987918797a6978681a3a9839783b1839183a9b1ba7193b69386a37681a3ba83b183b673b687b387a38763878173
private theorem box12898_15_gram29_checked : box12898_15_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram29_run (by decide +kernel)

private def box12898_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram28_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387))).map Grid.toRows)
private def box12898_15_gram30_run0 : Option (Grid 12) := box12898_15_gram30_run0Rows.map Grid.ofRows
private theorem box12898_15_gram30_run0_eq : (box12898_15_gram28_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387)) = box12898_15_gram30_run0 := by decide +kernel

private theorem box12898_15_gram30_run : box12898_15_gram28_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387) = box12898_15_gram30_run0 :=
  box12898_15_gram30_run0_eq

private def box12898_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram30_run0 0 0 6 7 (80451446055555) false).map Grid.toRows)
private def box12898_15_gram30_left : Option (Grid 12) := box12898_15_gram30_leftRows.map Grid.ofRows
private theorem box12898_15_gram30_left_eq : splitChild? row12898Orientation.signs box12898_15_gram30_run0 0 0 6 7 (80451446055555) false = box12898_15_gram30_left := by decide +kernel

private def box12898_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram30_run0 0 0 6 7 (80451446055555) true).map Grid.toRows)
private def box12898_15_gram30_right : Option (Grid 12) := box12898_15_gram30_rightRows.map Grid.ofRows
private theorem box12898_15_gram30_right_eq : splitChild? row12898Orientation.signs box12898_15_gram30_run0 0 0 6 7 (80451446055555) true = box12898_15_gram30_right := by decide +kernel

private def box12898_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram30_left.bind (run row12898Orientation.signs 20 0x2130321097a621767295a98393b797a6a98393b761a797a6a98397837183619893b681a3b687a376))).map Grid.toRows)
private def box12898_15_gram31_run0 : Option (Grid 12) := box12898_15_gram31_run0Rows.map Grid.ofRows
private theorem box12898_15_gram31_run0_eq : (box12898_15_gram30_left.bind (run row12898Orientation.signs 20 0x2130321097a621767295a98393b797a6a98393b761a797a6a98397837183619893b681a3b687a376)) = box12898_15_gram31_run0 := by decide +kernel

private theorem box12898_15_gram31_run : box12898_15_gram30_left.bind (run row12898Orientation.signs 20 0x2130321097a621767295a98393b797a6a98393b761a797a6a98397837183619893b681a3b687a376) = box12898_15_gram31_run0 :=
  box12898_15_gram31_run0_eq

private def box12898_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram31_run0 0 0 7 8 (112062334034384) false).map Grid.toRows)
private def box12898_15_gram31_left : Option (Grid 12) := box12898_15_gram31_leftRows.map Grid.ofRows
private theorem box12898_15_gram31_left_eq : splitChild? row12898Orientation.signs box12898_15_gram31_run0 0 0 7 8 (112062334034384) false = box12898_15_gram31_left := by decide +kernel

private def box12898_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram31_run0 0 0 7 8 (112062334034384) true).map Grid.toRows)
private def box12898_15_gram31_right : Option (Grid 12) := box12898_15_gram31_rightRows.map Grid.ofRows
private theorem box12898_15_gram31_right_eq : splitChild? row12898Orientation.signs box12898_15_gram31_run0 0 0 7 8 (112062334034384) true = box12898_15_gram31_right := by decide +kernel

private def box12898_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram31_left.bind (run row12898Orientation.signs 6 0xa687a896a976a98393b79786))).map Grid.toRows)
private def box12898_15_gram32_run0 : Option (Grid 12) := box12898_15_gram32_run0Rows.map Grid.ofRows
private theorem box12898_15_gram32_run0_eq : (box12898_15_gram31_left.bind (run row12898Orientation.signs 6 0xa687a896a976a98393b79786)) = box12898_15_gram32_run0 := by decide +kernel

private theorem box12898_15_gram32_run : box12898_15_gram31_left.bind (run row12898Orientation.signs 6 0xa687a896a976a98393b79786) = box12898_15_gram32_run0 :=
  box12898_15_gram32_run0_eq

def box12898_15_gram32 : Tree 12 := .close 6 0xa687a896a976a98393b79786
private theorem box12898_15_gram32_checked : box12898_15_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram32_run (by decide +kernel)

private def box12898_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram31_right.bind (run row12898Orientation.signs 32 0x632121306120321061a7219772a69276729571837263a23160312130321075b963988197b987a3879387918797a6a896a9762176a98372632130321093b7b38793876387978621767295978321303210))).map Grid.toRows)
private def box12898_15_gram33_run0 : Option (Grid 12) := box12898_15_gram33_run0Rows.map Grid.ofRows
private theorem box12898_15_gram33_run0_eq : (box12898_15_gram31_right.bind (run row12898Orientation.signs 32 0x632121306120321061a7219772a69276729571837263a23160312130321075b963988197b987a3879387918797a6a896a9762176a98372632130321093b7b38793876387978621767295978321303210)) = box12898_15_gram33_run0 := by decide +kernel

private def box12898_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram33_run0.bind (run row12898Orientation.signs 8 0x632121306120321061a7219772a69276))).map Grid.toRows)
private def box12898_15_gram33_run32 : Option (Grid 12) := box12898_15_gram33_run32Rows.map Grid.ofRows
private theorem box12898_15_gram33_run32_eq : (box12898_15_gram33_run0.bind (run row12898Orientation.signs 8 0x632121306120321061a7219772a69276)) = box12898_15_gram33_run32 := by decide +kernel

private theorem box12898_15_gram33_run : box12898_15_gram31_right.bind (run row12898Orientation.signs 40 0x632121306120321061a7219772a69276729571837263a23160312130321075b963988197b987a3879387918797a6a896a9762176a98372632130321093b7b38793876387978621767295978321303210) = box12898_15_gram33_run32 :=
  run_from_eq row12898Orientation.signs 32 8 0x632121306120321061a7219772a69276729571837263a23160312130321075b963988197b987a3879387918797a6a896a9762176a98372632130321093b7b38793876387978621767295978321303210 box12898_15_gram33_run0_eq (box12898_15_gram33_run32_eq)

def box12898_15_gram33 : Tree 12 := .close 40 0x632121306120321061a7219772a69276729571837263a23160312130321075b963988197b987a3879387918797a6a896a9762176a98372632130321093b7b38793876387978621767295978321303210
private theorem box12898_15_gram33_checked : box12898_15_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram33_run (by decide +kernel)

def box12898_15_gram31 : Tree 12 := .split 20 0x2130321097a621767295a98393b797a6a98393b761a797a6a98397837183619893b681a3b687a376 7 8 (112062334034384) box12898_15_gram32 box12898_15_gram33
private theorem box12898_15_gram31_checked : box12898_15_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram31_run box12898_15_gram31_left_eq box12898_15_gram31_right_eq box12898_15_gram32_checked box12898_15_gram33_checked

private def box12898_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram30_right.bind (run row12898Orientation.signs 26 0x10636032326163212130612032102176726360322130321021767295603161a797a6a9837183619893b681a3b687a37661737263))).map Grid.toRows)
private def box12898_15_gram34_run0 : Option (Grid 12) := box12898_15_gram34_run0Rows.map Grid.ofRows
private theorem box12898_15_gram34_run0_eq : (box12898_15_gram30_right.bind (run row12898Orientation.signs 26 0x10636032326163212130612032102176726360322130321021767295603161a797a6a9837183619893b681a3b687a37661737263)) = box12898_15_gram34_run0 := by decide +kernel

private theorem box12898_15_gram34_run : box12898_15_gram30_right.bind (run row12898Orientation.signs 26 0x10636032326163212130612032102176726360322130321021767295603161a797a6a9837183619893b681a3b687a37661737263) = box12898_15_gram34_run0 :=
  box12898_15_gram34_run0_eq

def box12898_15_gram34 : Tree 12 := .close 26 0x10636032326163212130612032102176726360322130321021767295603161a797a6a9837183619893b681a3b687a37661737263
private theorem box12898_15_gram34_checked : box12898_15_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram34_run (by decide +kernel)

def box12898_15_gram30 : Tree 12 := .split 4 0x918393b6b687b387 6 7 (80451446055555) box12898_15_gram31 box12898_15_gram34
private theorem box12898_15_gram30_checked : box12898_15_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram30_run box12898_15_gram30_left_eq box12898_15_gram30_right_eq box12898_15_gram31_checked box12898_15_gram34_checked

def box12898_15_gram28 : Tree 12 := .split 2 0x81a3a376 7 8 (106841770670551) box12898_15_gram29 box12898_15_gram30
private theorem box12898_15_gram28_checked : box12898_15_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram28_run box12898_15_gram28_left_eq box12898_15_gram28_right_eq box12898_15_gram29_checked box12898_15_gram30_checked

private def box12898_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram27_right.bind (run row12898Orientation.signs 3 0x81a3a3767263))).map Grid.toRows)
private def box12898_15_gram35_run0 : Option (Grid 12) := box12898_15_gram35_run0Rows.map Grid.ofRows
private theorem box12898_15_gram35_run0_eq : (box12898_15_gram27_right.bind (run row12898Orientation.signs 3 0x81a3a3767263)) = box12898_15_gram35_run0 := by decide +kernel

private theorem box12898_15_gram35_run : box12898_15_gram27_right.bind (run row12898Orientation.signs 3 0x81a3a3767263) = box12898_15_gram35_run0 :=
  box12898_15_gram35_run0_eq

private def box12898_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram35_run0 0 0 7 8 (106841770670551) false).map Grid.toRows)
private def box12898_15_gram35_left : Option (Grid 12) := box12898_15_gram35_leftRows.map Grid.ofRows
private theorem box12898_15_gram35_left_eq : splitChild? row12898Orientation.signs box12898_15_gram35_run0 0 0 7 8 (106841770670551) false = box12898_15_gram35_left := by decide +kernel

private def box12898_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram35_run0 0 0 7 8 (106841770670551) true).map Grid.toRows)
private def box12898_15_gram35_right : Option (Grid 12) := box12898_15_gram35_rightRows.map Grid.ofRows
private theorem box12898_15_gram35_right_eq : splitChild? row12898Orientation.signs box12898_15_gram35_run0 0 0 7 8 (106841770670551) true = box12898_15_gram35_right := by decide +kernel

private def box12898_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram35_left.bind (run row12898Orientation.signs 30 0x632121306120321021767263603221303210217660312130321072b921b961a7918797a6a9839783b18391837183619893b681a3b687b387a3878173))).map Grid.toRows)
private def box12898_15_gram36_run0 : Option (Grid 12) := box12898_15_gram36_run0Rows.map Grid.ofRows
private theorem box12898_15_gram36_run0_eq : (box12898_15_gram35_left.bind (run row12898Orientation.signs 30 0x632121306120321021767263603221303210217660312130321072b921b961a7918797a6a9839783b18391837183619893b681a3b687b387a3878173)) = box12898_15_gram36_run0 := by decide +kernel

private theorem box12898_15_gram36_run : box12898_15_gram35_left.bind (run row12898Orientation.signs 30 0x632121306120321021767263603221303210217660312130321072b921b961a7918797a6a9839783b18391837183619893b681a3b687b387a3878173) = box12898_15_gram36_run0 :=
  box12898_15_gram36_run0_eq

def box12898_15_gram36 : Tree 12 := .close 30 0x632121306120321021767263603221303210217660312130321072b921b961a7918797a6a9839783b18391837183619893b681a3b687b387a3878173
private theorem box12898_15_gram36_checked : box12898_15_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram36_run (by decide +kernel)

private def box12898_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram35_right.bind (run row12898Orientation.signs 19 0x6321213061203210217672636032603121303210217661a761987295918393b7b38761879786))).map Grid.toRows)
private def box12898_15_gram37_run0 : Option (Grid 12) := box12898_15_gram37_run0Rows.map Grid.ofRows
private theorem box12898_15_gram37_run0_eq : (box12898_15_gram35_right.bind (run row12898Orientation.signs 19 0x6321213061203210217672636032603121303210217661a761987295918393b7b38761879786)) = box12898_15_gram37_run0 := by decide +kernel

private theorem box12898_15_gram37_run : box12898_15_gram35_right.bind (run row12898Orientation.signs 19 0x6321213061203210217672636032603121303210217661a761987295918393b7b38761879786) = box12898_15_gram37_run0 :=
  box12898_15_gram37_run0_eq

def box12898_15_gram37 : Tree 12 := .close 19 0x6321213061203210217672636032603121303210217661a761987295918393b7b38761879786
private theorem box12898_15_gram37_checked : box12898_15_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram37_run (by decide +kernel)

def box12898_15_gram35 : Tree 12 := .split 3 0x81a3a3767263 7 8 (106841770670551) box12898_15_gram36 box12898_15_gram37
private theorem box12898_15_gram35_checked : box12898_15_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram35_run box12898_15_gram35_left_eq box12898_15_gram35_right_eq box12898_15_gram36_checked box12898_15_gram37_checked

def box12898_15_gram27 : Tree 12 := .split 0 0x0 6 7 (86070898733550) box12898_15_gram28 box12898_15_gram35
private theorem box12898_15_gram27_checked : box12898_15_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram27_run box12898_15_gram27_left_eq box12898_15_gram27_right_eq box12898_15_gram28_checked box12898_15_gram35_checked

def box12898_15_gram25 : Tree 12 := .split 1 0xa376 7 8 (96400643942885) box12898_15_gram26 box12898_15_gram27
private theorem box12898_15_gram25_checked : box12898_15_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram25_run box12898_15_gram25_left_eq box12898_15_gram25_right_eq box12898_15_gram26_checked box12898_15_gram27_checked

private def box12898_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram24_right.bind (run row12898Orientation.signs 4 0xa37663a761737263))).map Grid.toRows)
private def box12898_15_gram38_run0 : Option (Grid 12) := box12898_15_gram38_run0Rows.map Grid.ofRows
private theorem box12898_15_gram38_run0_eq : (box12898_15_gram24_right.bind (run row12898Orientation.signs 4 0xa37663a761737263)) = box12898_15_gram38_run0 := by decide +kernel

private theorem box12898_15_gram38_run : box12898_15_gram24_right.bind (run row12898Orientation.signs 4 0xa37663a761737263) = box12898_15_gram38_run0 :=
  box12898_15_gram38_run0_eq

private def box12898_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram38_run0 0 0 7 8 (96400643942885) false).map Grid.toRows)
private def box12898_15_gram38_left : Option (Grid 12) := box12898_15_gram38_leftRows.map Grid.ofRows
private theorem box12898_15_gram38_left_eq : splitChild? row12898Orientation.signs box12898_15_gram38_run0 0 0 7 8 (96400643942885) false = box12898_15_gram38_left := by decide +kernel

private def box12898_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram38_run0 0 0 7 8 (96400643942885) true).map Grid.toRows)
private def box12898_15_gram38_right : Option (Grid 12) := box12898_15_gram38_rightRows.map Grid.ofRows
private theorem box12898_15_gram38_right_eq : splitChild? row12898Orientation.signs box12898_15_gram38_run0 0 0 7 8 (96400643942885) true = box12898_15_gram38_right := by decide +kernel

private def box12898_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram38_left.bind (run row12898Orientation.signs 10 0x76a171a861a8619881a7a18781a381a7a3878173))).map Grid.toRows)
private def box12898_15_gram39_run0 : Option (Grid 12) := box12898_15_gram39_run0Rows.map Grid.ofRows
private theorem box12898_15_gram39_run0_eq : (box12898_15_gram38_left.bind (run row12898Orientation.signs 10 0x76a171a861a8619881a7a18781a381a7a3878173)) = box12898_15_gram39_run0 := by decide +kernel

private theorem box12898_15_gram39_run : box12898_15_gram38_left.bind (run row12898Orientation.signs 10 0x76a171a861a8619881a7a18781a381a7a3878173) = box12898_15_gram39_run0 :=
  box12898_15_gram39_run0_eq

def box12898_15_gram39 : Tree 12 := .close 10 0x76a171a861a8619881a7a18781a381a7a3878173
private theorem box12898_15_gram39_checked : box12898_15_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram39_run (by decide +kernel)

private def box12898_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram38_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387))).map Grid.toRows)
private def box12898_15_gram40_run0 : Option (Grid 12) := box12898_15_gram40_run0Rows.map Grid.ofRows
private theorem box12898_15_gram40_run0_eq : (box12898_15_gram38_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387)) = box12898_15_gram40_run0 := by decide +kernel

private theorem box12898_15_gram40_run : box12898_15_gram38_right.bind (run row12898Orientation.signs 4 0x918393b6b687b387) = box12898_15_gram40_run0 :=
  box12898_15_gram40_run0_eq

private def box12898_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram40_run0 0 0 6 7 (108548709445530) false).map Grid.toRows)
private def box12898_15_gram40_left : Option (Grid 12) := box12898_15_gram40_leftRows.map Grid.ofRows
private theorem box12898_15_gram40_left_eq : splitChild? row12898Orientation.signs box12898_15_gram40_run0 0 0 6 7 (108548709445530) false = box12898_15_gram40_left := by decide +kernel

private def box12898_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram40_run0 0 0 6 7 (108548709445530) true).map Grid.toRows)
private def box12898_15_gram40_right : Option (Grid 12) := box12898_15_gram40_rightRows.map Grid.ofRows
private theorem box12898_15_gram40_right_eq : splitChild? row12898Orientation.signs box12898_15_gram40_run0 0 0 6 7 (108548709445530) true = box12898_15_gram40_right := by decide +kernel

private def box12898_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram40_left.bind (run row12898Orientation.signs 14 0x602121602130321061a7217672957163603161a7619881a39786a376))).map Grid.toRows)
private def box12898_15_gram41_run0 : Option (Grid 12) := box12898_15_gram41_run0Rows.map Grid.ofRows
private theorem box12898_15_gram41_run0_eq : (box12898_15_gram40_left.bind (run row12898Orientation.signs 14 0x602121602130321061a7217672957163603161a7619881a39786a376)) = box12898_15_gram41_run0 := by decide +kernel

private theorem box12898_15_gram41_run : box12898_15_gram40_left.bind (run row12898Orientation.signs 14 0x602121602130321061a7217672957163603161a7619881a39786a376) = box12898_15_gram41_run0 :=
  box12898_15_gram41_run0_eq

def box12898_15_gram41 : Tree 12 := .close 14 0x602121602130321061a7217672957163603161a7619881a39786a376
private theorem box12898_15_gram41_checked : box12898_15_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram41_run (by decide +kernel)

private def box12898_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram40_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram42_run0 : Option (Grid 12) := box12898_15_gram42_run0Rows.map Grid.ofRows
private theorem box12898_15_gram42_run0_eq : (box12898_15_gram40_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram42_run0 := by decide +kernel

private theorem box12898_15_gram42_run : box12898_15_gram40_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram42_run0 :=
  box12898_15_gram42_run0_eq

def box12898_15_gram42 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram42_checked : box12898_15_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram42_run (by decide +kernel)

def box12898_15_gram40 : Tree 12 := .split 4 0x918393b6b687b387 6 7 (108548709445530) box12898_15_gram41 box12898_15_gram42
private theorem box12898_15_gram40_checked : box12898_15_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram40_run box12898_15_gram40_left_eq box12898_15_gram40_right_eq box12898_15_gram41_checked box12898_15_gram42_checked

def box12898_15_gram38 : Tree 12 := .split 4 0xa37663a761737263 7 8 (96400643942885) box12898_15_gram39 box12898_15_gram40
private theorem box12898_15_gram38_checked : box12898_15_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram38_run box12898_15_gram38_left_eq box12898_15_gram38_right_eq box12898_15_gram39_checked box12898_15_gram40_checked

def box12898_15_gram24 : Tree 12 := .split 0 0x0 6 7 (97309804089540) box12898_15_gram25 box12898_15_gram38
private theorem box12898_15_gram24_checked : box12898_15_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram24_run box12898_15_gram24_left_eq box12898_15_gram24_right_eq box12898_15_gram25_checked box12898_15_gram38_checked

def box12898_15_gram22 : Tree 12 := .split 2 0x61737263 7 8 (75518390487554) box12898_15_gram23 box12898_15_gram24
private theorem box12898_15_gram22_checked : box12898_15_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram22_run box12898_15_gram22_left_eq box12898_15_gram22_right_eq box12898_15_gram23_checked box12898_15_gram24_checked

def box12898_15_gram2 : Tree 12 := .split 3 0x97b870838173 6 7 (74831993377561) box12898_15_gram3 box12898_15_gram22
theorem box12898_15_gram2_checked : box12898_15_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram2_run box12898_15_gram2_left_eq box12898_15_gram2_right_eq box12898_15_gram3_checked box12898_15_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
