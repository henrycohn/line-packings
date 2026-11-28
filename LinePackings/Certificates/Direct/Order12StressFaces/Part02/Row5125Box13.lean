module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box5125_13_start : Option (Grid 12) := box5125_13_startRows.map Grid.ofRows
private theorem box5125_13_start_eq : (some (angleStart row5125Pattern row5125Cuts (208590549928640, 208959985835573))) = box5125_13_start := by decide +kernel

private def box5125_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_start.bind (run row5125Orientation.signs 8 0x714332614031213032104371326121303210326121702130a1745163714343713261))).map Grid.toRows)
private def box5125_13_gram0_run0 : Option (Grid 12) := box5125_13_gram0_run0Rows.map Grid.ofRows
private theorem box5125_13_gram0_run0_eq : (box5125_13_start.bind (run row5125Orientation.signs 8 0x714332614031213032104371326121303210326121702130a1745163714343713261)) = box5125_13_gram0_run0 := by decide +kernel

private def box5125_13_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram0_run0.bind (run row5125Orientation.signs 8 0x714332614031213032104371326121303210))).map Grid.toRows)
private def box5125_13_gram0_run8 : Option (Grid 12) := box5125_13_gram0_run8Rows.map Grid.ofRows
private theorem box5125_13_gram0_run8_eq : (box5125_13_gram0_run0.bind (run row5125Orientation.signs 8 0x714332614031213032104371326121303210)) = box5125_13_gram0_run8 := by decide +kernel

private def box5125_13_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram0_run8.bind (run row5125Orientation.signs 1 0x7143))).map Grid.toRows)
private def box5125_13_gram0_run16 : Option (Grid 12) := box5125_13_gram0_run16Rows.map Grid.ofRows
private theorem box5125_13_gram0_run16_eq : (box5125_13_gram0_run8.bind (run row5125Orientation.signs 1 0x7143)) = box5125_13_gram0_run16 := by decide +kernel

private theorem box5125_13_gram0_run : box5125_13_start.bind (run row5125Orientation.signs 17 0x714332614031213032104371326121303210326121702130a1745163714343713261) = box5125_13_gram0_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x714332614031213032104371326121303210326121702130a1745163714343713261 box5125_13_gram0_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x714332614031213032104371326121303210 box5125_13_gram0_run8_eq (box5125_13_gram0_run16_eq))

private def box5125_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram0_run16 0 0 6 9 (-118321138968951) false).map Grid.toRows)
private def box5125_13_gram0_left : Option (Grid 12) := box5125_13_gram0_leftRows.map Grid.ofRows
private theorem box5125_13_gram0_left_eq : splitChild? row5125Orientation.signs box5125_13_gram0_run16 0 0 6 9 (-118321138968951) false = box5125_13_gram0_left := by decide +kernel

private def box5125_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram0_run16 0 0 6 9 (-118321138968951) true).map Grid.toRows)
private def box5125_13_gram0_right : Option (Grid 12) := box5125_13_gram0_rightRows.map Grid.ofRows
private theorem box5125_13_gram0_right_eq : splitChild? row5125Orientation.signs box5125_13_gram0_run16 0 0 6 9 (-118321138968951) true = box5125_13_gram0_right := by decide +kernel

private def box5125_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram0_left.bind (run row5125Orientation.signs 8 0x4210213032103261213032103261932121303210326121303210326121303210a6959365326121303210))).map Grid.toRows)
private def box5125_13_gram1_run0 : Option (Grid 12) := box5125_13_gram1_run0Rows.map Grid.ofRows
private theorem box5125_13_gram1_run0_eq : (box5125_13_gram0_left.bind (run row5125Orientation.signs 8 0x4210213032103261213032103261932121303210326121303210326121303210a6959365326121303210)) = box5125_13_gram1_run0 := by decide +kernel

private def box5125_13_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram1_run0.bind (run row5125Orientation.signs 8 0x4210213032103261213032103261932121303210326121303210))).map Grid.toRows)
private def box5125_13_gram1_run8 : Option (Grid 12) := box5125_13_gram1_run8Rows.map Grid.ofRows
private theorem box5125_13_gram1_run8_eq : (box5125_13_gram1_run0.bind (run row5125Orientation.signs 8 0x4210213032103261213032103261932121303210326121303210)) = box5125_13_gram1_run8 := by decide +kernel

private def box5125_13_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram1_run8.bind (run row5125Orientation.signs 5 0x42102130321032612130))).map Grid.toRows)
private def box5125_13_gram1_run16 : Option (Grid 12) := box5125_13_gram1_run16Rows.map Grid.ofRows
private theorem box5125_13_gram1_run16_eq : (box5125_13_gram1_run8.bind (run row5125Orientation.signs 5 0x42102130321032612130)) = box5125_13_gram1_run16 := by decide +kernel

private theorem box5125_13_gram1_run : box5125_13_gram0_left.bind (run row5125Orientation.signs 21 0x4210213032103261213032103261932121303210326121303210326121303210a6959365326121303210) = box5125_13_gram1_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x4210213032103261213032103261932121303210326121303210326121303210a6959365326121303210 box5125_13_gram1_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x4210213032103261213032103261932121303210326121303210 box5125_13_gram1_run8_eq (box5125_13_gram1_run16_eq))

private def box5125_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram1_run16 0 0 10 11 (94216566905445) false).map Grid.toRows)
private def box5125_13_gram1_left : Option (Grid 12) := box5125_13_gram1_leftRows.map Grid.ofRows
private theorem box5125_13_gram1_left_eq : splitChild? row5125Orientation.signs box5125_13_gram1_run16 0 0 10 11 (94216566905445) false = box5125_13_gram1_left := by decide +kernel

private def box5125_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram1_run16 0 0 10 11 (94216566905445) true).map Grid.toRows)
private def box5125_13_gram1_right : Option (Grid 12) := box5125_13_gram1_rightRows.map Grid.ofRows
private theorem box5125_13_gram1_right_eq : splitChild? row5125Orientation.signs box5125_13_gram1_run16 0 0 10 11 (94216566905445) true = box5125_13_gram1_right := by decide +kernel

private def box5125_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_13_gram2_run0 : Option (Grid 12) := box5125_13_gram2_run0Rows.map Grid.ofRows
private theorem box5125_13_gram2_run0_eq : (box5125_13_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_13_gram2_run0 := by decide +kernel

private theorem box5125_13_gram2_run : box5125_13_gram1_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_13_gram2_run0 :=
  box5125_13_gram2_run0_eq

private def box5125_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram2_run0 0 0 6 9 (-163640562402262) false).map Grid.toRows)
private def box5125_13_gram2_left : Option (Grid 12) := box5125_13_gram2_leftRows.map Grid.ofRows
private theorem box5125_13_gram2_left_eq : splitChild? row5125Orientation.signs box5125_13_gram2_run0 0 0 6 9 (-163640562402262) false = box5125_13_gram2_left := by decide +kernel

private def box5125_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram2_run0 0 0 6 9 (-163640562402262) true).map Grid.toRows)
private def box5125_13_gram2_right : Option (Grid 12) := box5125_13_gram2_rightRows.map Grid.ofRows
private theorem box5125_13_gram2_right_eq : splitChild? row5125Orientation.signs box5125_13_gram2_run0 0 0 6 9 (-163640562402262) true = box5125_13_gram2_right := by decide +kernel

private def box5125_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram2_left.bind (run row5125Orientation.signs 5 0xb3a9b397a397b3969365))).map Grid.toRows)
private def box5125_13_gram3_run0 : Option (Grid 12) := box5125_13_gram3_run0Rows.map Grid.ofRows
private theorem box5125_13_gram3_run0_eq : (box5125_13_gram2_left.bind (run row5125Orientation.signs 5 0xb3a9b397a397b3969365)) = box5125_13_gram3_run0 := by decide +kernel

private theorem box5125_13_gram3_run : box5125_13_gram2_left.bind (run row5125Orientation.signs 5 0xb3a9b397a397b3969365) = box5125_13_gram3_run0 :=
  box5125_13_gram3_run0_eq

def box5125_13_gram3 : Tree 12 := .close 5 0xb3a9b397a397b3969365
private theorem box5125_13_gram3_checked : box5125_13_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_13_gram3_run (by decide +kernel)

private def box5125_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9))).map Grid.toRows)
private def box5125_13_gram4_run0 : Option (Grid 12) := box5125_13_gram4_run0Rows.map Grid.ofRows
private theorem box5125_13_gram4_run0_eq : (box5125_13_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9)) = box5125_13_gram4_run0 := by decide +kernel

private theorem box5125_13_gram4_run : box5125_13_gram2_right.bind (run row5125Orientation.signs 3 0x76a5659776b9) = box5125_13_gram4_run0 :=
  box5125_13_gram4_run0_eq

private def box5125_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram4_run0 0 0 10 11 (60949429503886) false).map Grid.toRows)
private def box5125_13_gram4_left : Option (Grid 12) := box5125_13_gram4_leftRows.map Grid.ofRows
private theorem box5125_13_gram4_left_eq : splitChild? row5125Orientation.signs box5125_13_gram4_run0 0 0 10 11 (60949429503886) false = box5125_13_gram4_left := by decide +kernel

private def box5125_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram4_run0 0 0 10 11 (60949429503886) true).map Grid.toRows)
private def box5125_13_gram4_right : Option (Grid 12) := box5125_13_gram4_rightRows.map Grid.ofRows
private theorem box5125_13_gram4_right_eq : splitChild? row5125Orientation.signs box5125_13_gram4_run0 0 0 10 11 (60949429503886) true = box5125_13_gram4_right := by decide +kernel

private def box5125_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9))).map Grid.toRows)
private def box5125_13_gram5_run0 : Option (Grid 12) := box5125_13_gram5_run0Rows.map Grid.ofRows
private theorem box5125_13_gram5_run0_eq : (box5125_13_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9)) = box5125_13_gram5_run0 := by decide +kernel

private theorem box5125_13_gram5_run : box5125_13_gram4_left.bind (run row5125Orientation.signs 2 0x76b9b7a9) = box5125_13_gram5_run0 :=
  box5125_13_gram5_run0_eq

def box5125_13_gram5 : Tree 12 := .close 2 0x76b9b7a9
private theorem box5125_13_gram5_checked : box5125_13_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_13_gram5_run (by decide +kernel)

private def box5125_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram4_right.bind (run row5125Orientation.signs 8 0x95735362324143b993b753a76597a3974296b376937696a576a5a675b365657376b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_13_gram6_run0 : Option (Grid 12) := box5125_13_gram6_run0Rows.map Grid.ofRows
private theorem box5125_13_gram6_run0_eq : (box5125_13_gram4_right.bind (run row5125Orientation.signs 8 0x95735362324143b993b753a76597a3974296b376937696a576a5a675b365657376b964b9b7a9b4a9)) = box5125_13_gram6_run0 := by decide +kernel

private def box5125_13_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram6_run0.bind (run row5125Orientation.signs 8 0x95735362324143b993b753a76597a3974296b376937696a5))).map Grid.toRows)
private def box5125_13_gram6_run8 : Option (Grid 12) := box5125_13_gram6_run8Rows.map Grid.ofRows
private theorem box5125_13_gram6_run8_eq : (box5125_13_gram6_run0.bind (run row5125Orientation.signs 8 0x95735362324143b993b753a76597a3974296b376937696a5)) = box5125_13_gram6_run8 := by decide +kernel

private def box5125_13_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram6_run8.bind (run row5125Orientation.signs 4 0x95735362324143b9))).map Grid.toRows)
private def box5125_13_gram6_run16 : Option (Grid 12) := box5125_13_gram6_run16Rows.map Grid.ofRows
private theorem box5125_13_gram6_run16_eq : (box5125_13_gram6_run8.bind (run row5125Orientation.signs 4 0x95735362324143b9)) = box5125_13_gram6_run16 := by decide +kernel

private theorem box5125_13_gram6_run : box5125_13_gram4_right.bind (run row5125Orientation.signs 20 0x95735362324143b993b753a76597a3974296b376937696a576a5a675b365657376b964b9b7a9b4a9) = box5125_13_gram6_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x95735362324143b993b753a76597a3974296b376937696a576a5a675b365657376b964b9b7a9b4a9 box5125_13_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x95735362324143b993b753a76597a3974296b376937696a5 box5125_13_gram6_run8_eq (box5125_13_gram6_run16_eq))

def box5125_13_gram6 : Tree 12 := .close 20 0x95735362324143b993b753a76597a3974296b376937696a576a5a675b365657376b964b9b7a9b4a9
private theorem box5125_13_gram6_checked : box5125_13_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram6_run (by decide +kernel)

def box5125_13_gram4 : Tree 12 := .split 3 0x76a5659776b9 10 11 (60949429503886) box5125_13_gram5 box5125_13_gram6
private theorem box5125_13_gram4_checked : box5125_13_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_13_gram4_run box5125_13_gram4_left_eq box5125_13_gram4_right_eq box5125_13_gram5_checked box5125_13_gram6_checked

def box5125_13_gram2 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-163640562402262) box5125_13_gram3 box5125_13_gram4
private theorem box5125_13_gram2_checked : box5125_13_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram2_run box5125_13_gram2_left_eq box5125_13_gram2_right_eq box5125_13_gram3_checked box5125_13_gram4_checked

private def box5125_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram1_right.bind (run row5125Orientation.signs 8 0x403143214270213043724072324140314320429574a954a9a4b854b7ba75b7a9b4a9))).map Grid.toRows)
private def box5125_13_gram7_run0 : Option (Grid 12) := box5125_13_gram7_run0Rows.map Grid.ofRows
private theorem box5125_13_gram7_run0_eq : (box5125_13_gram1_right.bind (run row5125Orientation.signs 8 0x403143214270213043724072324140314320429574a954a9a4b854b7ba75b7a9b4a9)) = box5125_13_gram7_run0 := by decide +kernel

private def box5125_13_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram7_run0.bind (run row5125Orientation.signs 8 0x403143214270213043724072324140314320))).map Grid.toRows)
private def box5125_13_gram7_run8 : Option (Grid 12) := box5125_13_gram7_run8Rows.map Grid.ofRows
private theorem box5125_13_gram7_run8_eq : (box5125_13_gram7_run0.bind (run row5125Orientation.signs 8 0x403143214270213043724072324140314320)) = box5125_13_gram7_run8 := by decide +kernel

private def box5125_13_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram7_run8.bind (run row5125Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5125_13_gram7_run16 : Option (Grid 12) := box5125_13_gram7_run16Rows.map Grid.ofRows
private theorem box5125_13_gram7_run16_eq : (box5125_13_gram7_run8.bind (run row5125Orientation.signs 1 0x4031)) = box5125_13_gram7_run16 := by decide +kernel

private theorem box5125_13_gram7_run : box5125_13_gram1_right.bind (run row5125Orientation.signs 17 0x403143214270213043724072324140314320429574a954a9a4b854b7ba75b7a9b4a9) = box5125_13_gram7_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x403143214270213043724072324140314320429574a954a9a4b854b7ba75b7a9b4a9 box5125_13_gram7_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x403143214270213043724072324140314320 box5125_13_gram7_run8_eq (box5125_13_gram7_run16_eq))

def box5125_13_gram7 : Tree 12 := .close 17 0x403143214270213043724072324140314320429574a954a9a4b854b7ba75b7a9b4a9
private theorem box5125_13_gram7_checked : box5125_13_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram7_run (by decide +kernel)

def box5125_13_gram1 : Tree 12 := .split 21 0x4210213032103261213032103261932121303210326121303210326121303210a6959365326121303210 10 11 (94216566905445) box5125_13_gram2 box5125_13_gram7
private theorem box5125_13_gram1_checked : box5125_13_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram1_run box5125_13_gram1_left_eq box5125_13_gram1_right_eq box5125_13_gram2_checked box5125_13_gram7_checked

private def box5125_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram0_right.bind (run row5125Orientation.signs 8 0x421021303210603232612130321032612130321021303210326121303210))).map Grid.toRows)
private def box5125_13_gram8_run0 : Option (Grid 12) := box5125_13_gram8_run0Rows.map Grid.ofRows
private theorem box5125_13_gram8_run0_eq : (box5125_13_gram0_right.bind (run row5125Orientation.signs 8 0x421021303210603232612130321032612130321021303210326121303210)) = box5125_13_gram8_run0 := by decide +kernel

private def box5125_13_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram8_run0.bind (run row5125Orientation.signs 7 0x4210213032106032326121303210))).map Grid.toRows)
private def box5125_13_gram8_run8 : Option (Grid 12) := box5125_13_gram8_run8Rows.map Grid.ofRows
private theorem box5125_13_gram8_run8_eq : (box5125_13_gram8_run0.bind (run row5125Orientation.signs 7 0x4210213032106032326121303210)) = box5125_13_gram8_run8 := by decide +kernel

private theorem box5125_13_gram8_run : box5125_13_gram0_right.bind (run row5125Orientation.signs 15 0x421021303210603232612130321032612130321021303210326121303210) = box5125_13_gram8_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x421021303210603232612130321032612130321021303210326121303210 box5125_13_gram8_run0_eq (box5125_13_gram8_run8_eq)

private def box5125_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram8_run8 0 0 10 11 (94216566905445) false).map Grid.toRows)
private def box5125_13_gram8_left : Option (Grid 12) := box5125_13_gram8_leftRows.map Grid.ofRows
private theorem box5125_13_gram8_left_eq : splitChild? row5125Orientation.signs box5125_13_gram8_run8 0 0 10 11 (94216566905445) false = box5125_13_gram8_left := by decide +kernel

private def box5125_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram8_run8 0 0 10 11 (94216566905445) true).map Grid.toRows)
private def box5125_13_gram8_right : Option (Grid 12) := box5125_13_gram8_rightRows.map Grid.ofRows
private theorem box5125_13_gram8_right_eq : splitChild? row5125Orientation.signs box5125_13_gram8_run8 0 0 10 11 (94216566905445) true = box5125_13_gram8_right := by decide +kernel

private def box5125_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram8_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9))).map Grid.toRows)
private def box5125_13_gram9_run0 : Option (Grid 12) := box5125_13_gram9_run0Rows.map Grid.ofRows
private theorem box5125_13_gram9_run0_eq : (box5125_13_gram8_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9)) = box5125_13_gram9_run0 := by decide +kernel

private theorem box5125_13_gram9_run : box5125_13_gram8_left.bind (run row5125Orientation.signs 2 0xb7a5b5a9) = box5125_13_gram9_run0 :=
  box5125_13_gram9_run0_eq

private def box5125_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram9_run0 0 0 6 9 (-73001715535640) false).map Grid.toRows)
private def box5125_13_gram9_left : Option (Grid 12) := box5125_13_gram9_leftRows.map Grid.ofRows
private theorem box5125_13_gram9_left_eq : splitChild? row5125Orientation.signs box5125_13_gram9_run0 0 0 6 9 (-73001715535640) false = box5125_13_gram9_left := by decide +kernel

private def box5125_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram9_run0 0 0 6 9 (-73001715535640) true).map Grid.toRows)
private def box5125_13_gram9_right : Option (Grid 12) := box5125_13_gram9_rightRows.map Grid.ofRows
private theorem box5125_13_gram9_right_eq : splitChild? row5125Orientation.signs box5125_13_gram9_run0 0 0 6 9 (-73001715535640) true = box5125_13_gram9_right := by decide +kernel

private def box5125_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram9_left.bind (run row5125Orientation.signs 1 0xa695))).map Grid.toRows)
private def box5125_13_gram10_run0 : Option (Grid 12) := box5125_13_gram10_run0Rows.map Grid.ofRows
private theorem box5125_13_gram10_run0_eq : (box5125_13_gram9_left.bind (run row5125Orientation.signs 1 0xa695)) = box5125_13_gram10_run0 := by decide +kernel

private theorem box5125_13_gram10_run : box5125_13_gram9_left.bind (run row5125Orientation.signs 1 0xa695) = box5125_13_gram10_run0 :=
  box5125_13_gram10_run0_eq

private def box5125_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram10_run0 0 0 10 11 (60949429503886) false).map Grid.toRows)
private def box5125_13_gram10_left : Option (Grid 12) := box5125_13_gram10_leftRows.map Grid.ofRows
private theorem box5125_13_gram10_left_eq : splitChild? row5125Orientation.signs box5125_13_gram10_run0 0 0 10 11 (60949429503886) false = box5125_13_gram10_left := by decide +kernel

private def box5125_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram10_run0 0 0 10 11 (60949429503886) true).map Grid.toRows)
private def box5125_13_gram10_right : Option (Grid 12) := box5125_13_gram10_rightRows.map Grid.ofRows
private theorem box5125_13_gram10_right_eq : splitChild? row5125Orientation.signs box5125_13_gram10_run0 0 0 10 11 (60949429503886) true = box5125_13_gram10_right := by decide +kernel

private def box5125_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram10_left.bind (run row5125Orientation.signs 8 0x93a7a39692a5b365a26564b993a7a487a396a196917496baa6b9a4b974b993b7a697b48787ba76b9b7a9))).map Grid.toRows)
private def box5125_13_gram11_run0 : Option (Grid 12) := box5125_13_gram11_run0Rows.map Grid.ofRows
private theorem box5125_13_gram11_run0_eq : (box5125_13_gram10_left.bind (run row5125Orientation.signs 8 0x93a7a39692a5b365a26564b993a7a487a396a196917496baa6b9a4b974b993b7a697b48787ba76b9b7a9)) = box5125_13_gram11_run0 := by decide +kernel

private def box5125_13_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram11_run0.bind (run row5125Orientation.signs 8 0x93a7a39692a5b365a26564b993a7a487a396a196917496baa6b9))).map Grid.toRows)
private def box5125_13_gram11_run8 : Option (Grid 12) := box5125_13_gram11_run8Rows.map Grid.ofRows
private theorem box5125_13_gram11_run8_eq : (box5125_13_gram11_run0.bind (run row5125Orientation.signs 8 0x93a7a39692a5b365a26564b993a7a487a396a196917496baa6b9)) = box5125_13_gram11_run8 := by decide +kernel

private def box5125_13_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram11_run8.bind (run row5125Orientation.signs 5 0x93a7a39692a5b365a265))).map Grid.toRows)
private def box5125_13_gram11_run16 : Option (Grid 12) := box5125_13_gram11_run16Rows.map Grid.ofRows
private theorem box5125_13_gram11_run16_eq : (box5125_13_gram11_run8.bind (run row5125Orientation.signs 5 0x93a7a39692a5b365a265)) = box5125_13_gram11_run16 := by decide +kernel

private theorem box5125_13_gram11_run : box5125_13_gram10_left.bind (run row5125Orientation.signs 21 0x93a7a39692a5b365a26564b993a7a487a396a196917496baa6b9a4b974b993b7a697b48787ba76b9b7a9) = box5125_13_gram11_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x93a7a39692a5b365a26564b993a7a487a396a196917496baa6b9a4b974b993b7a697b48787ba76b9b7a9 box5125_13_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x93a7a39692a5b365a26564b993a7a487a396a196917496baa6b9 box5125_13_gram11_run8_eq (box5125_13_gram11_run16_eq))

private def box5125_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram11_run16 0 0 6 9 (-93421462917516) false).map Grid.toRows)
private def box5125_13_gram11_left : Option (Grid 12) := box5125_13_gram11_leftRows.map Grid.ofRows
private theorem box5125_13_gram11_left_eq : splitChild? row5125Orientation.signs box5125_13_gram11_run16 0 0 6 9 (-93421462917516) false = box5125_13_gram11_left := by decide +kernel

private def box5125_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram11_run16 0 0 6 9 (-93421462917516) true).map Grid.toRows)
private def box5125_13_gram11_right : Option (Grid 12) := box5125_13_gram11_rightRows.map Grid.ofRows
private theorem box5125_13_gram11_right_eq : splitChild? row5125Orientation.signs box5125_13_gram11_run16 0 0 6 9 (-93421462917516) true = box5125_13_gram11_right := by decide +kernel

private def box5125_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram11_left.bind (run row5125Orientation.signs 7 0x6032324143b993a7b396a3964296))).map Grid.toRows)
private def box5125_13_gram12_run0 : Option (Grid 12) := box5125_13_gram12_run0Rows.map Grid.ofRows
private theorem box5125_13_gram12_run0_eq : (box5125_13_gram11_left.bind (run row5125Orientation.signs 7 0x6032324143b993a7b396a3964296)) = box5125_13_gram12_run0 := by decide +kernel

private theorem box5125_13_gram12_run : box5125_13_gram11_left.bind (run row5125Orientation.signs 7 0x6032324143b993a7b396a3964296) = box5125_13_gram12_run0 :=
  box5125_13_gram12_run0_eq

def box5125_13_gram12 : Tree 12 := .close 7 0x6032324143b993a7b396a3964296
private theorem box5125_13_gram12_checked : box5125_13_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box5125_13_gram12_run (by decide +kernel)

private def box5125_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram11_right.bind (run row5125Orientation.signs 8 0xa0949074a06464739063a043a461a031403164b943b976a993a7b396a396a1646473))).map Grid.toRows)
private def box5125_13_gram13_run0 : Option (Grid 12) := box5125_13_gram13_run0Rows.map Grid.ofRows
private theorem box5125_13_gram13_run0_eq : (box5125_13_gram11_right.bind (run row5125Orientation.signs 8 0xa0949074a06464739063a043a461a031403164b943b976a993a7b396a396a1646473)) = box5125_13_gram13_run0 := by decide +kernel

private def box5125_13_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram13_run0.bind (run row5125Orientation.signs 8 0xa0949074a06464739063a043a461a0314031))).map Grid.toRows)
private def box5125_13_gram13_run8 : Option (Grid 12) := box5125_13_gram13_run8Rows.map Grid.ofRows
private theorem box5125_13_gram13_run8_eq : (box5125_13_gram13_run0.bind (run row5125Orientation.signs 8 0xa0949074a06464739063a043a461a0314031)) = box5125_13_gram13_run8 := by decide +kernel

private def box5125_13_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram13_run8.bind (run row5125Orientation.signs 1 0xa094))).map Grid.toRows)
private def box5125_13_gram13_run16 : Option (Grid 12) := box5125_13_gram13_run16Rows.map Grid.ofRows
private theorem box5125_13_gram13_run16_eq : (box5125_13_gram13_run8.bind (run row5125Orientation.signs 1 0xa094)) = box5125_13_gram13_run16 := by decide +kernel

private theorem box5125_13_gram13_run : box5125_13_gram11_right.bind (run row5125Orientation.signs 17 0xa0949074a06464739063a043a461a031403164b943b976a993a7b396a396a1646473) = box5125_13_gram13_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0xa0949074a06464739063a043a461a031403164b943b976a993a7b396a396a1646473 box5125_13_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 1 0xa0949074a06464739063a043a461a0314031 box5125_13_gram13_run8_eq (box5125_13_gram13_run16_eq))

def box5125_13_gram13 : Tree 12 := .close 17 0xa0949074a06464739063a043a461a031403164b943b976a993a7b396a396a1646473
private theorem box5125_13_gram13_checked : box5125_13_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram13_run (by decide +kernel)

def box5125_13_gram11 : Tree 12 := .split 21 0x93a7a39692a5b365a26564b993a7a487a396a196917496baa6b9a4b974b993b7a697b48787ba76b9b7a9 6 9 (-93421462917516) box5125_13_gram12 box5125_13_gram13
private theorem box5125_13_gram11_checked : box5125_13_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram11_run box5125_13_gram11_left_eq box5125_13_gram11_right_eq box5125_13_gram12_checked box5125_13_gram13_checked

private def box5125_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram10_right.bind (run row5125Orientation.signs 8 0xa4b8a697a2b592b5917485ba76b974b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_13_gram14_run0 : Option (Grid 12) := box5125_13_gram14_run0Rows.map Grid.ofRows
private theorem box5125_13_gram14_run0_eq : (box5125_13_gram10_right.bind (run row5125Orientation.signs 8 0xa4b8a697a2b592b5917485ba76b974b9b7a9b5a9b4a9)) = box5125_13_gram14_run0 := by decide +kernel

private def box5125_13_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram14_run0.bind (run row5125Orientation.signs 3 0xa4b8a697a2b5))).map Grid.toRows)
private def box5125_13_gram14_run8 : Option (Grid 12) := box5125_13_gram14_run8Rows.map Grid.ofRows
private theorem box5125_13_gram14_run8_eq : (box5125_13_gram14_run0.bind (run row5125Orientation.signs 3 0xa4b8a697a2b5)) = box5125_13_gram14_run8 := by decide +kernel

private theorem box5125_13_gram14_run : box5125_13_gram10_right.bind (run row5125Orientation.signs 11 0xa4b8a697a2b592b5917485ba76b974b9b7a9b5a9b4a9) = box5125_13_gram14_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0xa4b8a697a2b592b5917485ba76b974b9b7a9b5a9b4a9 box5125_13_gram14_run0_eq (box5125_13_gram14_run8_eq)

private def box5125_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram14_run8 0 0 6 9 (-95661427252296) false).map Grid.toRows)
private def box5125_13_gram14_left : Option (Grid 12) := box5125_13_gram14_leftRows.map Grid.ofRows
private theorem box5125_13_gram14_left_eq : splitChild? row5125Orientation.signs box5125_13_gram14_run8 0 0 6 9 (-95661427252296) false = box5125_13_gram14_left := by decide +kernel

private def box5125_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram14_run8 0 0 6 9 (-95661427252296) true).map Grid.toRows)
private def box5125_13_gram14_right : Option (Grid 12) := box5125_13_gram14_rightRows.map Grid.ofRows
private theorem box5125_13_gram14_right_eq : splitChild? row5125Orientation.signs box5125_13_gram14_run8 0 0 6 9 (-95661427252296) true = box5125_13_gram14_right := by decide +kernel

private def box5125_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram14_left.bind (run row5125Orientation.signs 8 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164a19265a993a7a396937692a5a26586baa6b976b964b976a965a964a95196a695))).map Grid.toRows)
private def box5125_13_gram15_run0 : Option (Grid 12) := box5125_13_gram15_run0Rows.map Grid.ofRows
private theorem box5125_13_gram15_run0_eq : (box5125_13_gram14_left.bind (run row5125Orientation.signs 8 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164a19265a993a7a396937692a5a26586baa6b976b964b976a965a964a95196a695)) = box5125_13_gram15_run0 := by decide +kernel

private def box5125_13_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram15_run0.bind (run row5125Orientation.signs 8 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164a19265a993a7a396937692a5a26586ba))).map Grid.toRows)
private def box5125_13_gram15_run8 : Option (Grid 12) := box5125_13_gram15_run8Rows.map Grid.ofRows
private theorem box5125_13_gram15_run8_eq : (box5125_13_gram15_run0.bind (run row5125Orientation.signs 8 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164a19265a993a7a396937692a5a26586ba)) = box5125_13_gram15_run8 := by decide +kernel

private def box5125_13_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram15_run8.bind (run row5125Orientation.signs 8 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164))).map Grid.toRows)
private def box5125_13_gram15_run16 : Option (Grid 12) := box5125_13_gram15_run16Rows.map Grid.ofRows
private theorem box5125_13_gram15_run16_eq : (box5125_13_gram15_run8.bind (run row5125Orientation.signs 8 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164)) = box5125_13_gram15_run16 := by decide +kernel

private def box5125_13_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram15_run16.bind (run row5125Orientation.signs 7 0x9184816551b6b396b165b184a461))).map Grid.toRows)
private def box5125_13_gram15_run24 : Option (Grid 12) := box5125_13_gram15_run24Rows.map Grid.ofRows
private theorem box5125_13_gram15_run24_eq : (box5125_13_gram15_run16.bind (run row5125Orientation.signs 7 0x9184816551b6b396b165b184a461)) = box5125_13_gram15_run24 := by decide +kernel

private theorem box5125_13_gram15_run : box5125_13_gram14_left.bind (run row5125Orientation.signs 31 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164a19265a993a7a396937692a5a26586baa6b976b964b976a965a964a95196a695) = box5125_13_gram15_run24 :=
  run_from_eq row5125Orientation.signs 8 23 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164a19265a993a7a396937692a5a26586baa6b976b964b976a965a964a95196a695 box5125_13_gram15_run0_eq (run_from_eq row5125Orientation.signs 8 15 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164a19265a993a7a396937692a5a26586ba box5125_13_gram15_run8_eq (run_from_eq row5125Orientation.signs 8 7 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164 box5125_13_gram15_run16_eq (box5125_13_gram15_run24_eq)))

private def box5125_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram15_run24 0 0 10 11 (77582998204665) false).map Grid.toRows)
private def box5125_13_gram15_left : Option (Grid 12) := box5125_13_gram15_leftRows.map Grid.ofRows
private theorem box5125_13_gram15_left_eq : splitChild? row5125Orientation.signs box5125_13_gram15_run24 0 0 10 11 (77582998204665) false = box5125_13_gram15_left := by decide +kernel

private def box5125_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram15_run24 0 0 10 11 (77582998204665) true).map Grid.toRows)
private def box5125_13_gram15_right : Option (Grid 12) := box5125_13_gram15_rightRows.map Grid.ofRows
private theorem box5125_13_gram15_right_eq : splitChild? row5125Orientation.signs box5125_13_gram15_run24 0 0 10 11 (77582998204665) true = box5125_13_gram15_right := by decide +kernel

private def box5125_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram15_left.bind (run row5125Orientation.signs 8 0xa1868165a174a164647371434371a461865186ba85ba65ba51baa6b976b974b964b943b971b9b7a9b5a9b4a993a7a3b5))).map Grid.toRows)
private def box5125_13_gram16_run0 : Option (Grid 12) := box5125_13_gram16_run0Rows.map Grid.ofRows
private theorem box5125_13_gram16_run0_eq : (box5125_13_gram15_left.bind (run row5125Orientation.signs 8 0xa1868165a174a164647371434371a461865186ba85ba65ba51baa6b976b974b964b943b971b9b7a9b5a9b4a993a7a3b5)) = box5125_13_gram16_run0 := by decide +kernel

private def box5125_13_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram16_run0.bind (run row5125Orientation.signs 8 0xa1868165a174a164647371434371a461865186ba85ba65ba51baa6b976b974b9))).map Grid.toRows)
private def box5125_13_gram16_run8 : Option (Grid 12) := box5125_13_gram16_run8Rows.map Grid.ofRows
private theorem box5125_13_gram16_run8_eq : (box5125_13_gram16_run0.bind (run row5125Orientation.signs 8 0xa1868165a174a164647371434371a461865186ba85ba65ba51baa6b976b974b9)) = box5125_13_gram16_run8 := by decide +kernel

private def box5125_13_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram16_run8.bind (run row5125Orientation.signs 8 0xa1868165a174a164647371434371a461))).map Grid.toRows)
private def box5125_13_gram16_run16 : Option (Grid 12) := box5125_13_gram16_run16Rows.map Grid.ofRows
private theorem box5125_13_gram16_run16_eq : (box5125_13_gram16_run8.bind (run row5125Orientation.signs 8 0xa1868165a174a164647371434371a461)) = box5125_13_gram16_run16 := by decide +kernel

private theorem box5125_13_gram16_run : box5125_13_gram15_left.bind (run row5125Orientation.signs 24 0xa1868165a174a164647371434371a461865186ba85ba65ba51baa6b976b974b964b943b971b9b7a9b5a9b4a993a7a3b5) = box5125_13_gram16_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0xa1868165a174a164647371434371a461865186ba85ba65ba51baa6b976b974b964b943b971b9b7a9b5a9b4a993a7a3b5 box5125_13_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 8 0xa1868165a174a164647371434371a461865186ba85ba65ba51baa6b976b974b9 box5125_13_gram16_run8_eq (box5125_13_gram16_run16_eq))

def box5125_13_gram16 : Tree 12 := .close 24 0xa1868165a174a164647371434371a461865186ba85ba65ba51baa6b976b974b964b943b971b9b7a9b5a9b4a993a7a3b5
private theorem box5125_13_gram16_checked : box5125_13_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box5125_13_gram16_run (by decide +kernel)

private def box5125_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram15_right.bind (run row5125Orientation.signs 8 0x918686b59184865198ba85bab5a998a6a6b5))).map Grid.toRows)
private def box5125_13_gram17_run0 : Option (Grid 12) := box5125_13_gram17_run0Rows.map Grid.ofRows
private theorem box5125_13_gram17_run0_eq : (box5125_13_gram15_right.bind (run row5125Orientation.signs 8 0x918686b59184865198ba85bab5a998a6a6b5)) = box5125_13_gram17_run0 := by decide +kernel

private def box5125_13_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram17_run0.bind (run row5125Orientation.signs 1 0x9186))).map Grid.toRows)
private def box5125_13_gram17_run8 : Option (Grid 12) := box5125_13_gram17_run8Rows.map Grid.ofRows
private theorem box5125_13_gram17_run8_eq : (box5125_13_gram17_run0.bind (run row5125Orientation.signs 1 0x9186)) = box5125_13_gram17_run8 := by decide +kernel

private theorem box5125_13_gram17_run : box5125_13_gram15_right.bind (run row5125Orientation.signs 9 0x918686b59184865198ba85bab5a998a6a6b5) = box5125_13_gram17_run8 :=
  run_from_eq row5125Orientation.signs 8 1 0x918686b59184865198ba85bab5a998a6a6b5 box5125_13_gram17_run0_eq (box5125_13_gram17_run8_eq)

def box5125_13_gram17 : Tree 12 := .close 9 0x918686b59184865198ba85bab5a998a6a6b5
private theorem box5125_13_gram17_checked : box5125_13_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram17_run (by decide +kernel)

def box5125_13_gram15 : Tree 12 := .split 31 0x9184816551b6b396b165b184a46193a798a651a6a39686b5b3658165a164a19265a993a7a396937692a5a26586baa6b976b964b976a965a964a95196a695 10 11 (77582998204665) box5125_13_gram16 box5125_13_gram17
private theorem box5125_13_gram15_checked : box5125_13_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram15_run box5125_13_gram15_left_eq box5125_13_gram15_right_eq box5125_13_gram16_checked box5125_13_gram17_checked

private def box5125_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram14_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b396403193b7b3964371716376b993b7))).map Grid.toRows)
private def box5125_13_gram18_run0 : Option (Grid 12) := box5125_13_gram18_run0Rows.map Grid.ofRows
private theorem box5125_13_gram18_run0_eq : (box5125_13_gram14_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b396403193b7b3964371716376b993b7)) = box5125_13_gram18_run0 := by decide +kernel

private def box5125_13_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram18_run0.bind (run row5125Orientation.signs 5 0x93b7b39693b7b39693b7))).map Grid.toRows)
private def box5125_13_gram18_run8 : Option (Grid 12) := box5125_13_gram18_run8Rows.map Grid.ofRows
private theorem box5125_13_gram18_run8_eq : (box5125_13_gram18_run0.bind (run row5125Orientation.signs 5 0x93b7b39693b7b39693b7)) = box5125_13_gram18_run8 := by decide +kernel

private theorem box5125_13_gram18_run : box5125_13_gram14_right.bind (run row5125Orientation.signs 13 0x93b7b39693b7b39693b7b396403193b7b3964371716376b993b7) = box5125_13_gram18_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x93b7b39693b7b39693b7b396403193b7b3964371716376b993b7 box5125_13_gram18_run0_eq (box5125_13_gram18_run8_eq)

private def box5125_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram18_run8 0 0 10 11 (77582998204665) false).map Grid.toRows)
private def box5125_13_gram18_left : Option (Grid 12) := box5125_13_gram18_leftRows.map Grid.ofRows
private theorem box5125_13_gram18_left_eq : splitChild? row5125Orientation.signs box5125_13_gram18_run8 0 0 10 11 (77582998204665) false = box5125_13_gram18_left := by decide +kernel

private def box5125_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram18_run8 0 0 10 11 (77582998204665) true).map Grid.toRows)
private def box5125_13_gram18_right : Option (Grid 12) := box5125_13_gram18_rightRows.map Grid.ofRows
private theorem box5125_13_gram18_right_eq : splitChild? row5125Orientation.signs box5125_13_gram18_run8 0 0 10 11 (77582998204665) true = box5125_13_gram18_right := by decide +kernel

private def box5125_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram18_left.bind (run row5125Orientation.signs 8 0x918686b58194918498ba65a991a681969875917498ba87ba86ba85baa6b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_13_gram19_run0 : Option (Grid 12) := box5125_13_gram19_run0Rows.map Grid.ofRows
private theorem box5125_13_gram19_run0_eq : (box5125_13_gram18_left.bind (run row5125Orientation.signs 8 0x918686b58194918498ba65a991a681969875917498ba87ba86ba85baa6b974b9b7a9b5a9)) = box5125_13_gram19_run0 := by decide +kernel

private def box5125_13_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram19_run0.bind (run row5125Orientation.signs 8 0x918686b58194918498ba65a991a6819698759174))).map Grid.toRows)
private def box5125_13_gram19_run8 : Option (Grid 12) := box5125_13_gram19_run8Rows.map Grid.ofRows
private theorem box5125_13_gram19_run8_eq : (box5125_13_gram19_run0.bind (run row5125Orientation.signs 8 0x918686b58194918498ba65a991a6819698759174)) = box5125_13_gram19_run8 := by decide +kernel

private def box5125_13_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram19_run8.bind (run row5125Orientation.signs 2 0x918686b5))).map Grid.toRows)
private def box5125_13_gram19_run16 : Option (Grid 12) := box5125_13_gram19_run16Rows.map Grid.ofRows
private theorem box5125_13_gram19_run16_eq : (box5125_13_gram19_run8.bind (run row5125Orientation.signs 2 0x918686b5)) = box5125_13_gram19_run16 := by decide +kernel

private theorem box5125_13_gram19_run : box5125_13_gram18_left.bind (run row5125Orientation.signs 18 0x918686b58194918498ba65a991a681969875917498ba87ba86ba85baa6b974b9b7a9b5a9) = box5125_13_gram19_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x918686b58194918498ba65a991a681969875917498ba87ba86ba85baa6b974b9b7a9b5a9 box5125_13_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x918686b58194918498ba65a991a6819698759174 box5125_13_gram19_run8_eq (box5125_13_gram19_run16_eq))

def box5125_13_gram19 : Tree 12 := .close 18 0x918686b58194918498ba65a991a681969875917498ba87ba86ba85baa6b974b9b7a9b5a9
private theorem box5125_13_gram19_checked : box5125_13_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box5125_13_gram19_run (by decide +kernel)

private def box5125_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram18_right.bind (run row5125Orientation.signs 8 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9a4b893b7a0974076a2b56074906376b974b964b9b7a9b5a9b4a9a4b893b7b396))).map Grid.toRows)
private def box5125_13_gram20_run0 : Option (Grid 12) := box5125_13_gram20_run0Rows.map Grid.ofRows
private theorem box5125_13_gram20_run0_eq : (box5125_13_gram18_right.bind (run row5125Orientation.signs 8 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9a4b893b7a0974076a2b56074906376b974b964b9b7a9b5a9b4a9a4b893b7b396)) = box5125_13_gram20_run0 := by decide +kernel

private def box5125_13_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram20_run0.bind (run row5125Orientation.signs 8 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9a4b893b7a0974076a2b56074906376b9))).map Grid.toRows)
private def box5125_13_gram20_run8 : Option (Grid 12) := box5125_13_gram20_run8Rows.map Grid.ofRows
private theorem box5125_13_gram20_run8_eq : (box5125_13_gram20_run0.bind (run row5125Orientation.signs 8 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9a4b893b7a0974076a2b56074906376b9)) = box5125_13_gram20_run8 := by decide +kernel

private def box5125_13_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram20_run8.bind (run row5125Orientation.signs 8 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9))).map Grid.toRows)
private def box5125_13_gram20_run16 : Option (Grid 12) := box5125_13_gram20_run16Rows.map Grid.ofRows
private theorem box5125_13_gram20_run16_eq : (box5125_13_gram20_run8.bind (run row5125Orientation.signs 8 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9)) = box5125_13_gram20_run16 := by decide +kernel

private def box5125_13_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram20_run16.bind (run row5125Orientation.signs 8 0x6430431040b7b076b0a4b09490746074b063))).map Grid.toRows)
private def box5125_13_gram20_run24 : Option (Grid 12) := box5125_13_gram20_run24Rows.map Grid.ofRows
private theorem box5125_13_gram20_run24_eq : (box5125_13_gram20_run16.bind (run row5125Orientation.signs 8 0x6430431040b7b076b0a4b09490746074b063)) = box5125_13_gram20_run24 := by decide +kernel

private def box5125_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram20_run24.bind (run row5125Orientation.signs 1 0x6430))).map Grid.toRows)
private def box5125_13_gram20_run32 : Option (Grid 12) := box5125_13_gram20_run32Rows.map Grid.ofRows
private theorem box5125_13_gram20_run32_eq : (box5125_13_gram20_run24.bind (run row5125Orientation.signs 1 0x6430)) = box5125_13_gram20_run32 := by decide +kernel

private theorem box5125_13_gram20_run : box5125_13_gram18_right.bind (run row5125Orientation.signs 33 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9a4b893b7a0974076a2b56074906376b974b964b9b7a9b5a9b4a9a4b893b7b396) = box5125_13_gram20_run32 :=
  run_from_eq row5125Orientation.signs 8 25 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9a4b893b7a0974076a2b56074906376b974b964b9b7a9b5a9b4a9a4b893b7b396 box5125_13_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 17 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9a4b893b7a0974076a2b56074906376b9 box5125_13_gram20_run8_eq (run_from_eq row5125Orientation.signs 8 9 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9 box5125_13_gram20_run16_eq (run_from_eq row5125Orientation.signs 8 1 0x6430431040b7b076b0a4b09490746074b063 box5125_13_gram20_run24_eq (box5125_13_gram20_run32_eq))))

def box5125_13_gram20 : Tree 12 := .close 33 0x6430431040b7b076b0a4b09490746074b06390634063a0724031431074b964b9b4a9a4b893b7a0974076a2b56074906376b974b964b9b7a9b5a9b4a9a4b893b7b396
private theorem box5125_13_gram20_checked : box5125_13_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram20_run (by decide +kernel)

def box5125_13_gram18 : Tree 12 := .split 13 0x93b7b39693b7b39693b7b396403193b7b3964371716376b993b7 10 11 (77582998204665) box5125_13_gram19 box5125_13_gram20
private theorem box5125_13_gram18_checked : box5125_13_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box5125_13_gram18_run box5125_13_gram18_left_eq box5125_13_gram18_right_eq box5125_13_gram19_checked box5125_13_gram20_checked

def box5125_13_gram14 : Tree 12 := .split 11 0xa4b8a697a2b592b5917485ba76b974b9b7a9b5a9b4a9 6 9 (-95661427252296) box5125_13_gram15 box5125_13_gram18
private theorem box5125_13_gram14_checked : box5125_13_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_13_gram14_run box5125_13_gram14_left_eq box5125_13_gram14_right_eq box5125_13_gram15_checked box5125_13_gram18_checked

def box5125_13_gram10 : Tree 12 := .split 1 0xa695 10 11 (60949429503886) box5125_13_gram11 box5125_13_gram14
private theorem box5125_13_gram10_checked : box5125_13_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram10_run box5125_13_gram10_left_eq box5125_13_gram10_right_eq box5125_13_gram11_checked box5125_13_gram14_checked

private def box5125_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram9_right.bind (run row5125Orientation.signs 5 0x7621a196a6b9a6979163))).map Grid.toRows)
private def box5125_13_gram21_run0 : Option (Grid 12) := box5125_13_gram21_run0Rows.map Grid.ofRows
private theorem box5125_13_gram21_run0_eq : (box5125_13_gram9_right.bind (run row5125Orientation.signs 5 0x7621a196a6b9a6979163)) = box5125_13_gram21_run0 := by decide +kernel

private theorem box5125_13_gram21_run : box5125_13_gram9_right.bind (run row5125Orientation.signs 5 0x7621a196a6b9a6979163) = box5125_13_gram21_run0 :=
  box5125_13_gram21_run0_eq

private def box5125_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram21_run0 0 0 10 11 (60949429503886) false).map Grid.toRows)
private def box5125_13_gram21_left : Option (Grid 12) := box5125_13_gram21_leftRows.map Grid.ofRows
private theorem box5125_13_gram21_left_eq : splitChild? row5125Orientation.signs box5125_13_gram21_run0 0 0 10 11 (60949429503886) false = box5125_13_gram21_left := by decide +kernel

private def box5125_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram21_run0 0 0 10 11 (60949429503886) true).map Grid.toRows)
private def box5125_13_gram21_right : Option (Grid 12) := box5125_13_gram21_rightRows.map Grid.ofRows
private theorem box5125_13_gram21_right_eq : splitChild? row5125Orientation.signs box5125_13_gram21_run0 0 0 10 11 (60949429503886) true = box5125_13_gram21_right := by decide +kernel

private def box5125_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram21_left.bind (run row5125Orientation.signs 7 0x74b993b7b48787ba85bab7a9b5a9))).map Grid.toRows)
private def box5125_13_gram22_run0 : Option (Grid 12) := box5125_13_gram22_run0Rows.map Grid.ofRows
private theorem box5125_13_gram22_run0_eq : (box5125_13_gram21_left.bind (run row5125Orientation.signs 7 0x74b993b7b48787ba85bab7a9b5a9)) = box5125_13_gram22_run0 := by decide +kernel

private theorem box5125_13_gram22_run : box5125_13_gram21_left.bind (run row5125Orientation.signs 7 0x74b993b7b48787ba85bab7a9b5a9) = box5125_13_gram22_run0 :=
  box5125_13_gram22_run0_eq

private def box5125_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram22_run0 0 0 6 9 (-50342003818984) false).map Grid.toRows)
private def box5125_13_gram22_left : Option (Grid 12) := box5125_13_gram22_leftRows.map Grid.ofRows
private theorem box5125_13_gram22_left_eq : splitChild? row5125Orientation.signs box5125_13_gram22_run0 0 0 6 9 (-50342003818984) false = box5125_13_gram22_left := by decide +kernel

private def box5125_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram22_run0 0 0 6 9 (-50342003818984) true).map Grid.toRows)
private def box5125_13_gram22_right : Option (Grid 12) := box5125_13_gram22_rightRows.map Grid.ofRows
private theorem box5125_13_gram22_right_eq : splitChild? row5125Orientation.signs box5125_13_gram22_run0 0 0 6 9 (-50342003818984) true = box5125_13_gram22_right := by decide +kernel

private def box5125_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram22_left.bind (run row5125Orientation.signs 8 0xb396421093a7a396b176b173403193a7b396a3967143437193a7a3967163a6b976b993b7b396))).map Grid.toRows)
private def box5125_13_gram23_run0 : Option (Grid 12) := box5125_13_gram23_run0Rows.map Grid.ofRows
private theorem box5125_13_gram23_run0_eq : (box5125_13_gram22_left.bind (run row5125Orientation.signs 8 0xb396421093a7a396b176b173403193a7b396a3967143437193a7a3967163a6b976b993b7b396)) = box5125_13_gram23_run0 := by decide +kernel

private def box5125_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram23_run0.bind (run row5125Orientation.signs 8 0xb396421093a7a396b176b173403193a7b396a3967143))).map Grid.toRows)
private def box5125_13_gram23_run8 : Option (Grid 12) := box5125_13_gram23_run8Rows.map Grid.ofRows
private theorem box5125_13_gram23_run8_eq : (box5125_13_gram23_run0.bind (run row5125Orientation.signs 8 0xb396421093a7a396b176b173403193a7b396a3967143)) = box5125_13_gram23_run8 := by decide +kernel

private def box5125_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram23_run8.bind (run row5125Orientation.signs 3 0xb396421093a7))).map Grid.toRows)
private def box5125_13_gram23_run16 : Option (Grid 12) := box5125_13_gram23_run16Rows.map Grid.ofRows
private theorem box5125_13_gram23_run16_eq : (box5125_13_gram23_run8.bind (run row5125Orientation.signs 3 0xb396421093a7)) = box5125_13_gram23_run16 := by decide +kernel

private theorem box5125_13_gram23_run : box5125_13_gram22_left.bind (run row5125Orientation.signs 19 0xb396421093a7a396b176b173403193a7b396a3967143437193a7a3967163a6b976b993b7b396) = box5125_13_gram23_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0xb396421093a7a396b176b173403193a7b396a3967143437193a7a3967163a6b976b993b7b396 box5125_13_gram23_run0_eq (run_from_eq row5125Orientation.signs 8 3 0xb396421093a7a396b176b173403193a7b396a3967143 box5125_13_gram23_run8_eq (box5125_13_gram23_run16_eq))

private def box5125_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram23_run16 0 0 10 11 (44315860803107) false).map Grid.toRows)
private def box5125_13_gram23_left : Option (Grid 12) := box5125_13_gram23_leftRows.map Grid.ofRows
private theorem box5125_13_gram23_left_eq : splitChild? row5125Orientation.signs box5125_13_gram23_run16 0 0 10 11 (44315860803107) false = box5125_13_gram23_left := by decide +kernel

private def box5125_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram23_run16 0 0 10 11 (44315860803107) true).map Grid.toRows)
private def box5125_13_gram23_right : Option (Grid 12) := box5125_13_gram23_rightRows.map Grid.ofRows
private theorem box5125_13_gram23_right_eq : splitChild? row5125Orientation.signs box5125_13_gram23_run16 0 0 10 11 (44315860803107) true = box5125_13_gram23_right := by decide +kernel

private def box5125_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram23_left.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a196819686b59875b2659174817498ba87ba86ba85ba65baa6b974b9b7a9b5a993a7a3b5))).map Grid.toRows)
private def box5125_13_gram24_run0 : Option (Grid 12) := box5125_13_gram24_run0Rows.map Grid.ofRows
private theorem box5125_13_gram24_run0_eq : (box5125_13_gram23_left.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a196819686b59875b2659174817498ba87ba86ba85ba65baa6b974b9b7a9b5a993a7a3b5)) = box5125_13_gram24_run0 := by decide +kernel

private def box5125_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram24_run0.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a196819686b59875b2659174817498ba87ba86ba))).map Grid.toRows)
private def box5125_13_gram24_run8 : Option (Grid 12) := box5125_13_gram24_run8Rows.map Grid.ofRows
private theorem box5125_13_gram24_run8_eq : (box5125_13_gram24_run0.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a196819686b59875b2659174817498ba87ba86ba)) = box5125_13_gram24_run8 := by decide +kernel

private def box5125_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram24_run8.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a1968196))).map Grid.toRows)
private def box5125_13_gram24_run16 : Option (Grid 12) := box5125_13_gram24_run16Rows.map Grid.ofRows
private theorem box5125_13_gram24_run16_eq : (box5125_13_gram24_run8.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a1968196)) = box5125_13_gram24_run16 := by decide +kernel

private def box5125_13_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram24_run16.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b9))).map Grid.toRows)
private def box5125_13_gram24_run24 : Option (Grid 12) := box5125_13_gram24_run24Rows.map Grid.ofRows
private theorem box5125_13_gram24_run24_eq : (box5125_13_gram24_run16.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b9)) = box5125_13_gram24_run24 := by decide +kernel

private def box5125_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram24_run24.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1))).map Grid.toRows)
private def box5125_13_gram24_run32 : Option (Grid 12) := box5125_13_gram24_run32Rows.map Grid.ofRows
private theorem box5125_13_gram24_run32_eq : (box5125_13_gram24_run24.bind (run row5125Orientation.signs 8 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1)) = box5125_13_gram24_run32 := by decide +kernel

private def box5125_13_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram24_run32.bind (run row5125Orientation.signs 2 0x324142ba))).map Grid.toRows)
private def box5125_13_gram24_run40 : Option (Grid 12) := box5125_13_gram24_run40Rows.map Grid.ofRows
private theorem box5125_13_gram24_run40_eq : (box5125_13_gram24_run32.bind (run row5125Orientation.signs 2 0x324142ba)) = box5125_13_gram24_run40 := by decide +kernel

private theorem box5125_13_gram24_run : box5125_13_gram23_left.bind (run row5125Orientation.signs 42 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a196819686b59875b2659174817498ba87ba86ba85ba65baa6b974b9b7a9b5a993a7a3b5) = box5125_13_gram24_run40 :=
  run_from_eq row5125Orientation.signs 8 34 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a196819686b59875b2659174817498ba87ba86ba85ba65baa6b974b9b7a9b5a993a7a3b5 box5125_13_gram24_run0_eq (run_from_eq row5125Orientation.signs 8 26 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a196819686b59875b2659174817498ba87ba86ba box5125_13_gram24_run8_eq (run_from_eq row5125Orientation.signs 8 18 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a1968196 box5125_13_gram24_run16_eq (run_from_eq row5125Orientation.signs 8 10 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b9 box5125_13_gram24_run24_eq (run_from_eq row5125Orientation.signs 8 2 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1 box5125_13_gram24_run32_eq (box5125_13_gram24_run40_eq)))))

def box5125_13_gram24 : Tree 12 := .close 42 0x324142baa4b943b9b4a993a7b396a396a2b5a2b1a461b26193a7a3964296b184a164a4b964b993a7b487a487b1a6a396a196819686b59875b2659174817498ba87ba86ba85ba65baa6b974b9b7a9b5a993a7a3b5
private theorem box5125_13_gram24_checked : box5125_13_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box5125_13_gram24_run (by decide +kernel)

private def box5125_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram23_right.bind (run row5125Orientation.signs 8 0x615265b151a9b1a85187a196819671969184817461737143437198ba51a7a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9))).map Grid.toRows)
private def box5125_13_gram25_run0 : Option (Grid 12) := box5125_13_gram25_run0Rows.map Grid.ofRows
private theorem box5125_13_gram25_run0_eq : (box5125_13_gram23_right.bind (run row5125Orientation.signs 8 0x615265b151a9b1a85187a196819671969184817461737143437198ba51a7a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9)) = box5125_13_gram25_run0 := by decide +kernel

private def box5125_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram25_run0.bind (run row5125Orientation.signs 8 0x615265b151a9b1a85187a196819671969184817461737143437198ba51a7a196819698759174716398ba))).map Grid.toRows)
private def box5125_13_gram25_run8 : Option (Grid 12) := box5125_13_gram25_run8Rows.map Grid.ofRows
private theorem box5125_13_gram25_run8_eq : (box5125_13_gram25_run0.bind (run row5125Orientation.signs 8 0x615265b151a9b1a85187a196819671969184817461737143437198ba51a7a196819698759174716398ba)) = box5125_13_gram25_run8 := by decide +kernel

private def box5125_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram25_run8.bind (run row5125Orientation.signs 8 0x615265b151a9b1a85187a1968196719691848174617371434371))).map Grid.toRows)
private def box5125_13_gram25_run16 : Option (Grid 12) := box5125_13_gram25_run16Rows.map Grid.ofRows
private theorem box5125_13_gram25_run16_eq : (box5125_13_gram25_run8.bind (run row5125Orientation.signs 8 0x615265b151a9b1a85187a1968196719691848174617371434371)) = box5125_13_gram25_run16 := by decide +kernel

private def box5125_13_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram25_run16.bind (run row5125Orientation.signs 5 0x615265b151a9b1a85187))).map Grid.toRows)
private def box5125_13_gram25_run24 : Option (Grid 12) := box5125_13_gram25_run24Rows.map Grid.ofRows
private theorem box5125_13_gram25_run24_eq : (box5125_13_gram25_run16.bind (run row5125Orientation.signs 5 0x615265b151a9b1a85187)) = box5125_13_gram25_run24 := by decide +kernel

private theorem box5125_13_gram25_run : box5125_13_gram23_right.bind (run row5125Orientation.signs 29 0x615265b151a9b1a85187a196819671969184817461737143437198ba51a7a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9) = box5125_13_gram25_run24 :=
  run_from_eq row5125Orientation.signs 8 21 0x615265b151a9b1a85187a196819671969184817461737143437198ba51a7a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9 box5125_13_gram25_run0_eq (run_from_eq row5125Orientation.signs 8 13 0x615265b151a9b1a85187a196819671969184817461737143437198ba51a7a196819698759174716398ba box5125_13_gram25_run8_eq (run_from_eq row5125Orientation.signs 8 5 0x615265b151a9b1a85187a1968196719691848174617371434371 box5125_13_gram25_run16_eq (box5125_13_gram25_run24_eq)))

def box5125_13_gram25 : Tree 12 := .close 29 0x615265b151a9b1a85187a196819671969184817461737143437198ba51a7a196819698759174716398ba87ba86ba85baa6b976b974b9b7a9b5a9
private theorem box5125_13_gram25_checked : box5125_13_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram25_run (by decide +kernel)

def box5125_13_gram23 : Tree 12 := .split 19 0xb396421093a7a396b176b173403193a7b396a3967143437193a7a3967163a6b976b993b7b396 10 11 (44315860803107) box5125_13_gram24 box5125_13_gram25
private theorem box5125_13_gram23_checked : box5125_13_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram23_run box5125_13_gram23_left_eq box5125_13_gram23_right_eq box5125_13_gram24_checked box5125_13_gram25_checked

private def box5125_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram22_right.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697a17581756173714351624371762165a951a7617371635163a6b976b965b9a697))).map Grid.toRows)
private def box5125_13_gram26_run0 : Option (Grid 12) := box5125_13_gram26_run0Rows.map Grid.ofRows
private theorem box5125_13_gram26_run0_eq : (box5125_13_gram22_right.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697a17581756173714351624371762165a951a7617371635163a6b976b965b9a697)) = box5125_13_gram26_run0 := by decide +kernel

private def box5125_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram26_run0.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697a17581756173714351624371762165a9))).map Grid.toRows)
private def box5125_13_gram26_run8 : Option (Grid 12) := box5125_13_gram26_run8Rows.map Grid.ofRows
private theorem box5125_13_gram26_run8_eq : (box5125_13_gram26_run0.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697a17581756173714351624371762165a9)) = box5125_13_gram26_run8 := by decide +kernel

private def box5125_13_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram26_run8.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697))).map Grid.toRows)
private def box5125_13_gram26_run16 : Option (Grid 12) := box5125_13_gram26_run16Rows.map Grid.ofRows
private theorem box5125_13_gram26_run16_eq : (box5125_13_gram26_run8.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697)) = box5125_13_gram26_run16 := by decide +kernel

private def box5125_13_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram26_run16.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695b165b1848174))).map Grid.toRows)
private def box5125_13_gram26_run24 : Option (Grid 12) := box5125_13_gram26_run24Rows.map Grid.ofRows
private theorem box5125_13_gram26_run24_eq : (box5125_13_gram26_run16.bind (run row5125Orientation.signs 8 0x651051ba65a9b1a6a695b165b1848174)) = box5125_13_gram26_run24 := by decide +kernel

private theorem box5125_13_gram26_run : box5125_13_gram22_right.bind (run row5125Orientation.signs 32 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697a17581756173714351624371762165a951a7617371635163a6b976b965b9a697) = box5125_13_gram26_run24 :=
  run_from_eq row5125Orientation.signs 8 24 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697a17581756173714351624371762165a951a7617371635163a6b976b965b9a697 box5125_13_gram26_run0_eq (run_from_eq row5125Orientation.signs 8 16 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697a17581756173714351624371762165a9 box5125_13_gram26_run8_eq (run_from_eq row5125Orientation.signs 8 8 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697 box5125_13_gram26_run16_eq (box5125_13_gram26_run24_eq)))

def box5125_13_gram26 : Tree 12 := .close 32 0x651051ba65a9b1a6a695b165b18481745062605260315031652165a951a7a697a17581756173714351624371762165a951a7617371635163a6b976b965b9a697
private theorem box5125_13_gram26_checked : box5125_13_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram26_run (by decide +kernel)

def box5125_13_gram22 : Tree 12 := .split 7 0x74b993b7b48787ba85bab7a9b5a9 6 9 (-50342003818984) box5125_13_gram23 box5125_13_gram26
private theorem box5125_13_gram22_checked : box5125_13_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram22_run box5125_13_gram22_left_eq box5125_13_gram22_right_eq box5125_13_gram23_checked box5125_13_gram26_checked

private def box5125_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram21_right.bind (run row5125Orientation.signs 8 0x40317143437182b5917481746173716385baa6b976b974b9b7a9b5a9b4a9b1a9))).map Grid.toRows)
private def box5125_13_gram27_run0 : Option (Grid 12) := box5125_13_gram27_run0Rows.map Grid.ofRows
private theorem box5125_13_gram27_run0_eq : (box5125_13_gram21_right.bind (run row5125Orientation.signs 8 0x40317143437182b5917481746173716385baa6b976b974b9b7a9b5a9b4a9b1a9)) = box5125_13_gram27_run0 := by decide +kernel

private def box5125_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram27_run0.bind (run row5125Orientation.signs 8 0x40317143437182b59174817461737163))).map Grid.toRows)
private def box5125_13_gram27_run8 : Option (Grid 12) := box5125_13_gram27_run8Rows.map Grid.ofRows
private theorem box5125_13_gram27_run8_eq : (box5125_13_gram27_run0.bind (run row5125Orientation.signs 8 0x40317143437182b59174817461737163)) = box5125_13_gram27_run8 := by decide +kernel

private theorem box5125_13_gram27_run : box5125_13_gram21_right.bind (run row5125Orientation.signs 16 0x40317143437182b5917481746173716385baa6b976b974b9b7a9b5a9b4a9b1a9) = box5125_13_gram27_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0x40317143437182b5917481746173716385baa6b976b974b9b7a9b5a9b4a9b1a9 box5125_13_gram27_run0_eq (box5125_13_gram27_run8_eq)

private def box5125_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram27_run8 0 0 6 9 (-50342003818984) false).map Grid.toRows)
private def box5125_13_gram27_left : Option (Grid 12) := box5125_13_gram27_leftRows.map Grid.ofRows
private theorem box5125_13_gram27_left_eq : splitChild? row5125Orientation.signs box5125_13_gram27_run8 0 0 6 9 (-50342003818984) false = box5125_13_gram27_left := by decide +kernel

private def box5125_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram27_run8 0 0 6 9 (-50342003818984) true).map Grid.toRows)
private def box5125_13_gram27_right : Option (Grid 12) := box5125_13_gram27_rightRows.map Grid.ofRows
private theorem box5125_13_gram27_right_eq : splitChild? row5125Orientation.signs box5125_13_gram27_run8 0 0 6 9 (-50342003818984) true = box5125_13_gram27_right := by decide +kernel

private def box5125_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram27_left.bind (run row5125Orientation.signs 8 0x81b5b18451a7a196a697b17651637621213065a9a6973261762121303210213064b93261))).map Grid.toRows)
private def box5125_13_gram28_run0 : Option (Grid 12) := box5125_13_gram28_run0Rows.map Grid.ofRows
private theorem box5125_13_gram28_run0_eq : (box5125_13_gram27_left.bind (run row5125Orientation.signs 8 0x81b5b18451a7a196a697b17651637621213065a9a6973261762121303210213064b93261)) = box5125_13_gram28_run0 := by decide +kernel

private def box5125_13_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram28_run0.bind (run row5125Orientation.signs 8 0x81b5b18451a7a196a697b17651637621213065a9))).map Grid.toRows)
private def box5125_13_gram28_run8 : Option (Grid 12) := box5125_13_gram28_run8Rows.map Grid.ofRows
private theorem box5125_13_gram28_run8_eq : (box5125_13_gram28_run0.bind (run row5125Orientation.signs 8 0x81b5b18451a7a196a697b17651637621213065a9)) = box5125_13_gram28_run8 := by decide +kernel

private def box5125_13_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram28_run8.bind (run row5125Orientation.signs 2 0x81b5b184))).map Grid.toRows)
private def box5125_13_gram28_run16 : Option (Grid 12) := box5125_13_gram28_run16Rows.map Grid.ofRows
private theorem box5125_13_gram28_run16_eq : (box5125_13_gram28_run8.bind (run row5125Orientation.signs 2 0x81b5b184)) = box5125_13_gram28_run16 := by decide +kernel

private theorem box5125_13_gram28_run : box5125_13_gram27_left.bind (run row5125Orientation.signs 18 0x81b5b18451a7a196a697b17651637621213065a9a6973261762121303210213064b93261) = box5125_13_gram28_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x81b5b18451a7a196a697b17651637621213065a9a6973261762121303210213064b93261 box5125_13_gram28_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x81b5b18451a7a196a697b17651637621213065a9 box5125_13_gram28_run8_eq (box5125_13_gram28_run16_eq))

private def box5125_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram28_run16 0 0 10 11 (77582998204665) false).map Grid.toRows)
private def box5125_13_gram28_left : Option (Grid 12) := box5125_13_gram28_leftRows.map Grid.ofRows
private theorem box5125_13_gram28_left_eq : splitChild? row5125Orientation.signs box5125_13_gram28_run16 0 0 10 11 (77582998204665) false = box5125_13_gram28_left := by decide +kernel

private def box5125_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_13_gram28_run16 0 0 10 11 (77582998204665) true).map Grid.toRows)
private def box5125_13_gram28_right : Option (Grid 12) := box5125_13_gram28_rightRows.map Grid.ofRows
private theorem box5125_13_gram28_right_eq : splitChild? row5125Orientation.signs box5125_13_gram28_run16 0 0 10 11 (77582998204665) true = box5125_13_gram28_right := by decide +kernel

private def box5125_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram28_left.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184))).map Grid.toRows)
private def box5125_13_gram29_run0 : Option (Grid 12) := box5125_13_gram29_run0Rows.map Grid.ofRows
private theorem box5125_13_gram29_run0_eq : (box5125_13_gram28_left.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184)) = box5125_13_gram29_run0 := by decide +kernel

private def box5125_13_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram29_run0.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196987591747143437198ba87ba86ba85ba))).map Grid.toRows)
private def box5125_13_gram29_run8 : Option (Grid 12) := box5125_13_gram29_run8Rows.map Grid.ofRows
private theorem box5125_13_gram29_run8_eq : (box5125_13_gram29_run0.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196987591747143437198ba87ba86ba85ba)) = box5125_13_gram29_run8 := by decide +kernel

private def box5125_13_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram29_run8.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196))).map Grid.toRows)
private def box5125_13_gram29_run16 : Option (Grid 12) := box5125_13_gram29_run16Rows.map Grid.ofRows
private theorem box5125_13_gram29_run16_eq : (box5125_13_gram29_run8.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196)) = box5125_13_gram29_run16 := by decide +kernel

private def box5125_13_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram29_run16.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287407686b582b54295b265607482719261))).map Grid.toRows)
private def box5125_13_gram29_run24 : Option (Grid 12) := box5125_13_gram29_run24Rows.map Grid.ofRows
private theorem box5125_13_gram29_run24_eq : (box5125_13_gram29_run16.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287407686b582b54295b265607482719261)) = box5125_13_gram29_run24 := by decide +kernel

private def box5125_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram29_run24.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287))).map Grid.toRows)
private def box5125_13_gram29_run32 : Option (Grid 12) := box5125_13_gram29_run32Rows.map Grid.ofRows
private theorem box5125_13_gram29_run32_eq : (box5125_13_gram29_run24.bind (run row5125Orientation.signs 8 0x60424261427064306420421064984287)) = box5125_13_gram29_run32 := by decide +kernel

private theorem box5125_13_gram29_run : box5125_13_gram28_left.bind (run row5125Orientation.signs 40 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184) = box5125_13_gram29_run32 :=
  run_from_eq row5125Orientation.signs 8 32 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184 box5125_13_gram29_run0_eq (run_from_eq row5125Orientation.signs 8 24 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196987591747143437198ba87ba86ba85ba box5125_13_gram29_run8_eq (run_from_eq row5125Orientation.signs 8 16 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196 box5125_13_gram29_run16_eq (run_from_eq row5125Orientation.signs 8 8 0x60424261427064306420421064984287407686b582b54295b265607482719261 box5125_13_gram29_run24_eq (box5125_13_gram29_run32_eq))))

def box5125_13_gram29 : Tree 12 := .close 40 0x60424261427064306420421064984287407686b582b54295b26560748271926164314031652198ba65a9548751878196987591747143437198ba87ba86ba85baa6b976b974b9b7a9b5a951a7a1b5b184
private theorem box5125_13_gram29_checked : box5125_13_gram29.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box5125_13_gram29_run (by decide +kernel)

private def box5125_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram28_right.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b561737163516385baa6b976b965b974b964b9b7a9b5a9b4a9a4b8))).map Grid.toRows)
private def box5125_13_gram30_run0 : Option (Grid 12) := box5125_13_gram30_run0Rows.map Grid.ofRows
private theorem box5125_13_gram30_run0_eq : (box5125_13_gram28_right.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b561737163516385baa6b976b965b974b964b9b7a9b5a9b4a9a4b8)) = box5125_13_gram30_run0 := by decide +kernel

private def box5125_13_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram30_run0.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b561737163516385baa6b9))).map Grid.toRows)
private def box5125_13_gram30_run8 : Option (Grid 12) := box5125_13_gram30_run8Rows.map Grid.ofRows
private theorem box5125_13_gram30_run8_eq : (box5125_13_gram30_run0.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b561737163516385baa6b9)) = box5125_13_gram30_run8 := by decide +kernel

private def box5125_13_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram30_run8.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187))).map Grid.toRows)
private def box5125_13_gram30_run16 : Option (Grid 12) := box5125_13_gram30_run16Rows.map Grid.ofRows
private theorem box5125_13_gram30_run16_eq : (box5125_13_gram30_run8.bind (run row5125Orientation.signs 8 0x60424261425164704270421074b9b4a964a954a9a4b854b85187)) = box5125_13_gram30_run16 := by decide +kernel

private def box5125_13_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram30_run16.bind (run row5125Orientation.signs 5 0x60424261425164704270))).map Grid.toRows)
private def box5125_13_gram30_run24 : Option (Grid 12) := box5125_13_gram30_run24Rows.map Grid.ofRows
private theorem box5125_13_gram30_run24_eq : (box5125_13_gram30_run16.bind (run row5125Orientation.signs 5 0x60424261425164704270)) = box5125_13_gram30_run24 := by decide +kernel

private theorem box5125_13_gram30_run : box5125_13_gram28_right.bind (run row5125Orientation.signs 29 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b561737163516385baa6b976b965b974b964b9b7a9b5a9b4a9a4b8) = box5125_13_gram30_run24 :=
  run_from_eq row5125Orientation.signs 8 21 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b561737163516385baa6b976b965b974b964b9b7a9b5a9b4a9a4b8 box5125_13_gram30_run0_eq (run_from_eq row5125Orientation.signs 8 13 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b561737163516385baa6b9 box5125_13_gram30_run8_eq (run_from_eq row5125Orientation.signs 8 5 0x60424261425164704270421074b9b4a964a954a9a4b854b85187 box5125_13_gram30_run16_eq (box5125_13_gram30_run24_eq)))

def box5125_13_gram30 : Tree 12 := .close 29 0x60424261425164704270421074b9b4a964a954a9a4b854b85187407687b581b561737163516385baa6b976b965b974b964b9b7a9b5a9b4a9a4b8
private theorem box5125_13_gram30_checked : box5125_13_gram30.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram30_run (by decide +kernel)

def box5125_13_gram28 : Tree 12 := .split 18 0x81b5b18451a7a196a697b17651637621213065a9a6973261762121303210213064b93261 10 11 (77582998204665) box5125_13_gram29 box5125_13_gram30
private theorem box5125_13_gram28_checked : box5125_13_gram28.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram28_run box5125_13_gram28_left_eq box5125_13_gram28_right_eq box5125_13_gram29_checked box5125_13_gram30_checked

private def box5125_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram27_right.bind (run row5125Orientation.signs 8 0x71a5a175716361725162213076b965b965a951a7a19691633261))).map Grid.toRows)
private def box5125_13_gram31_run0 : Option (Grid 12) := box5125_13_gram31_run0Rows.map Grid.ofRows
private theorem box5125_13_gram31_run0_eq : (box5125_13_gram27_right.bind (run row5125Orientation.signs 8 0x71a5a175716361725162213076b965b965a951a7a19691633261)) = box5125_13_gram31_run0 := by decide +kernel

private def box5125_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram31_run0.bind (run row5125Orientation.signs 5 0x71a5a175716361725162))).map Grid.toRows)
private def box5125_13_gram31_run8 : Option (Grid 12) := box5125_13_gram31_run8Rows.map Grid.ofRows
private theorem box5125_13_gram31_run8_eq : (box5125_13_gram31_run0.bind (run row5125Orientation.signs 5 0x71a5a175716361725162)) = box5125_13_gram31_run8 := by decide +kernel

private theorem box5125_13_gram31_run : box5125_13_gram27_right.bind (run row5125Orientation.signs 13 0x71a5a175716361725162213076b965b965a951a7a19691633261) = box5125_13_gram31_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x71a5a175716361725162213076b965b965a951a7a19691633261 box5125_13_gram31_run0_eq (box5125_13_gram31_run8_eq)

def box5125_13_gram31 : Tree 12 := .close 13 0x71a5a175716361725162213076b965b965a951a7a19691633261
private theorem box5125_13_gram31_checked : box5125_13_gram31.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram31_run (by decide +kernel)

def box5125_13_gram27 : Tree 12 := .split 16 0x40317143437182b5917481746173716385baa6b976b974b9b7a9b5a9b4a9b1a9 6 9 (-50342003818984) box5125_13_gram28 box5125_13_gram31
private theorem box5125_13_gram27_checked : box5125_13_gram27.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box5125_13_gram27_run box5125_13_gram27_left_eq box5125_13_gram27_right_eq box5125_13_gram28_checked box5125_13_gram31_checked

def box5125_13_gram21 : Tree 12 := .split 5 0x7621a196a6b9a6979163 10 11 (60949429503886) box5125_13_gram22 box5125_13_gram27
private theorem box5125_13_gram21_checked : box5125_13_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_13_gram21_run box5125_13_gram21_left_eq box5125_13_gram21_right_eq box5125_13_gram22_checked box5125_13_gram27_checked

def box5125_13_gram9 : Tree 12 := .split 2 0xb7a5b5a9 6 9 (-73001715535640) box5125_13_gram10 box5125_13_gram21
private theorem box5125_13_gram9_checked : box5125_13_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_13_gram9_run box5125_13_gram9_left_eq box5125_13_gram9_right_eq box5125_13_gram10_checked box5125_13_gram21_checked

private def box5125_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram8_right.bind (run row5125Orientation.signs 8 0x403143214270213043724072324140314295437174a954a9a4b854b7ba75716376b9b7a9b4a9))).map Grid.toRows)
private def box5125_13_gram32_run0 : Option (Grid 12) := box5125_13_gram32_run0Rows.map Grid.ofRows
private theorem box5125_13_gram32_run0_eq : (box5125_13_gram8_right.bind (run row5125Orientation.signs 8 0x403143214270213043724072324140314295437174a954a9a4b854b7ba75716376b9b7a9b4a9)) = box5125_13_gram32_run0 := by decide +kernel

private def box5125_13_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram32_run0.bind (run row5125Orientation.signs 8 0x403143214270213043724072324140314295437174a9))).map Grid.toRows)
private def box5125_13_gram32_run8 : Option (Grid 12) := box5125_13_gram32_run8Rows.map Grid.ofRows
private theorem box5125_13_gram32_run8_eq : (box5125_13_gram32_run0.bind (run row5125Orientation.signs 8 0x403143214270213043724072324140314295437174a9)) = box5125_13_gram32_run8 := by decide +kernel

private def box5125_13_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_13_gram32_run8.bind (run row5125Orientation.signs 3 0x403143214270))).map Grid.toRows)
private def box5125_13_gram32_run16 : Option (Grid 12) := box5125_13_gram32_run16Rows.map Grid.ofRows
private theorem box5125_13_gram32_run16_eq : (box5125_13_gram32_run8.bind (run row5125Orientation.signs 3 0x403143214270)) = box5125_13_gram32_run16 := by decide +kernel

private theorem box5125_13_gram32_run : box5125_13_gram8_right.bind (run row5125Orientation.signs 19 0x403143214270213043724072324140314295437174a954a9a4b854b7ba75716376b9b7a9b4a9) = box5125_13_gram32_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x403143214270213043724072324140314295437174a954a9a4b854b7ba75716376b9b7a9b4a9 box5125_13_gram32_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x403143214270213043724072324140314295437174a9 box5125_13_gram32_run8_eq (box5125_13_gram32_run16_eq))

def box5125_13_gram32 : Tree 12 := .close 19 0x403143214270213043724072324140314295437174a954a9a4b854b7ba75716376b9b7a9b4a9
private theorem box5125_13_gram32_checked : box5125_13_gram32.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_13_gram32_run (by decide +kernel)

def box5125_13_gram8 : Tree 12 := .split 15 0x421021303210603232612130321032612130321021303210326121303210 10 11 (94216566905445) box5125_13_gram9 box5125_13_gram32
private theorem box5125_13_gram8_checked : box5125_13_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_13_gram8_run box5125_13_gram8_left_eq box5125_13_gram8_right_eq box5125_13_gram9_checked box5125_13_gram32_checked

def box5125_13_gram0 : Tree 12 := .split 17 0x714332614031213032104371326121303210326121702130a1745163714343713261 6 9 (-118321138968951) box5125_13_gram1 box5125_13_gram8
private theorem box5125_13_gram0_checked : box5125_13_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_13_start = true :=
  Tree.checkToFrom_split_eq box5125_13_gram0_run box5125_13_gram0_left_eq box5125_13_gram0_right_eq box5125_13_gram1_checked box5125_13_gram8_checked

def box5125_13 : CoherenceTree 12 := .box box5125_13_gram0

theorem box5125_13_checked : box5125_13.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5125_13_gram0)
    box5125_13_start_eq box5125_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
