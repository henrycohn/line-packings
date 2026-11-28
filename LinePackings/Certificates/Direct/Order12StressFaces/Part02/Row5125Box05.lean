module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box5125_5_start : Option (Grid 12) := box5125_5_startRows.map Grid.ofRows
private theorem box5125_5_start_eq : (some (angleStart row5125Pattern row5125Cuts (205635062673177, 206004498580110))) = box5125_5_start := by decide +kernel

private def box5125_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_start.bind (run row5125Orientation.signs 8 0x517343713261403171434371217021303210a17451637143))).map Grid.toRows)
private def box5125_5_gram0_run0 : Option (Grid 12) := box5125_5_gram0_run0Rows.map Grid.ofRows
private theorem box5125_5_gram0_run0_eq : (box5125_5_start.bind (run row5125Orientation.signs 8 0x517343713261403171434371217021303210a17451637143)) = box5125_5_gram0_run0 := by decide +kernel

private def box5125_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram0_run0.bind (run row5125Orientation.signs 4 0x5173437132614031))).map Grid.toRows)
private def box5125_5_gram0_run8 : Option (Grid 12) := box5125_5_gram0_run8Rows.map Grid.ofRows
private theorem box5125_5_gram0_run8_eq : (box5125_5_gram0_run0.bind (run row5125Orientation.signs 4 0x5173437132614031)) = box5125_5_gram0_run8 := by decide +kernel

private theorem box5125_5_gram0_run : box5125_5_start.bind (run row5125Orientation.signs 12 0x517343713261403171434371217021303210a17451637143) = box5125_5_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x517343713261403171434371217021303210a17451637143 box5125_5_gram0_run0_eq (box5125_5_gram0_run8_eq)

private def box5125_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram0_run8 0 0 6 9 (-112494026408898) false).map Grid.toRows)
private def box5125_5_gram0_left : Option (Grid 12) := box5125_5_gram0_leftRows.map Grid.ofRows
private theorem box5125_5_gram0_left_eq : splitChild? row5125Orientation.signs box5125_5_gram0_run8 0 0 6 9 (-112494026408898) false = box5125_5_gram0_left := by decide +kernel

private def box5125_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram0_run8 0 0 6 9 (-112494026408898) true).map Grid.toRows)
private def box5125_5_gram0_right : Option (Grid 12) := box5125_5_gram0_rightRows.map Grid.ofRows
private theorem box5125_5_gram0_right_eq : splitChild? row5125Orientation.signs box5125_5_gram0_run8 0 0 6 9 (-112494026408898) true = box5125_5_gram0_right := by decide +kernel

private def box5125_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram0_left.bind (run row5125Orientation.signs 8 0x213042103210213032103261213032612130321064a9a695326121303210))).map Grid.toRows)
private def box5125_5_gram1_run0 : Option (Grid 12) := box5125_5_gram1_run0Rows.map Grid.ofRows
private theorem box5125_5_gram1_run0_eq : (box5125_5_gram0_left.bind (run row5125Orientation.signs 8 0x213042103210213032103261213032612130321064a9a695326121303210)) = box5125_5_gram1_run0 := by decide +kernel

private def box5125_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram1_run0.bind (run row5125Orientation.signs 7 0x2130421032102130321032612130))).map Grid.toRows)
private def box5125_5_gram1_run8 : Option (Grid 12) := box5125_5_gram1_run8Rows.map Grid.ofRows
private theorem box5125_5_gram1_run8_eq : (box5125_5_gram1_run0.bind (run row5125Orientation.signs 7 0x2130421032102130321032612130)) = box5125_5_gram1_run8 := by decide +kernel

private theorem box5125_5_gram1_run : box5125_5_gram0_left.bind (run row5125Orientation.signs 15 0x213042103210213032103261213032612130321064a9a695326121303210) = box5125_5_gram1_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x213042103210213032103261213032612130321064a9a695326121303210 box5125_5_gram1_run0_eq (box5125_5_gram1_run8_eq)

private def box5125_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram1_run8 0 0 10 11 (95321223159475) false).map Grid.toRows)
private def box5125_5_gram1_left : Option (Grid 12) := box5125_5_gram1_leftRows.map Grid.ofRows
private theorem box5125_5_gram1_left_eq : splitChild? row5125Orientation.signs box5125_5_gram1_run8 0 0 10 11 (95321223159475) false = box5125_5_gram1_left := by decide +kernel

private def box5125_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram1_run8 0 0 10 11 (95321223159475) true).map Grid.toRows)
private def box5125_5_gram1_right : Option (Grid 12) := box5125_5_gram1_rightRows.map Grid.ofRows
private theorem box5125_5_gram1_right_eq : splitChild? row5125Orientation.signs box5125_5_gram1_run8 0 0 10 11 (95321223159475) true = box5125_5_gram1_right := by decide +kernel

private def box5125_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5))).map Grid.toRows)
private def box5125_5_gram2_run0 : Option (Grid 12) := box5125_5_gram2_run0Rows.map Grid.ofRows
private theorem box5125_5_gram2_run0_eq : (box5125_5_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5)) = box5125_5_gram2_run0 := by decide +kernel

private theorem box5125_5_gram2_run : box5125_5_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5) = box5125_5_gram2_run0 :=
  box5125_5_gram2_run0_eq

private def box5125_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram2_run0 0 0 6 9 (-159249262494504) false).map Grid.toRows)
private def box5125_5_gram2_left : Option (Grid 12) := box5125_5_gram2_leftRows.map Grid.ofRows
private theorem box5125_5_gram2_left_eq : splitChild? row5125Orientation.signs box5125_5_gram2_run0 0 0 6 9 (-159249262494504) false = box5125_5_gram2_left := by decide +kernel

private def box5125_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram2_run0 0 0 6 9 (-159249262494504) true).map Grid.toRows)
private def box5125_5_gram2_right : Option (Grid 12) := box5125_5_gram2_rightRows.map Grid.ofRows
private theorem box5125_5_gram2_right_eq : splitChild? row5125Orientation.signs box5125_5_gram2_run0 0 0 6 9 (-159249262494504) true = box5125_5_gram2_right := by decide +kernel

private def box5125_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9))).map Grid.toRows)
private def box5125_5_gram3_run0 : Option (Grid 12) := box5125_5_gram3_run0Rows.map Grid.ofRows
private theorem box5125_5_gram3_run0_eq : (box5125_5_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9)) = box5125_5_gram3_run0 := by decide +kernel

private theorem box5125_5_gram3_run : box5125_5_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9) = box5125_5_gram3_run0 :=
  box5125_5_gram3_run0_eq

def box5125_5_gram3 : Tree 12 := .close 2 0x976576b9
private theorem box5125_5_gram3_checked : box5125_5_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_5_gram3_run (by decide +kernel)

private def box5125_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9))).map Grid.toRows)
private def box5125_5_gram4_run0 : Option (Grid 12) := box5125_5_gram4_run0Rows.map Grid.ofRows
private theorem box5125_5_gram4_run0_eq : (box5125_5_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9)) = box5125_5_gram4_run0 := by decide +kernel

private theorem box5125_5_gram4_run : box5125_5_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9) = box5125_5_gram4_run0 :=
  box5125_5_gram4_run0_eq

private def box5125_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram4_run0 0 0 10 11 (57152388698580) false).map Grid.toRows)
private def box5125_5_gram4_left : Option (Grid 12) := box5125_5_gram4_leftRows.map Grid.ofRows
private theorem box5125_5_gram4_left_eq : splitChild? row5125Orientation.signs box5125_5_gram4_run0 0 0 10 11 (57152388698580) false = box5125_5_gram4_left := by decide +kernel

private def box5125_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram4_run0 0 0 10 11 (57152388698580) true).map Grid.toRows)
private def box5125_5_gram4_right : Option (Grid 12) := box5125_5_gram4_rightRows.map Grid.ofRows
private theorem box5125_5_gram4_right_eq : splitChild? row5125Orientation.signs box5125_5_gram4_run0 0 0 10 11 (57152388698580) true = box5125_5_gram4_right := by decide +kernel

private def box5125_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box5125_5_gram5_run0 : Option (Grid 12) := box5125_5_gram5_run0Rows.map Grid.ofRows
private theorem box5125_5_gram5_run0_eq : (box5125_5_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9)) = box5125_5_gram5_run0 := by decide +kernel

private theorem box5125_5_gram5_run : box5125_5_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9) = box5125_5_gram5_run0 :=
  box5125_5_gram5_run0_eq

def box5125_5_gram5 : Tree 12 := .close 1 0xa6b9
private theorem box5125_5_gram5_checked : box5125_5_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_5_gram5_run (by decide +kernel)

private def box5125_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram4_right.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296a4869376a27676a592a5b265a265657396ba86baa6b976b964b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_5_gram6_run0 : Option (Grid 12) := box5125_5_gram6_run0Rows.map Grid.ofRows
private theorem box5125_5_gram6_run0_eq : (box5125_5_gram4_right.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296a4869376a27676a592a5b265a265657396ba86baa6b976b964b9b7a9b5a9b4a9)) = box5125_5_gram6_run0 := by decide +kernel

private def box5125_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram6_run0.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296a4869376a27676a592a5b265a2656573))).map Grid.toRows)
private def box5125_5_gram6_run8 : Option (Grid 12) := box5125_5_gram6_run8Rows.map Grid.ofRows
private theorem box5125_5_gram6_run8_eq : (box5125_5_gram6_run0.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296a4869376a27676a592a5b265a2656573)) = box5125_5_gram6_run8 := by decide +kernel

private def box5125_5_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram6_run8.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296))).map Grid.toRows)
private def box5125_5_gram6_run16 : Option (Grid 12) := box5125_5_gram6_run16Rows.map Grid.ofRows
private theorem box5125_5_gram6_run16_eq : (box5125_5_gram6_run8.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296)) = box5125_5_gram6_run16 := by decide +kernel

private def box5125_5_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram6_run16.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9))).map Grid.toRows)
private def box5125_5_gram6_run24 : Option (Grid 12) := box5125_5_gram6_run24Rows.map Grid.ofRows
private theorem box5125_5_gram6_run24_eq : (box5125_5_gram6_run16.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9)) = box5125_5_gram6_run24 := by decide +kernel

private theorem box5125_5_gram6_run : box5125_5_gram4_right.bind (run row5125Orientation.signs 32 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296a4869376a27676a592a5b265a265657396ba86baa6b976b964b9b7a9b5a9b4a9) = box5125_5_gram6_run24 :=
  run_from_eq row5125Orientation.signs 8 24 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296a4869376a27676a592a5b265a265657396ba86baa6b976b964b9b7a9b5a9b4a9 box5125_5_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 16 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296a4869376a27676a592a5b265a2656573 box5125_5_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 8 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296 box5125_5_gram6_run16_eq (box5125_5_gram6_run24_eq)))

def box5125_5_gram6 : Tree 12 := .close 32 0x4021427042302130432042ba43b9b4a9a4b893a7b4a6ba96b396a39642963296a4869376a27676a592a5b265a265657396ba86baa6b976b964b9b7a9b5a9b4a9
private theorem box5125_5_gram6_checked : box5125_5_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_5_gram6_run (by decide +kernel)

def box5125_5_gram4 : Tree 12 := .split 2 0xa69776b9 10 11 (57152388698580) box5125_5_gram5 box5125_5_gram6
private theorem box5125_5_gram4_checked : box5125_5_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_5_gram4_run box5125_5_gram4_left_eq box5125_5_gram4_right_eq box5125_5_gram5_checked box5125_5_gram6_checked

def box5125_5_gram2 : Tree 12 := .split 2 0xa4b9b7a5 6 9 (-159249262494504) box5125_5_gram3 box5125_5_gram4
private theorem box5125_5_gram2_checked : box5125_5_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_5_gram2_run box5125_5_gram2_left_eq box5125_5_gram2_right_eq box5125_5_gram3_checked box5125_5_gram4_checked

private def box5125_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_5_gram7_run0 : Option (Grid 12) := box5125_5_gram7_run0Rows.map Grid.ofRows
private theorem box5125_5_gram7_run0_eq : (box5125_5_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9)) = box5125_5_gram7_run0 := by decide +kernel

private def box5125_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram7_run0.bind (run row5125Orientation.signs 5 0x10434372407232414031))).map Grid.toRows)
private def box5125_5_gram7_run8 : Option (Grid 12) := box5125_5_gram7_run8Rows.map Grid.ofRows
private theorem box5125_5_gram7_run8_eq : (box5125_5_gram7_run0.bind (run row5125Orientation.signs 5 0x10434372407232414031)) = box5125_5_gram7_run8 := by decide +kernel

private theorem box5125_5_gram7_run : box5125_5_gram1_right.bind (run row5125Orientation.signs 13 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9) = box5125_5_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9 box5125_5_gram7_run0_eq (box5125_5_gram7_run8_eq)

def box5125_5_gram7 : Tree 12 := .close 13 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9
private theorem box5125_5_gram7_checked : box5125_5_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_5_gram7_run (by decide +kernel)

def box5125_5_gram1 : Tree 12 := .split 15 0x213042103210213032103261213032612130321064a9a695326121303210 10 11 (95321223159475) box5125_5_gram2 box5125_5_gram7
private theorem box5125_5_gram1_checked : box5125_5_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_5_gram1_run box5125_5_gram1_left_eq box5125_5_gram1_right_eq box5125_5_gram2_checked box5125_5_gram7_checked

private def box5125_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram0_right.bind (run row5125Orientation.signs 8 0x42102130321032617621213032106032326121303210326121303210))).map Grid.toRows)
private def box5125_5_gram8_run0 : Option (Grid 12) := box5125_5_gram8_run0Rows.map Grid.ofRows
private theorem box5125_5_gram8_run0_eq : (box5125_5_gram0_right.bind (run row5125Orientation.signs 8 0x42102130321032617621213032106032326121303210326121303210)) = box5125_5_gram8_run0 := by decide +kernel

private def box5125_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram8_run0.bind (run row5125Orientation.signs 6 0x421021303210326176212130))).map Grid.toRows)
private def box5125_5_gram8_run8 : Option (Grid 12) := box5125_5_gram8_run8Rows.map Grid.ofRows
private theorem box5125_5_gram8_run8_eq : (box5125_5_gram8_run0.bind (run row5125Orientation.signs 6 0x421021303210326176212130)) = box5125_5_gram8_run8 := by decide +kernel

private theorem box5125_5_gram8_run : box5125_5_gram0_right.bind (run row5125Orientation.signs 14 0x42102130321032617621213032106032326121303210326121303210) = box5125_5_gram8_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x42102130321032617621213032106032326121303210326121303210 box5125_5_gram8_run0_eq (box5125_5_gram8_run8_eq)

private def box5125_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram8_run8 0 0 10 11 (95321223159475) false).map Grid.toRows)
private def box5125_5_gram8_left : Option (Grid 12) := box5125_5_gram8_leftRows.map Grid.ofRows
private theorem box5125_5_gram8_left_eq : splitChild? row5125Orientation.signs box5125_5_gram8_run8 0 0 10 11 (95321223159475) false = box5125_5_gram8_left := by decide +kernel

private def box5125_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram8_run8 0 0 10 11 (95321223159475) true).map Grid.toRows)
private def box5125_5_gram8_right : Option (Grid 12) := box5125_5_gram8_rightRows.map Grid.ofRows
private theorem box5125_5_gram8_right_eq : splitChild? row5125Orientation.signs box5125_5_gram8_run8 0 0 10 11 (95321223159475) true = box5125_5_gram8_right := by decide +kernel

private def box5125_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_5_gram9_run0 : Option (Grid 12) := box5125_5_gram9_run0Rows.map Grid.ofRows
private theorem box5125_5_gram9_run0_eq : (box5125_5_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_5_gram9_run0 := by decide +kernel

private theorem box5125_5_gram9_run : box5125_5_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_5_gram9_run0 :=
  box5125_5_gram9_run0_eq

private def box5125_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram9_run0 0 0 6 9 (-65738790323292) false).map Grid.toRows)
private def box5125_5_gram9_left : Option (Grid 12) := box5125_5_gram9_leftRows.map Grid.ofRows
private theorem box5125_5_gram9_left_eq : splitChild? row5125Orientation.signs box5125_5_gram9_run0 0 0 6 9 (-65738790323292) false = box5125_5_gram9_left := by decide +kernel

private def box5125_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram9_run0 0 0 6 9 (-65738790323292) true).map Grid.toRows)
private def box5125_5_gram9_right : Option (Grid 12) := box5125_5_gram9_rightRows.map Grid.ofRows
private theorem box5125_5_gram9_right_eq : splitChild? row5125Orientation.signs box5125_5_gram9_run0 0 0 6 9 (-65738790323292) true = box5125_5_gram9_right := by decide +kernel

private def box5125_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695))).map Grid.toRows)
private def box5125_5_gram10_run0 : Option (Grid 12) := box5125_5_gram10_run0Rows.map Grid.ofRows
private theorem box5125_5_gram10_run0_eq : (box5125_5_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695)) = box5125_5_gram10_run0 := by decide +kernel

private theorem box5125_5_gram10_run : box5125_5_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695) = box5125_5_gram10_run0 :=
  box5125_5_gram10_run0_eq

private def box5125_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram10_run0 0 0 10 11 (57152388698580) false).map Grid.toRows)
private def box5125_5_gram10_left : Option (Grid 12) := box5125_5_gram10_leftRows.map Grid.ofRows
private theorem box5125_5_gram10_left_eq : splitChild? row5125Orientation.signs box5125_5_gram10_run0 0 0 10 11 (57152388698580) false = box5125_5_gram10_left := by decide +kernel

private def box5125_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram10_run0 0 0 10 11 (57152388698580) true).map Grid.toRows)
private def box5125_5_gram10_right : Option (Grid 12) := box5125_5_gram10_rightRows.map Grid.ofRows
private theorem box5125_5_gram10_right_eq : splitChild? row5125Orientation.signs box5125_5_gram10_run0 0 0 10 11 (57152388698580) true = box5125_5_gram10_right := by decide +kernel

private def box5125_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram10_left.bind (run row5125Orientation.signs 8 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b37696baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_5_gram11_run0 : Option (Grid 12) := box5125_5_gram11_run0Rows.map Grid.ofRows
private theorem box5125_5_gram11_run0_eq : (box5125_5_gram10_left.bind (run row5125Orientation.signs 8 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b37696baa6b976b9b7a9b5a9)) = box5125_5_gram11_run0 := by decide +kernel

private def box5125_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9))).map Grid.toRows)
private def box5125_5_gram11_run8 : Option (Grid 12) := box5125_5_gram11_run8Rows.map Grid.ofRows
private theorem box5125_5_gram11_run8_eq : (box5125_5_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9)) = box5125_5_gram11_run8 := by decide +kernel

private def box5125_5_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram11_run8.bind (run row5125Orientation.signs 6 0x109791b671b661b5b165b194))).map Grid.toRows)
private def box5125_5_gram11_run16 : Option (Grid 12) := box5125_5_gram11_run16Rows.map Grid.ofRows
private theorem box5125_5_gram11_run16_eq : (box5125_5_gram11_run8.bind (run row5125Orientation.signs 6 0x109791b671b661b5b165b194)) = box5125_5_gram11_run16 := by decide +kernel

private theorem box5125_5_gram11_run : box5125_5_gram10_left.bind (run row5125Orientation.signs 22 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b37696baa6b976b9b7a9b5a9) = box5125_5_gram11_run16 :=
  run_from_eq row5125Orientation.signs 8 14 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b37696baa6b976b9b7a9b5a9 box5125_5_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 6 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9 box5125_5_gram11_run8_eq (box5125_5_gram11_run16_eq))

def box5125_5_gram11 : Tree 12 := .close 22 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b37696baa6b976b9b7a9b5a9
private theorem box5125_5_gram11_checked : box5125_5_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_5_gram11_run (by decide +kernel)

private def box5125_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b396b17393b7b39693b7b365b39693b7b39665a9a4b893b785baa6b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_5_gram12_run0 : Option (Grid 12) := box5125_5_gram12_run0Rows.map Grid.ofRows
private theorem box5125_5_gram12_run0_eq : (box5125_5_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b396b17393b7b39693b7b365b39693b7b39665a9a4b893b785baa6b9b7a9b5a9b4a9)) = box5125_5_gram12_run0 := by decide +kernel

private def box5125_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram12_run0.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b396b17393b7b39693b7b365b39693b7b396))).map Grid.toRows)
private def box5125_5_gram12_run8 : Option (Grid 12) := box5125_5_gram12_run8Rows.map Grid.ofRows
private theorem box5125_5_gram12_run8_eq : (box5125_5_gram12_run0.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b396b17393b7b39693b7b365b39693b7b396)) = box5125_5_gram12_run8 := by decide +kernel

private def box5125_5_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram12_run8.bind (run row5125Orientation.signs 6 0x93b7b39693b7b39693b7b396))).map Grid.toRows)
private def box5125_5_gram12_run16 : Option (Grid 12) := box5125_5_gram12_run16Rows.map Grid.ofRows
private theorem box5125_5_gram12_run16_eq : (box5125_5_gram12_run8.bind (run row5125Orientation.signs 6 0x93b7b39693b7b39693b7b396)) = box5125_5_gram12_run16 := by decide +kernel

private theorem box5125_5_gram12_run : box5125_5_gram10_right.bind (run row5125Orientation.signs 22 0x93b7b39693b7b39693b7b396b17393b7b39693b7b365b39693b7b39665a9a4b893b785baa6b9b7a9b5a9b4a9) = box5125_5_gram12_run16 :=
  run_from_eq row5125Orientation.signs 8 14 0x93b7b39693b7b39693b7b396b17393b7b39693b7b365b39693b7b39665a9a4b893b785baa6b9b7a9b5a9b4a9 box5125_5_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 6 0x93b7b39693b7b39693b7b396b17393b7b39693b7b365b39693b7b396 box5125_5_gram12_run8_eq (box5125_5_gram12_run16_eq))

private def box5125_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram12_run16 0 0 6 9 (-89116408366095) false).map Grid.toRows)
private def box5125_5_gram12_left : Option (Grid 12) := box5125_5_gram12_leftRows.map Grid.ofRows
private theorem box5125_5_gram12_left_eq : splitChild? row5125Orientation.signs box5125_5_gram12_run16 0 0 6 9 (-89116408366095) false = box5125_5_gram12_left := by decide +kernel

private def box5125_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram12_run16 0 0 6 9 (-89116408366095) true).map Grid.toRows)
private def box5125_5_gram12_right : Option (Grid 12) := box5125_5_gram12_rightRows.map Grid.ofRows
private theorem box5125_5_gram12_right_eq : splitChild? row5125Orientation.signs box5125_5_gram12_run16 0 0 6 9 (-89116408366095) true = box5125_5_gram12_right := by decide +kernel

private def box5125_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram12_left.bind (run row5125Orientation.signs 8 0x21b661b5b19491845173b2537132324143b965a993a798a691a6b396a396429686b592a5a265816586baa6b964b965a993b7b396a695))).map Grid.toRows)
private def box5125_5_gram13_run0 : Option (Grid 12) := box5125_5_gram13_run0Rows.map Grid.ofRows
private theorem box5125_5_gram13_run0_eq : (box5125_5_gram12_left.bind (run row5125Orientation.signs 8 0x21b661b5b19491845173b2537132324143b965a993a798a691a6b396a396429686b592a5a265816586baa6b964b965a993b7b396a695)) = box5125_5_gram13_run0 := by decide +kernel

private def box5125_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram13_run0.bind (run row5125Orientation.signs 8 0x21b661b5b19491845173b2537132324143b965a993a798a691a6b396a396429686b592a5a265))).map Grid.toRows)
private def box5125_5_gram13_run8 : Option (Grid 12) := box5125_5_gram13_run8Rows.map Grid.ofRows
private theorem box5125_5_gram13_run8_eq : (box5125_5_gram13_run0.bind (run row5125Orientation.signs 8 0x21b661b5b19491845173b2537132324143b965a993a798a691a6b396a396429686b592a5a265)) = box5125_5_gram13_run8 := by decide +kernel

private def box5125_5_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram13_run8.bind (run row5125Orientation.signs 8 0x21b661b5b19491845173b2537132324143b965a993a7))).map Grid.toRows)
private def box5125_5_gram13_run16 : Option (Grid 12) := box5125_5_gram13_run16Rows.map Grid.ofRows
private theorem box5125_5_gram13_run16_eq : (box5125_5_gram13_run8.bind (run row5125Orientation.signs 8 0x21b661b5b19491845173b2537132324143b965a993a7)) = box5125_5_gram13_run16 := by decide +kernel

private def box5125_5_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram13_run16.bind (run row5125Orientation.signs 3 0x21b661b5b194))).map Grid.toRows)
private def box5125_5_gram13_run24 : Option (Grid 12) := box5125_5_gram13_run24Rows.map Grid.ofRows
private theorem box5125_5_gram13_run24_eq : (box5125_5_gram13_run16.bind (run row5125Orientation.signs 3 0x21b661b5b194)) = box5125_5_gram13_run24 := by decide +kernel

private theorem box5125_5_gram13_run : box5125_5_gram12_left.bind (run row5125Orientation.signs 27 0x21b661b5b19491845173b2537132324143b965a993a798a691a6b396a396429686b592a5a265816586baa6b964b965a993b7b396a695) = box5125_5_gram13_run24 :=
  run_from_eq row5125Orientation.signs 8 19 0x21b661b5b19491845173b2537132324143b965a993a798a691a6b396a396429686b592a5a265816586baa6b964b965a993b7b396a695 box5125_5_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 11 0x21b661b5b19491845173b2537132324143b965a993a798a691a6b396a396429686b592a5a265 box5125_5_gram13_run8_eq (run_from_eq row5125Orientation.signs 8 3 0x21b661b5b19491845173b2537132324143b965a993a7 box5125_5_gram13_run16_eq (box5125_5_gram13_run24_eq)))

def box5125_5_gram13 : Tree 12 := .close 27 0x21b661b5b19491845173b2537132324143b965a993a798a691a6b396a396429686b592a5a265816586baa6b964b965a993b7b396a695
private theorem box5125_5_gram13_checked : box5125_5_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_5_gram13_run (by decide +kernel)

private def box5125_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram12_right.bind (run row5125Orientation.signs 8 0xb39693a7a396a196a2b5b063906393a7b396a39664b993a7a396))).map Grid.toRows)
private def box5125_5_gram14_run0 : Option (Grid 12) := box5125_5_gram14_run0Rows.map Grid.ofRows
private theorem box5125_5_gram14_run0_eq : (box5125_5_gram12_right.bind (run row5125Orientation.signs 8 0xb39693a7a396a196a2b5b063906393a7b396a39664b993a7a396)) = box5125_5_gram14_run0 := by decide +kernel

private def box5125_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram14_run0.bind (run row5125Orientation.signs 5 0xb39693a7a396a196a2b5))).map Grid.toRows)
private def box5125_5_gram14_run8 : Option (Grid 12) := box5125_5_gram14_run8Rows.map Grid.ofRows
private theorem box5125_5_gram14_run8_eq : (box5125_5_gram14_run0.bind (run row5125Orientation.signs 5 0xb39693a7a396a196a2b5)) = box5125_5_gram14_run8 := by decide +kernel

private theorem box5125_5_gram14_run : box5125_5_gram12_right.bind (run row5125Orientation.signs 13 0xb39693a7a396a196a2b5b063906393a7b396a39664b993a7a396) = box5125_5_gram14_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0xb39693a7a396a196a2b5b063906393a7b396a39664b993a7a396 box5125_5_gram14_run0_eq (box5125_5_gram14_run8_eq)

private def box5125_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram14_run8 0 0 10 11 (76236805929027) false).map Grid.toRows)
private def box5125_5_gram14_left : Option (Grid 12) := box5125_5_gram14_leftRows.map Grid.ofRows
private theorem box5125_5_gram14_left_eq : splitChild? row5125Orientation.signs box5125_5_gram14_run8 0 0 10 11 (76236805929027) false = box5125_5_gram14_left := by decide +kernel

private def box5125_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram14_run8 0 0 10 11 (76236805929027) true).map Grid.toRows)
private def box5125_5_gram14_right : Option (Grid 12) := box5125_5_gram14_rightRows.map Grid.ofRows
private theorem box5125_5_gram14_right_eq : splitChild? row5125Orientation.signs box5125_5_gram14_run8 0 0 10 11 (76236805929027) true = box5125_5_gram14_right := by decide +kernel

private def box5125_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram14_left.bind (run row5125Orientation.signs 8 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396429692a5b265a265a16464739063b25365baa6b976b974b9b7a9b5a993a7a3b5))).map Grid.toRows)
private def box5125_5_gram15_run0 : Option (Grid 12) := box5125_5_gram15_run0Rows.map Grid.ofRows
private theorem box5125_5_gram15_run0_eq : (box5125_5_gram14_left.bind (run row5125Orientation.signs 8 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396429692a5b265a265a16464739063b25365baa6b976b974b9b7a9b5a993a7a3b5)) = box5125_5_gram15_run0 := by decide +kernel

private def box5125_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram15_run0.bind (run row5125Orientation.signs 8 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396429692a5b265a265a16464739063b253))).map Grid.toRows)
private def box5125_5_gram15_run8 : Option (Grid 12) := box5125_5_gram15_run8Rows.map Grid.ofRows
private theorem box5125_5_gram15_run8_eq : (box5125_5_gram15_run0.bind (run row5125Orientation.signs 8 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396429692a5b265a265a16464739063b253)) = box5125_5_gram15_run8 := by decide +kernel

private def box5125_5_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram15_run8.bind (run row5125Orientation.signs 8 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396))).map Grid.toRows)
private def box5125_5_gram15_run16 : Option (Grid 12) := box5125_5_gram15_run16Rows.map Grid.ofRows
private theorem box5125_5_gram15_run16_eq : (box5125_5_gram15_run8.bind (run row5125Orientation.signs 8 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396)) = box5125_5_gram15_run16 := by decide +kernel

private def box5125_5_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram15_run16.bind (run row5125Orientation.signs 8 0xa0646473a043a461a0314031432142ba74b943b9))).map Grid.toRows)
private def box5125_5_gram15_run24 : Option (Grid 12) := box5125_5_gram15_run24Rows.map Grid.ofRows
private theorem box5125_5_gram15_run24_eq : (box5125_5_gram15_run16.bind (run row5125Orientation.signs 8 0xa0646473a043a461a0314031432142ba74b943b9)) = box5125_5_gram15_run24 := by decide +kernel

private def box5125_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram15_run24.bind (run row5125Orientation.signs 2 0xa0646473))).map Grid.toRows)
private def box5125_5_gram15_run32 : Option (Grid 12) := box5125_5_gram15_run32Rows.map Grid.ofRows
private theorem box5125_5_gram15_run32_eq : (box5125_5_gram15_run24.bind (run row5125Orientation.signs 2 0xa0646473)) = box5125_5_gram15_run32 := by decide +kernel

private theorem box5125_5_gram15_run : box5125_5_gram14_left.bind (run row5125Orientation.signs 34 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396429692a5b265a265a16464739063b25365baa6b976b974b9b7a9b5a993a7a3b5) = box5125_5_gram15_run32 :=
  run_from_eq row5125Orientation.signs 8 26 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396429692a5b265a265a16464739063b25365baa6b976b974b9b7a9b5a993a7a3b5 box5125_5_gram15_run0_eq (run_from_eq row5125Orientation.signs 8 18 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396429692a5b265a265a16464739063b253 box5125_5_gram15_run8_eq (run_from_eq row5125Orientation.signs 8 10 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396 box5125_5_gram15_run16_eq (run_from_eq row5125Orientation.signs 8 2 0xa0646473a043a461a0314031432142ba74b943b9 box5125_5_gram15_run24_eq (box5125_5_gram15_run32_eq))))

def box5125_5_gram15 : Tree 12 := .close 34 0xa0646473a043a461a0314031432142ba74b943b9b4a964a9a4b893a7a097b487b396a396429692a5b265a265a16464739063b25365baa6b976b974b9b7a9b5a993a7a3b5
private theorem box5125_5_gram15_checked : box5125_5_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_5_gram15_run (by decide +kernel)

private def box5125_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram14_right.bind (run row5125Orientation.signs 8 0x431043b9b4a9a4b840b7b076b0949074403176b974b943b9b7a9b4a9a4b8))).map Grid.toRows)
private def box5125_5_gram16_run0 : Option (Grid 12) := box5125_5_gram16_run0Rows.map Grid.ofRows
private theorem box5125_5_gram16_run0_eq : (box5125_5_gram14_right.bind (run row5125Orientation.signs 8 0x431043b9b4a9a4b840b7b076b0949074403176b974b943b9b7a9b4a9a4b8)) = box5125_5_gram16_run0 := by decide +kernel

private def box5125_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram16_run0.bind (run row5125Orientation.signs 7 0x431043b9b4a9a4b840b7b076b094))).map Grid.toRows)
private def box5125_5_gram16_run8 : Option (Grid 12) := box5125_5_gram16_run8Rows.map Grid.ofRows
private theorem box5125_5_gram16_run8_eq : (box5125_5_gram16_run0.bind (run row5125Orientation.signs 7 0x431043b9b4a9a4b840b7b076b094)) = box5125_5_gram16_run8 := by decide +kernel

private theorem box5125_5_gram16_run : box5125_5_gram14_right.bind (run row5125Orientation.signs 15 0x431043b9b4a9a4b840b7b076b0949074403176b974b943b9b7a9b4a9a4b8) = box5125_5_gram16_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x431043b9b4a9a4b840b7b076b0949074403176b974b943b9b7a9b4a9a4b8 box5125_5_gram16_run0_eq (box5125_5_gram16_run8_eq)

def box5125_5_gram16 : Tree 12 := .close 15 0x431043b9b4a9a4b840b7b076b0949074403176b974b943b9b7a9b4a9a4b8
private theorem box5125_5_gram16_checked : box5125_5_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_5_gram16_run (by decide +kernel)

def box5125_5_gram14 : Tree 12 := .split 13 0xb39693a7a396a196a2b5b063906393a7b396a39664b993a7a396 10 11 (76236805929027) box5125_5_gram15 box5125_5_gram16
private theorem box5125_5_gram14_checked : box5125_5_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box5125_5_gram14_run box5125_5_gram14_left_eq box5125_5_gram14_right_eq box5125_5_gram15_checked box5125_5_gram16_checked

def box5125_5_gram12 : Tree 12 := .split 22 0x93b7b39693b7b39693b7b396b17393b7b39693b7b365b39693b7b39665a9a4b893b785baa6b9b7a9b5a9b4a9 6 9 (-89116408366095) box5125_5_gram13 box5125_5_gram14
private theorem box5125_5_gram12_checked : box5125_5_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_5_gram12_run box5125_5_gram12_left_eq box5125_5_gram12_right_eq box5125_5_gram13_checked box5125_5_gram14_checked

def box5125_5_gram10 : Tree 12 := .split 2 0xa697a695 10 11 (57152388698580) box5125_5_gram11 box5125_5_gram12
private theorem box5125_5_gram10_checked : box5125_5_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_5_gram10_run box5125_5_gram10_left_eq box5125_5_gram10_right_eq box5125_5_gram11_checked box5125_5_gram12_checked

private def box5125_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram9_right.bind (run row5125Orientation.signs 1 0xa697))).map Grid.toRows)
private def box5125_5_gram17_run0 : Option (Grid 12) := box5125_5_gram17_run0Rows.map Grid.ofRows
private theorem box5125_5_gram17_run0_eq : (box5125_5_gram9_right.bind (run row5125Orientation.signs 1 0xa697)) = box5125_5_gram17_run0 := by decide +kernel

private theorem box5125_5_gram17_run : box5125_5_gram9_right.bind (run row5125Orientation.signs 1 0xa697) = box5125_5_gram17_run0 :=
  box5125_5_gram17_run0_eq

private def box5125_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram17_run0 0 0 10 11 (57152388698580) false).map Grid.toRows)
private def box5125_5_gram17_left : Option (Grid 12) := box5125_5_gram17_leftRows.map Grid.ofRows
private theorem box5125_5_gram17_left_eq : splitChild? row5125Orientation.signs box5125_5_gram17_run0 0 0 10 11 (57152388698580) false = box5125_5_gram17_left := by decide +kernel

private def box5125_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram17_run0 0 0 10 11 (57152388698580) true).map Grid.toRows)
private def box5125_5_gram17_right : Option (Grid 12) := box5125_5_gram17_rightRows.map Grid.ofRows
private theorem box5125_5_gram17_right_eq : splitChild? row5125Orientation.signs box5125_5_gram17_run0 0 0 10 11 (57152388698580) true = box5125_5_gram17_right := by decide +kernel

private def box5125_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram17_left.bind (run row5125Orientation.signs 4 0x93b7b487b7a9b5a9))).map Grid.toRows)
private def box5125_5_gram18_run0 : Option (Grid 12) := box5125_5_gram18_run0Rows.map Grid.ofRows
private theorem box5125_5_gram18_run0_eq : (box5125_5_gram17_left.bind (run row5125Orientation.signs 4 0x93b7b487b7a9b5a9)) = box5125_5_gram18_run0 := by decide +kernel

private theorem box5125_5_gram18_run : box5125_5_gram17_left.bind (run row5125Orientation.signs 4 0x93b7b487b7a9b5a9) = box5125_5_gram18_run0 :=
  box5125_5_gram18_run0_eq

private def box5125_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram18_run0 0 0 6 9 (-42361172280489) false).map Grid.toRows)
private def box5125_5_gram18_left : Option (Grid 12) := box5125_5_gram18_leftRows.map Grid.ofRows
private theorem box5125_5_gram18_left_eq : splitChild? row5125Orientation.signs box5125_5_gram18_run0 0 0 6 9 (-42361172280489) false = box5125_5_gram18_left := by decide +kernel

private def box5125_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram18_run0 0 0 6 9 (-42361172280489) true).map Grid.toRows)
private def box5125_5_gram18_right : Option (Grid 12) := box5125_5_gram18_rightRows.map Grid.ofRows
private theorem box5125_5_gram18_right_eq : splitChild? row5125Orientation.signs box5125_5_gram18_run0 0 0 6 9 (-42361172280489) true = box5125_5_gram18_right := by decide +kernel

private def box5125_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram18_left.bind (run row5125Orientation.signs 8 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132b261b1a991a6b396b265b194a69365a993a791a6a396a196a6b993b7b3969163))).map Grid.toRows)
private def box5125_5_gram19_run0 : Option (Grid 12) := box5125_5_gram19_run0Rows.map Grid.ofRows
private theorem box5125_5_gram19_run0_eq : (box5125_5_gram18_left.bind (run row5125Orientation.signs 8 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132b261b1a991a6b396b265b194a69365a993a791a6a396a196a6b993b7b3969163)) = box5125_5_gram19_run0 := by decide +kernel

private def box5125_5_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram19_run0.bind (run row5125Orientation.signs 8 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132b261b1a991a6b396b265b194a69365a9))).map Grid.toRows)
private def box5125_5_gram19_run8 : Option (Grid 12) := box5125_5_gram19_run8Rows.map Grid.ofRows
private theorem box5125_5_gram19_run8_eq : (box5125_5_gram19_run0.bind (run row5125Orientation.signs 8 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132b261b1a991a6b396b265b194a69365a9)) = box5125_5_gram19_run8 := by decide +kernel

private def box5125_5_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram19_run8.bind (run row5125Orientation.signs 8 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132))).map Grid.toRows)
private def box5125_5_gram19_run16 : Option (Grid 12) := box5125_5_gram19_run16Rows.map Grid.ofRows
private theorem box5125_5_gram19_run16_eq : (box5125_5_gram19_run8.bind (run row5125Orientation.signs 8 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132)) = box5125_5_gram19_run16 := by decide +kernel

private def box5125_5_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram19_run16.bind (run row5125Orientation.signs 5 0xb162615265b1b261b251))).map Grid.toRows)
private def box5125_5_gram19_run24 : Option (Grid 12) := box5125_5_gram19_run24Rows.map Grid.ofRows
private theorem box5125_5_gram19_run24_eq : (box5125_5_gram19_run16.bind (run row5125Orientation.signs 5 0xb162615265b1b261b251)) = box5125_5_gram19_run24 := by decide +kernel

private theorem box5125_5_gram19_run : box5125_5_gram18_left.bind (run row5125Orientation.signs 29 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132b261b1a991a6b396b265b194a69365a993a791a6a396a196a6b993b7b3969163) = box5125_5_gram19_run24 :=
  run_from_eq row5125Orientation.signs 8 21 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132b261b1a991a6b396b265b194a69365a993a791a6a396a196a6b993b7b3969163 box5125_5_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 13 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132b261b1a991a6b396b265b194a69365a9 box5125_5_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 5 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132 box5125_5_gram19_run16_eq (box5125_5_gram19_run24_eq)))

def box5125_5_gram19 : Tree 12 := .close 29 0xb162615265b1b261b251213051ba51b6b1a632b5b194b253b132b261b1a991a6b396b265b194a69365a993a791a6a396a196a6b993b7b3969163
private theorem box5125_5_gram19_checked : box5125_5_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box5125_5_gram19_run (by decide +kernel)

private def box5125_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram18_right.bind (run row5125Orientation.signs 8 0x71b5b1a571a5a175b19491537153516265a951a791a6a196b17371635163a6b976b965b9a697))).map Grid.toRows)
private def box5125_5_gram20_run0 : Option (Grid 12) := box5125_5_gram20_run0Rows.map Grid.ofRows
private theorem box5125_5_gram20_run0_eq : (box5125_5_gram18_right.bind (run row5125Orientation.signs 8 0x71b5b1a571a5a175b19491537153516265a951a791a6a196b17371635163a6b976b965b9a697)) = box5125_5_gram20_run0 := by decide +kernel

private def box5125_5_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram20_run0.bind (run row5125Orientation.signs 8 0x71b5b1a571a5a175b19491537153516265a951a791a6))).map Grid.toRows)
private def box5125_5_gram20_run8 : Option (Grid 12) := box5125_5_gram20_run8Rows.map Grid.ofRows
private theorem box5125_5_gram20_run8_eq : (box5125_5_gram20_run0.bind (run row5125Orientation.signs 8 0x71b5b1a571a5a175b19491537153516265a951a791a6)) = box5125_5_gram20_run8 := by decide +kernel

private def box5125_5_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram20_run8.bind (run row5125Orientation.signs 3 0x71b5b1a571a5))).map Grid.toRows)
private def box5125_5_gram20_run16 : Option (Grid 12) := box5125_5_gram20_run16Rows.map Grid.ofRows
private theorem box5125_5_gram20_run16_eq : (box5125_5_gram20_run8.bind (run row5125Orientation.signs 3 0x71b5b1a571a5)) = box5125_5_gram20_run16 := by decide +kernel

private theorem box5125_5_gram20_run : box5125_5_gram18_right.bind (run row5125Orientation.signs 19 0x71b5b1a571a5a175b19491537153516265a951a791a6a196b17371635163a6b976b965b9a697) = box5125_5_gram20_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x71b5b1a571a5a175b19491537153516265a951a791a6a196b17371635163a6b976b965b9a697 box5125_5_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x71b5b1a571a5a175b19491537153516265a951a791a6 box5125_5_gram20_run8_eq (box5125_5_gram20_run16_eq))

def box5125_5_gram20 : Tree 12 := .close 19 0x71b5b1a571a5a175b19491537153516265a951a791a6a196b17371635163a6b976b965b9a697
private theorem box5125_5_gram20_checked : box5125_5_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_5_gram20_run (by decide +kernel)

def box5125_5_gram18 : Tree 12 := .split 4 0x93b7b487b7a9b5a9 6 9 (-42361172280489) box5125_5_gram19 box5125_5_gram20
private theorem box5125_5_gram18_checked : box5125_5_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box5125_5_gram18_run box5125_5_gram18_left_eq box5125_5_gram18_right_eq box5125_5_gram19_checked box5125_5_gram20_checked

private def box5125_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram17_right.bind (run row5125Orientation.signs 8 0x816564314031652151a7a1969875b173916351637143437165a9b37687b582b5716386ba85baa6b976b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_5_gram21_run0 : Option (Grid 12) := box5125_5_gram21_run0Rows.map Grid.ofRows
private theorem box5125_5_gram21_run0_eq : (box5125_5_gram17_right.bind (run row5125Orientation.signs 8 0x816564314031652151a7a1969875b173916351637143437165a9b37687b582b5716386ba85baa6b976b9b7a9b5a9b4a9)) = box5125_5_gram21_run0 := by decide +kernel

private def box5125_5_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram21_run0.bind (run row5125Orientation.signs 8 0x816564314031652151a7a1969875b173916351637143437165a9b37687b582b5))).map Grid.toRows)
private def box5125_5_gram21_run8 : Option (Grid 12) := box5125_5_gram21_run8Rows.map Grid.ofRows
private theorem box5125_5_gram21_run8_eq : (box5125_5_gram21_run0.bind (run row5125Orientation.signs 8 0x816564314031652151a7a1969875b173916351637143437165a9b37687b582b5)) = box5125_5_gram21_run8 := by decide +kernel

private def box5125_5_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram21_run8.bind (run row5125Orientation.signs 8 0x816564314031652151a7a1969875b173))).map Grid.toRows)
private def box5125_5_gram21_run16 : Option (Grid 12) := box5125_5_gram21_run16Rows.map Grid.ofRows
private theorem box5125_5_gram21_run16_eq : (box5125_5_gram21_run8.bind (run row5125Orientation.signs 8 0x816564314031652151a7a1969875b173)) = box5125_5_gram21_run16 := by decide +kernel

private theorem box5125_5_gram21_run : box5125_5_gram17_right.bind (run row5125Orientation.signs 24 0x816564314031652151a7a1969875b173916351637143437165a9b37687b582b5716386ba85baa6b976b9b7a9b5a9b4a9) = box5125_5_gram21_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0x816564314031652151a7a1969875b173916351637143437165a9b37687b582b5716386ba85baa6b976b9b7a9b5a9b4a9 box5125_5_gram21_run0_eq (run_from_eq row5125Orientation.signs 8 8 0x816564314031652151a7a1969875b173916351637143437165a9b37687b582b5 box5125_5_gram21_run8_eq (box5125_5_gram21_run16_eq))

private def box5125_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram21_run16 0 0 6 9 (-42361172280489) false).map Grid.toRows)
private def box5125_5_gram21_left : Option (Grid 12) := box5125_5_gram21_leftRows.map Grid.ofRows
private theorem box5125_5_gram21_left_eq : splitChild? row5125Orientation.signs box5125_5_gram21_run16 0 0 6 9 (-42361172280489) false = box5125_5_gram21_left := by decide +kernel

private def box5125_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram21_run16 0 0 6 9 (-42361172280489) true).map Grid.toRows)
private def box5125_5_gram21_right : Option (Grid 12) := box5125_5_gram21_rightRows.map Grid.ofRows
private theorem box5125_5_gram21_right_eq : splitChild? row5125Orientation.signs box5125_5_gram21_run16 0 0 6 9 (-42361172280489) true = box5125_5_gram21_right := by decide +kernel

private def box5125_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram21_left.bind (run row5125Orientation.signs 8 0x9261a196b184918481b5b18481b5b184b0636032b376b176516364b965a9a697b396762121303210))).map Grid.toRows)
private def box5125_5_gram22_run0 : Option (Grid 12) := box5125_5_gram22_run0Rows.map Grid.ofRows
private theorem box5125_5_gram22_run0_eq : (box5125_5_gram21_left.bind (run row5125Orientation.signs 8 0x9261a196b184918481b5b18481b5b184b0636032b376b176516364b965a9a697b396762121303210)) = box5125_5_gram22_run0 := by decide +kernel

private def box5125_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram22_run0.bind (run row5125Orientation.signs 8 0x9261a196b184918481b5b18481b5b184b0636032b376b176))).map Grid.toRows)
private def box5125_5_gram22_run8 : Option (Grid 12) := box5125_5_gram22_run8Rows.map Grid.ofRows
private theorem box5125_5_gram22_run8_eq : (box5125_5_gram22_run0.bind (run row5125Orientation.signs 8 0x9261a196b184918481b5b18481b5b184b0636032b376b176)) = box5125_5_gram22_run8 := by decide +kernel

private def box5125_5_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram22_run8.bind (run row5125Orientation.signs 4 0x9261a196b1849184))).map Grid.toRows)
private def box5125_5_gram22_run16 : Option (Grid 12) := box5125_5_gram22_run16Rows.map Grid.ofRows
private theorem box5125_5_gram22_run16_eq : (box5125_5_gram22_run8.bind (run row5125Orientation.signs 4 0x9261a196b1849184)) = box5125_5_gram22_run16 := by decide +kernel

private theorem box5125_5_gram22_run : box5125_5_gram21_left.bind (run row5125Orientation.signs 20 0x9261a196b184918481b5b18481b5b184b0636032b376b176516364b965a9a697b396762121303210) = box5125_5_gram22_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x9261a196b184918481b5b18481b5b184b0636032b376b176516364b965a9a697b396762121303210 box5125_5_gram22_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x9261a196b184918481b5b18481b5b184b0636032b376b176 box5125_5_gram22_run8_eq (box5125_5_gram22_run16_eq))

private def box5125_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram22_run16 0 0 10 11 (76236805929027) false).map Grid.toRows)
private def box5125_5_gram22_left : Option (Grid 12) := box5125_5_gram22_leftRows.map Grid.ofRows
private theorem box5125_5_gram22_left_eq : splitChild? row5125Orientation.signs box5125_5_gram22_run16 0 0 10 11 (76236805929027) false = box5125_5_gram22_left := by decide +kernel

private def box5125_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_5_gram22_run16 0 0 10 11 (76236805929027) true).map Grid.toRows)
private def box5125_5_gram22_right : Option (Grid 12) := box5125_5_gram22_rightRows.map Grid.ofRows
private theorem box5125_5_gram22_right_eq : splitChild? row5125Orientation.signs box5125_5_gram22_run16 0 0 10 11 (76236805929027) true = box5125_5_gram22_right := by decide +kernel

private def box5125_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram22_left.bind (run row5125Orientation.signs 8 0x6152513232414287518787b582b54295b2658271652187ba85ba51ba54b9b7a9b5a9))).map Grid.toRows)
private def box5125_5_gram23_run0 : Option (Grid 12) := box5125_5_gram23_run0Rows.map Grid.ofRows
private theorem box5125_5_gram23_run0_eq : (box5125_5_gram22_left.bind (run row5125Orientation.signs 8 0x6152513232414287518787b582b54295b2658271652187ba85ba51ba54b9b7a9b5a9)) = box5125_5_gram23_run0 := by decide +kernel

private def box5125_5_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram23_run0.bind (run row5125Orientation.signs 8 0x6152513232414287518787b582b54295b265))).map Grid.toRows)
private def box5125_5_gram23_run8 : Option (Grid 12) := box5125_5_gram23_run8Rows.map Grid.ofRows
private theorem box5125_5_gram23_run8_eq : (box5125_5_gram23_run0.bind (run row5125Orientation.signs 8 0x6152513232414287518787b582b54295b265)) = box5125_5_gram23_run8 := by decide +kernel

private def box5125_5_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram23_run8.bind (run row5125Orientation.signs 1 0x6152))).map Grid.toRows)
private def box5125_5_gram23_run16 : Option (Grid 12) := box5125_5_gram23_run16Rows.map Grid.ofRows
private theorem box5125_5_gram23_run16_eq : (box5125_5_gram23_run8.bind (run row5125Orientation.signs 1 0x6152)) = box5125_5_gram23_run16 := by decide +kernel

private theorem box5125_5_gram23_run : box5125_5_gram22_left.bind (run row5125Orientation.signs 17 0x6152513232414287518787b582b54295b2658271652187ba85ba51ba54b9b7a9b5a9) = box5125_5_gram23_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x6152513232414287518787b582b54295b2658271652187ba85ba51ba54b9b7a9b5a9 box5125_5_gram23_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x6152513232414287518787b582b54295b265 box5125_5_gram23_run8_eq (box5125_5_gram23_run16_eq))

def box5125_5_gram23 : Tree 12 := .close 17 0x6152513232414287518787b582b54295b2658271652187ba85ba51ba54b9b7a9b5a9
private theorem box5125_5_gram23_checked : box5125_5_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box5125_5_gram23_run (by decide +kernel)

private def box5125_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram22_right.bind (run row5125Orientation.signs 8 0xb51051b851b7b17681b5b185b0758165b06560745062652186ba85ba51ba76b965b974b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_5_gram24_run0 : Option (Grid 12) := box5125_5_gram24_run0Rows.map Grid.ofRows
private theorem box5125_5_gram24_run0_eq : (box5125_5_gram22_right.bind (run row5125Orientation.signs 8 0xb51051b851b7b17681b5b185b0758165b06560745062652186ba85ba51ba76b965b974b9b7a9b5a9b4a964a9a4b8)) = box5125_5_gram24_run0 := by decide +kernel

private def box5125_5_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram24_run0.bind (run row5125Orientation.signs 8 0xb51051b851b7b17681b5b185b0758165b06560745062652186ba85ba51ba))).map Grid.toRows)
private def box5125_5_gram24_run8 : Option (Grid 12) := box5125_5_gram24_run8Rows.map Grid.ofRows
private theorem box5125_5_gram24_run8_eq : (box5125_5_gram24_run0.bind (run row5125Orientation.signs 8 0xb51051b851b7b17681b5b185b0758165b06560745062652186ba85ba51ba)) = box5125_5_gram24_run8 := by decide +kernel

private def box5125_5_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram24_run8.bind (run row5125Orientation.signs 7 0xb51051b851b7b17681b5b185b075))).map Grid.toRows)
private def box5125_5_gram24_run16 : Option (Grid 12) := box5125_5_gram24_run16Rows.map Grid.ofRows
private theorem box5125_5_gram24_run16_eq : (box5125_5_gram24_run8.bind (run row5125Orientation.signs 7 0xb51051b851b7b17681b5b185b075)) = box5125_5_gram24_run16 := by decide +kernel

private theorem box5125_5_gram24_run : box5125_5_gram22_right.bind (run row5125Orientation.signs 23 0xb51051b851b7b17681b5b185b0758165b06560745062652186ba85ba51ba76b965b974b9b7a9b5a9b4a964a9a4b8) = box5125_5_gram24_run16 :=
  run_from_eq row5125Orientation.signs 8 15 0xb51051b851b7b17681b5b185b0758165b06560745062652186ba85ba51ba76b965b974b9b7a9b5a9b4a964a9a4b8 box5125_5_gram24_run0_eq (run_from_eq row5125Orientation.signs 8 7 0xb51051b851b7b17681b5b185b0758165b06560745062652186ba85ba51ba box5125_5_gram24_run8_eq (box5125_5_gram24_run16_eq))

def box5125_5_gram24 : Tree 12 := .close 23 0xb51051b851b7b17681b5b185b0758165b06560745062652186ba85ba51ba76b965b974b9b7a9b5a9b4a964a9a4b8
private theorem box5125_5_gram24_checked : box5125_5_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box5125_5_gram24_run (by decide +kernel)

def box5125_5_gram22 : Tree 12 := .split 20 0x9261a196b184918481b5b18481b5b184b0636032b376b176516364b965a9a697b396762121303210 10 11 (76236805929027) box5125_5_gram23 box5125_5_gram24
private theorem box5125_5_gram22_checked : box5125_5_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box5125_5_gram22_run box5125_5_gram22_left_eq box5125_5_gram22_right_eq box5125_5_gram23_checked box5125_5_gram24_checked

private def box5125_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram21_right.bind (run row5125Orientation.signs 6 0xa17571636172516276b965b9))).map Grid.toRows)
private def box5125_5_gram25_run0 : Option (Grid 12) := box5125_5_gram25_run0Rows.map Grid.ofRows
private theorem box5125_5_gram25_run0_eq : (box5125_5_gram21_right.bind (run row5125Orientation.signs 6 0xa17571636172516276b965b9)) = box5125_5_gram25_run0 := by decide +kernel

private theorem box5125_5_gram25_run : box5125_5_gram21_right.bind (run row5125Orientation.signs 6 0xa17571636172516276b965b9) = box5125_5_gram25_run0 :=
  box5125_5_gram25_run0_eq

def box5125_5_gram25 : Tree 12 := .close 6 0xa17571636172516276b965b9
private theorem box5125_5_gram25_checked : box5125_5_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box5125_5_gram25_run (by decide +kernel)

def box5125_5_gram21 : Tree 12 := .split 24 0x816564314031652151a7a1969875b173916351637143437165a9b37687b582b5716386ba85baa6b976b9b7a9b5a9b4a9 6 9 (-42361172280489) box5125_5_gram22 box5125_5_gram25
private theorem box5125_5_gram21_checked : box5125_5_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box5125_5_gram21_run box5125_5_gram21_left_eq box5125_5_gram21_right_eq box5125_5_gram22_checked box5125_5_gram25_checked

def box5125_5_gram17 : Tree 12 := .split 1 0xa697 10 11 (57152388698580) box5125_5_gram18 box5125_5_gram21
private theorem box5125_5_gram17_checked : box5125_5_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_5_gram17_run box5125_5_gram17_left_eq box5125_5_gram17_right_eq box5125_5_gram18_checked box5125_5_gram21_checked

def box5125_5_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-65738790323292) box5125_5_gram10 box5125_5_gram17
private theorem box5125_5_gram9_checked : box5125_5_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_5_gram9_run box5125_5_gram9_left_eq box5125_5_gram9_right_eq box5125_5_gram10_checked box5125_5_gram17_checked

private def box5125_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram8_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_5_gram26_run0 : Option (Grid 12) := box5125_5_gram26_run0Rows.map Grid.ofRows
private theorem box5125_5_gram26_run0_eq : (box5125_5_gram8_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9)) = box5125_5_gram26_run0 := by decide +kernel

private def box5125_5_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_5_gram26_run0.bind (run row5125Orientation.signs 5 0x10434372407232414031))).map Grid.toRows)
private def box5125_5_gram26_run8 : Option (Grid 12) := box5125_5_gram26_run8Rows.map Grid.ofRows
private theorem box5125_5_gram26_run8_eq : (box5125_5_gram26_run0.bind (run row5125Orientation.signs 5 0x10434372407232414031)) = box5125_5_gram26_run8 := by decide +kernel

private theorem box5125_5_gram26_run : box5125_5_gram8_right.bind (run row5125Orientation.signs 13 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9) = box5125_5_gram26_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9 box5125_5_gram26_run0_eq (box5125_5_gram26_run8_eq)

def box5125_5_gram26 : Tree 12 := .close 13 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9
private theorem box5125_5_gram26_checked : box5125_5_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_5_gram26_run (by decide +kernel)

def box5125_5_gram8 : Tree 12 := .split 14 0x42102130321032617621213032106032326121303210326121303210 10 11 (95321223159475) box5125_5_gram9 box5125_5_gram26
private theorem box5125_5_gram8_checked : box5125_5_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_5_gram8_run box5125_5_gram8_left_eq box5125_5_gram8_right_eq box5125_5_gram9_checked box5125_5_gram26_checked

def box5125_5_gram0 : Tree 12 := .split 12 0x517343713261403171434371217021303210a17451637143 6 9 (-112494026408898) box5125_5_gram1 box5125_5_gram8
private theorem box5125_5_gram0_checked : box5125_5_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_5_start = true :=
  Tree.checkToFrom_split_eq box5125_5_gram0_run box5125_5_gram0_left_eq box5125_5_gram0_right_eq box5125_5_gram1_checked box5125_5_gram8_checked

def box5125_5 : CoherenceTree 12 := .box box5125_5_gram0

theorem box5125_5_checked : box5125_5.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5125_5_gram0)
    box5125_5_start_eq box5125_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
