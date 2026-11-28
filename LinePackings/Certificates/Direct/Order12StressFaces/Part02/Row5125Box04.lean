module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box5125_4_start : Option (Grid 12) := box5125_4_startRows.map Grid.ofRows
private theorem box5125_4_start_eq : (some (angleStart row5125Pattern row5125Cuts (205265626766245, 205635062673177))) = box5125_4_start := by decide +kernel

private def box5125_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_start.bind (run row5125Orientation.signs 8 0x32612130321032612130321021303210326121702130321082b5ba75a17451637143))).map Grid.toRows)
private def box5125_4_gram0_run0 : Option (Grid 12) := box5125_4_gram0_run0Rows.map Grid.ofRows
private theorem box5125_4_gram0_run0_eq : (box5125_4_start.bind (run row5125Orientation.signs 8 0x32612130321032612130321021303210326121702130321082b5ba75a17451637143)) = box5125_4_gram0_run0 := by decide +kernel

private def box5125_4_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram0_run0.bind (run row5125Orientation.signs 8 0x326121303210326121303210213032103261))).map Grid.toRows)
private def box5125_4_gram0_run8 : Option (Grid 12) := box5125_4_gram0_run8Rows.map Grid.ofRows
private theorem box5125_4_gram0_run8_eq : (box5125_4_gram0_run0.bind (run row5125Orientation.signs 8 0x326121303210326121303210213032103261)) = box5125_4_gram0_run8 := by decide +kernel

private def box5125_4_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram0_run8.bind (run row5125Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5125_4_gram0_run16 : Option (Grid 12) := box5125_4_gram0_run16Rows.map Grid.ofRows
private theorem box5125_4_gram0_run16_eq : (box5125_4_gram0_run8.bind (run row5125Orientation.signs 1 0x3261)) = box5125_4_gram0_run16 := by decide +kernel

private theorem box5125_4_gram0_run : box5125_4_start.bind (run row5125Orientation.signs 17 0x32612130321032612130321021303210326121702130321082b5ba75a17451637143) = box5125_4_gram0_run16 :=
  run_from_eq row5125Orientation.signs 8 9 0x32612130321032612130321021303210326121702130321082b5ba75a17451637143 box5125_4_gram0_run0_eq (run_from_eq row5125Orientation.signs 8 1 0x326121303210326121303210213032103261 box5125_4_gram0_run8_eq (box5125_4_gram0_run16_eq))

private def box5125_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram0_run16 0 0 6 9 (-111770001300544) false).map Grid.toRows)
private def box5125_4_gram0_left : Option (Grid 12) := box5125_4_gram0_leftRows.map Grid.ofRows
private theorem box5125_4_gram0_left_eq : splitChild? row5125Orientation.signs box5125_4_gram0_run16 0 0 6 9 (-111770001300544) false = box5125_4_gram0_left := by decide +kernel

private def box5125_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram0_run16 0 0 6 9 (-111770001300544) true).map Grid.toRows)
private def box5125_4_gram0_right : Option (Grid 12) := box5125_4_gram0_rightRows.map Grid.ofRows
private theorem box5125_4_gram0_right_eq : splitChild? row5125Orientation.signs box5125_4_gram0_run16 0 0 6 9 (-111770001300544) true = box5125_4_gram0_right := by decide +kernel

private def box5125_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram0_left.bind (run row5125Orientation.signs 8 0x2130421043714031a695713243713210))).map Grid.toRows)
private def box5125_4_gram1_run0 : Option (Grid 12) := box5125_4_gram1_run0Rows.map Grid.ofRows
private theorem box5125_4_gram1_run0_eq : (box5125_4_gram0_left.bind (run row5125Orientation.signs 8 0x2130421043714031a695713243713210)) = box5125_4_gram1_run0 := by decide +kernel

private theorem box5125_4_gram1_run : box5125_4_gram0_left.bind (run row5125Orientation.signs 8 0x2130421043714031a695713243713210) = box5125_4_gram1_run0 :=
  box5125_4_gram1_run0_eq

private def box5125_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram1_run0 0 0 10 11 (95446481652429) false).map Grid.toRows)
private def box5125_4_gram1_left : Option (Grid 12) := box5125_4_gram1_leftRows.map Grid.ofRows
private theorem box5125_4_gram1_left_eq : splitChild? row5125Orientation.signs box5125_4_gram1_run0 0 0 10 11 (95446481652429) false = box5125_4_gram1_left := by decide +kernel

private def box5125_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram1_run0 0 0 10 11 (95446481652429) true).map Grid.toRows)
private def box5125_4_gram1_right : Option (Grid 12) := box5125_4_gram1_rightRows.map Grid.ofRows
private theorem box5125_4_gram1_right_eq : splitChild? row5125Orientation.signs box5125_4_gram1_run0 0 0 10 11 (95446481652429) true = box5125_4_gram1_right := by decide +kernel

private def box5125_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5))).map Grid.toRows)
private def box5125_4_gram2_run0 : Option (Grid 12) := box5125_4_gram2_run0Rows.map Grid.ofRows
private theorem box5125_4_gram2_run0_eq : (box5125_4_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5)) = box5125_4_gram2_run0 := by decide +kernel

private theorem box5125_4_gram2_run : box5125_4_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5) = box5125_4_gram2_run0 :=
  box5125_4_gram2_run0_eq

private def box5125_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram2_run0 0 0 6 9 (-158702531986861) false).map Grid.toRows)
private def box5125_4_gram2_left : Option (Grid 12) := box5125_4_gram2_leftRows.map Grid.ofRows
private theorem box5125_4_gram2_left_eq : splitChild? row5125Orientation.signs box5125_4_gram2_run0 0 0 6 9 (-158702531986861) false = box5125_4_gram2_left := by decide +kernel

private def box5125_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram2_run0 0 0 6 9 (-158702531986861) true).map Grid.toRows)
private def box5125_4_gram2_right : Option (Grid 12) := box5125_4_gram2_rightRows.map Grid.ofRows
private theorem box5125_4_gram2_right_eq : splitChild? row5125Orientation.signs box5125_4_gram2_run0 0 0 6 9 (-158702531986861) true = box5125_4_gram2_right := by decide +kernel

private def box5125_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9))).map Grid.toRows)
private def box5125_4_gram3_run0 : Option (Grid 12) := box5125_4_gram3_run0Rows.map Grid.ofRows
private theorem box5125_4_gram3_run0_eq : (box5125_4_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9)) = box5125_4_gram3_run0 := by decide +kernel

private theorem box5125_4_gram3_run : box5125_4_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9) = box5125_4_gram3_run0 :=
  box5125_4_gram3_run0_eq

def box5125_4_gram3 : Tree 12 := .close 2 0x976576b9
private theorem box5125_4_gram3_checked : box5125_4_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_4_gram3_run (by decide +kernel)

private def box5125_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9))).map Grid.toRows)
private def box5125_4_gram4_run0 : Option (Grid 12) := box5125_4_gram4_run0Rows.map Grid.ofRows
private theorem box5125_4_gram4_run0_eq : (box5125_4_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9)) = box5125_4_gram4_run0 := by decide +kernel

private theorem box5125_4_gram4_run : box5125_4_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9) = box5125_4_gram4_run0 :=
  box5125_4_gram4_run0_eq

private def box5125_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram4_run0 0 0 10 11 (56675710790169) false).map Grid.toRows)
private def box5125_4_gram4_left : Option (Grid 12) := box5125_4_gram4_leftRows.map Grid.ofRows
private theorem box5125_4_gram4_left_eq : splitChild? row5125Orientation.signs box5125_4_gram4_run0 0 0 10 11 (56675710790169) false = box5125_4_gram4_left := by decide +kernel

private def box5125_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram4_run0 0 0 10 11 (56675710790169) true).map Grid.toRows)
private def box5125_4_gram4_right : Option (Grid 12) := box5125_4_gram4_rightRows.map Grid.ofRows
private theorem box5125_4_gram4_right_eq : splitChild? row5125Orientation.signs box5125_4_gram4_run0 0 0 10 11 (56675710790169) true = box5125_4_gram4_right := by decide +kernel

private def box5125_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box5125_4_gram5_run0 : Option (Grid 12) := box5125_4_gram5_run0Rows.map Grid.ofRows
private theorem box5125_4_gram5_run0_eq : (box5125_4_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9)) = box5125_4_gram5_run0 := by decide +kernel

private theorem box5125_4_gram5_run : box5125_4_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9) = box5125_4_gram5_run0 :=
  box5125_4_gram5_run0_eq

def box5125_4_gram5 : Tree 12 := .close 1 0xa6b9
private theorem box5125_4_gram5_checked : box5125_4_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_4_gram5_run (by decide +kernel)

private def box5125_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram4_right.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296a486937692a57695b265a2656573647396ba86baa6b976b964b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_4_gram6_run0 : Option (Grid 12) := box5125_4_gram6_run0Rows.map Grid.ofRows
private theorem box5125_4_gram6_run0_eq : (box5125_4_gram4_right.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296a486937692a57695b265a2656573647396ba86baa6b976b964b9b7a9b5a9b4a9)) = box5125_4_gram6_run0 := by decide +kernel

private def box5125_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram6_run0.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296a486937692a57695b265a26565736473))).map Grid.toRows)
private def box5125_4_gram6_run8 : Option (Grid 12) := box5125_4_gram6_run8Rows.map Grid.ofRows
private theorem box5125_4_gram6_run8_eq : (box5125_4_gram6_run0.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296a486937692a57695b265a26565736473)) = box5125_4_gram6_run8 := by decide +kernel

private def box5125_4_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram6_run8.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296))).map Grid.toRows)
private def box5125_4_gram6_run16 : Option (Grid 12) := box5125_4_gram6_run16Rows.map Grid.ofRows
private theorem box5125_4_gram6_run16_eq : (box5125_4_gram6_run8.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296)) = box5125_4_gram6_run16 := by decide +kernel

private def box5125_4_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram6_run16.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7))).map Grid.toRows)
private def box5125_4_gram6_run24 : Option (Grid 12) := box5125_4_gram6_run24Rows.map Grid.ofRows
private theorem box5125_4_gram6_run24_eq : (box5125_4_gram6_run16.bind (run row5125Orientation.signs 8 0x4021427042302130432042ba43b9b4a9a4b893a7)) = box5125_4_gram6_run24 := by decide +kernel

private def box5125_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram6_run24.bind (run row5125Orientation.signs 2 0x40214270))).map Grid.toRows)
private def box5125_4_gram6_run32 : Option (Grid 12) := box5125_4_gram6_run32Rows.map Grid.ofRows
private theorem box5125_4_gram6_run32_eq : (box5125_4_gram6_run24.bind (run row5125Orientation.signs 2 0x40214270)) = box5125_4_gram6_run32 := by decide +kernel

private theorem box5125_4_gram6_run : box5125_4_gram4_right.bind (run row5125Orientation.signs 34 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296a486937692a57695b265a2656573647396ba86baa6b976b964b9b7a9b5a9b4a9) = box5125_4_gram6_run32 :=
  run_from_eq row5125Orientation.signs 8 26 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296a486937692a57695b265a2656573647396ba86baa6b976b964b9b7a9b5a9b4a9 box5125_4_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 18 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296a486937692a57695b265a26565736473 box5125_4_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 10 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296 box5125_4_gram6_run16_eq (run_from_eq row5125Orientation.signs 8 2 0x4021427042302130432042ba43b9b4a9a4b893a7 box5125_4_gram6_run24_eq (box5125_4_gram6_run32_eq))))

def box5125_4_gram6 : Tree 12 := .close 34 0x4021427042302130432042ba43b9b4a9a4b893a7a297b4a692a6ba96b396a39642963296a486937692a57695b265a2656573647396ba86baa6b976b964b9b7a9b5a9b4a9
private theorem box5125_4_gram6_checked : box5125_4_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_4_gram6_run (by decide +kernel)

def box5125_4_gram4 : Tree 12 := .split 2 0xa69776b9 10 11 (56675710790169) box5125_4_gram5 box5125_4_gram6
private theorem box5125_4_gram4_checked : box5125_4_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_4_gram4_run box5125_4_gram4_left_eq box5125_4_gram4_right_eq box5125_4_gram5_checked box5125_4_gram6_checked

def box5125_4_gram2 : Tree 12 := .split 2 0xa4b9b7a5 6 9 (-158702531986861) box5125_4_gram3 box5125_4_gram4
private theorem box5125_4_gram2_checked : box5125_4_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_4_gram2_run box5125_4_gram2_left_eq box5125_4_gram2_right_eq box5125_4_gram3_checked box5125_4_gram4_checked

private def box5125_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram1_right.bind (run row5125Orientation.signs 8 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_4_gram7_run0 : Option (Grid 12) := box5125_4_gram7_run0Rows.map Grid.ofRows
private theorem box5125_4_gram7_run0_eq : (box5125_4_gram1_right.bind (run row5125Orientation.signs 8 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9)) = box5125_4_gram7_run0 := by decide +kernel

private def box5125_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram7_run0.bind (run row5125Orientation.signs 4 0x4031432140214270))).map Grid.toRows)
private def box5125_4_gram7_run8 : Option (Grid 12) := box5125_4_gram7_run8Rows.map Grid.ofRows
private theorem box5125_4_gram7_run8_eq : (box5125_4_gram7_run0.bind (run row5125Orientation.signs 4 0x4031432140214270)) = box5125_4_gram7_run8 := by decide +kernel

private theorem box5125_4_gram7_run : box5125_4_gram1_right.bind (run row5125Orientation.signs 12 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9) = box5125_4_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9 box5125_4_gram7_run0_eq (box5125_4_gram7_run8_eq)

def box5125_4_gram7 : Tree 12 := .close 12 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9
private theorem box5125_4_gram7_checked : box5125_4_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_4_gram7_run (by decide +kernel)

def box5125_4_gram1 : Tree 12 := .split 8 0x2130421043714031a695713243713210 10 11 (95446481652429) box5125_4_gram2 box5125_4_gram7
private theorem box5125_4_gram1_checked : box5125_4_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_4_gram1_run box5125_4_gram1_left_eq box5125_4_gram1_right_eq box5125_4_gram2_checked box5125_4_gram7_checked

private def box5125_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram0_right.bind (run row5125Orientation.signs 8 0xa6972130421032105173326140317621213032107132603243713261213032107132326121303210))).map Grid.toRows)
private def box5125_4_gram8_run0 : Option (Grid 12) := box5125_4_gram8_run0Rows.map Grid.ofRows
private theorem box5125_4_gram8_run0_eq : (box5125_4_gram0_right.bind (run row5125Orientation.signs 8 0xa6972130421032105173326140317621213032107132603243713261213032107132326121303210)) = box5125_4_gram8_run0 := by decide +kernel

private def box5125_4_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram8_run0.bind (run row5125Orientation.signs 8 0xa69721304210321051733261403176212130321071326032))).map Grid.toRows)
private def box5125_4_gram8_run8 : Option (Grid 12) := box5125_4_gram8_run8Rows.map Grid.ofRows
private theorem box5125_4_gram8_run8_eq : (box5125_4_gram8_run0.bind (run row5125Orientation.signs 8 0xa69721304210321051733261403176212130321071326032)) = box5125_4_gram8_run8 := by decide +kernel

private def box5125_4_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram8_run8.bind (run row5125Orientation.signs 4 0xa697213042103210))).map Grid.toRows)
private def box5125_4_gram8_run16 : Option (Grid 12) := box5125_4_gram8_run16Rows.map Grid.ofRows
private theorem box5125_4_gram8_run16_eq : (box5125_4_gram8_run8.bind (run row5125Orientation.signs 4 0xa697213042103210)) = box5125_4_gram8_run16 := by decide +kernel

private theorem box5125_4_gram8_run : box5125_4_gram0_right.bind (run row5125Orientation.signs 20 0xa6972130421032105173326140317621213032107132603243713261213032107132326121303210) = box5125_4_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0xa6972130421032105173326140317621213032107132603243713261213032107132326121303210 box5125_4_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 4 0xa69721304210321051733261403176212130321071326032 box5125_4_gram8_run8_eq (box5125_4_gram8_run16_eq))

private def box5125_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram8_run16 0 0 10 11 (95446481652429) false).map Grid.toRows)
private def box5125_4_gram8_left : Option (Grid 12) := box5125_4_gram8_leftRows.map Grid.ofRows
private theorem box5125_4_gram8_left_eq : splitChild? row5125Orientation.signs box5125_4_gram8_run16 0 0 10 11 (95446481652429) false = box5125_4_gram8_left := by decide +kernel

private def box5125_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram8_run16 0 0 10 11 (95446481652429) true).map Grid.toRows)
private def box5125_4_gram8_right : Option (Grid 12) := box5125_4_gram8_rightRows.map Grid.ofRows
private theorem box5125_4_gram8_right_eq : splitChild? row5125Orientation.signs box5125_4_gram8_run16 0 0 10 11 (95446481652429) true = box5125_4_gram8_right := by decide +kernel

private def box5125_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_4_gram9_run0 : Option (Grid 12) := box5125_4_gram9_run0Rows.map Grid.ofRows
private theorem box5125_4_gram9_run0_eq : (box5125_4_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_4_gram9_run0 := by decide +kernel

private theorem box5125_4_gram9_run : box5125_4_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_4_gram9_run0 :=
  box5125_4_gram9_run0_eq

private def box5125_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram9_run0 0 0 6 9 (-64837470614227) false).map Grid.toRows)
private def box5125_4_gram9_left : Option (Grid 12) := box5125_4_gram9_leftRows.map Grid.ofRows
private theorem box5125_4_gram9_left_eq : splitChild? row5125Orientation.signs box5125_4_gram9_run0 0 0 6 9 (-64837470614227) false = box5125_4_gram9_left := by decide +kernel

private def box5125_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram9_run0 0 0 6 9 (-64837470614227) true).map Grid.toRows)
private def box5125_4_gram9_right : Option (Grid 12) := box5125_4_gram9_rightRows.map Grid.ofRows
private theorem box5125_4_gram9_right_eq : splitChild? row5125Orientation.signs box5125_4_gram9_run0 0 0 6 9 (-64837470614227) true = box5125_4_gram9_right := by decide +kernel

private def box5125_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram9_left.bind (run row5125Orientation.signs 1 0xa695))).map Grid.toRows)
private def box5125_4_gram10_run0 : Option (Grid 12) := box5125_4_gram10_run0Rows.map Grid.ofRows
private theorem box5125_4_gram10_run0_eq : (box5125_4_gram9_left.bind (run row5125Orientation.signs 1 0xa695)) = box5125_4_gram10_run0 := by decide +kernel

private theorem box5125_4_gram10_run : box5125_4_gram9_left.bind (run row5125Orientation.signs 1 0xa695) = box5125_4_gram10_run0 :=
  box5125_4_gram10_run0_eq

private def box5125_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram10_run0 0 0 10 11 (56675710790169) false).map Grid.toRows)
private def box5125_4_gram10_left : Option (Grid 12) := box5125_4_gram10_leftRows.map Grid.ofRows
private theorem box5125_4_gram10_left_eq : splitChild? row5125Orientation.signs box5125_4_gram10_run0 0 0 10 11 (56675710790169) false = box5125_4_gram10_left := by decide +kernel

private def box5125_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram10_run0 0 0 10 11 (56675710790169) true).map Grid.toRows)
private def box5125_4_gram10_right : Option (Grid 12) := box5125_4_gram10_rightRows.map Grid.ofRows
private theorem box5125_4_gram10_right_eq : splitChild? row5125Orientation.signs box5125_4_gram10_run0 0 0 10 11 (56675710790169) true = box5125_4_gram10_right := by decide +kernel

private def box5125_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram10_left.bind (run row5125Orientation.signs 8 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_4_gram11_run0 : Option (Grid 12) := box5125_4_gram11_run0Rows.map Grid.ofRows
private theorem box5125_4_gram11_run0_eq : (box5125_4_gram10_left.bind (run row5125Orientation.signs 8 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9)) = box5125_4_gram11_run0 := by decide +kernel

private def box5125_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b671b661b5b165b1945194917471646473b17374b964b9))).map Grid.toRows)
private def box5125_4_gram11_run8 : Option (Grid 12) := box5125_4_gram11_run8Rows.map Grid.ofRows
private theorem box5125_4_gram11_run8_eq : (box5125_4_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b671b661b5b165b1945194917471646473b17374b964b9)) = box5125_4_gram11_run8 := by decide +kernel

private def box5125_4_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram11_run8.bind (run row5125Orientation.signs 5 0x109791b671b661b5b165))).map Grid.toRows)
private def box5125_4_gram11_run16 : Option (Grid 12) := box5125_4_gram11_run16Rows.map Grid.ofRows
private theorem box5125_4_gram11_run16_eq : (box5125_4_gram11_run8.bind (run row5125Orientation.signs 5 0x109791b671b661b5b165)) = box5125_4_gram11_run16 := by decide +kernel

private theorem box5125_4_gram11_run : box5125_4_gram10_left.bind (run row5125Orientation.signs 21 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9) = box5125_4_gram11_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9 box5125_4_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 5 0x109791b671b661b5b165b1945194917471646473b17374b964b9 box5125_4_gram11_run8_eq (box5125_4_gram11_run16_eq))

def box5125_4_gram11 : Tree 12 := .close 21 0x109791b671b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9
private theorem box5125_4_gram11_checked : box5125_4_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_4_gram11_run (by decide +kernel)

private def box5125_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b396918493b7b3658165b39686b5987565a9a4b893b787b585baa6b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_4_gram12_run0 : Option (Grid 12) := box5125_4_gram12_run0Rows.map Grid.ofRows
private theorem box5125_4_gram12_run0_eq : (box5125_4_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b396918493b7b3658165b39686b5987565a9a4b893b787b585baa6b9b7a9b5a9b4a9)) = box5125_4_gram12_run0 := by decide +kernel

private def box5125_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram12_run0.bind (run row5125Orientation.signs 8 0x93b7b396918493b7b3658165b39686b5987565a9))).map Grid.toRows)
private def box5125_4_gram12_run8 : Option (Grid 12) := box5125_4_gram12_run8Rows.map Grid.ofRows
private theorem box5125_4_gram12_run8_eq : (box5125_4_gram12_run0.bind (run row5125Orientation.signs 8 0x93b7b396918493b7b3658165b39686b5987565a9)) = box5125_4_gram12_run8 := by decide +kernel

private def box5125_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram12_run8.bind (run row5125Orientation.signs 2 0x93b7b396))).map Grid.toRows)
private def box5125_4_gram12_run16 : Option (Grid 12) := box5125_4_gram12_run16Rows.map Grid.ofRows
private theorem box5125_4_gram12_run16_eq : (box5125_4_gram12_run8.bind (run row5125Orientation.signs 2 0x93b7b396)) = box5125_4_gram12_run16 := by decide +kernel

private theorem box5125_4_gram12_run : box5125_4_gram10_right.bind (run row5125Orientation.signs 18 0x93b7b396918493b7b3658165b39686b5987565a9a4b893b787b585baa6b9b7a9b5a9b4a9) = box5125_4_gram12_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x93b7b396918493b7b3658165b39686b5987565a9a4b893b787b585baa6b9b7a9b5a9b4a9 box5125_4_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x93b7b396918493b7b3658165b39686b5987565a9 box5125_4_gram12_run8_eq (box5125_4_gram12_run16_eq))

private def box5125_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram12_run16 0 0 6 9 (-88303735957386) false).map Grid.toRows)
private def box5125_4_gram12_left : Option (Grid 12) := box5125_4_gram12_leftRows.map Grid.ofRows
private theorem box5125_4_gram12_left_eq : splitChild? row5125Orientation.signs box5125_4_gram12_run16 0 0 6 9 (-88303735957386) false = box5125_4_gram12_left := by decide +kernel

private def box5125_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram12_run16 0 0 6 9 (-88303735957386) true).map Grid.toRows)
private def box5125_4_gram12_right : Option (Grid 12) := box5125_4_gram12_rightRows.map Grid.ofRows
private theorem box5125_4_gram12_right_eq : splitChild? row5125Orientation.signs box5125_4_gram12_run16 0 0 6 9 (-88303735957386) true = box5125_4_gram12_right := by decide +kernel

private def box5125_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram12_left.bind (run row5125Orientation.signs 8 0xa174a1647132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196a695))).map Grid.toRows)
private def box5125_4_gram13_run0 : Option (Grid 12) := box5125_4_gram13_run0Rows.map Grid.ofRows
private theorem box5125_4_gram13_run0_eq : (box5125_4_gram12_left.bind (run row5125Orientation.signs 8 0xa174a1647132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196a695)) = box5125_4_gram13_run0 := by decide +kernel

private def box5125_4_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram13_run0.bind (run row5125Orientation.signs 8 0xa174a1647132a461324143b993a7b396a396429692a5a265a164))).map Grid.toRows)
private def box5125_4_gram13_run8 : Option (Grid 12) := box5125_4_gram13_run8Rows.map Grid.ofRows
private theorem box5125_4_gram13_run8_eq : (box5125_4_gram13_run0.bind (run row5125Orientation.signs 8 0xa174a1647132a461324143b993a7b396a396429692a5a265a164)) = box5125_4_gram13_run8 := by decide +kernel

private def box5125_4_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram13_run8.bind (run row5125Orientation.signs 5 0xa174a1647132a4613241))).map Grid.toRows)
private def box5125_4_gram13_run16 : Option (Grid 12) := box5125_4_gram13_run16Rows.map Grid.ofRows
private theorem box5125_4_gram13_run16_eq : (box5125_4_gram13_run8.bind (run row5125Orientation.signs 5 0xa174a1647132a4613241)) = box5125_4_gram13_run16 := by decide +kernel

private theorem box5125_4_gram13_run : box5125_4_gram12_left.bind (run row5125Orientation.signs 21 0xa174a1647132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196a695) = box5125_4_gram13_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0xa174a1647132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196a695 box5125_4_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 5 0xa174a1647132a461324143b993a7b396a396429692a5a265a164 box5125_4_gram13_run8_eq (box5125_4_gram13_run16_eq))

def box5125_4_gram13 : Tree 12 := .close 21 0xa174a1647132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196a695
private theorem box5125_4_gram13_checked : box5125_4_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_4_gram13_run (by decide +kernel)

private def box5125_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram12_right.bind (run row5125Orientation.signs 8 0x6194916464524270421064b9403143b9b396b47093a7a396b063b07293a7b396a396b25393a7b396a396706376b993a791a6a396))).map Grid.toRows)
private def box5125_4_gram14_run0 : Option (Grid 12) := box5125_4_gram14_run0Rows.map Grid.ofRows
private theorem box5125_4_gram14_run0_eq : (box5125_4_gram12_right.bind (run row5125Orientation.signs 8 0x6194916464524270421064b9403143b9b396b47093a7a396b063b07293a7b396a396b25393a7b396a396706376b993a791a6a396)) = box5125_4_gram14_run0 := by decide +kernel

private def box5125_4_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram14_run0.bind (run row5125Orientation.signs 8 0x6194916464524270421064b9403143b9b396b47093a7a396b063b07293a7b396a396b253))).map Grid.toRows)
private def box5125_4_gram14_run8 : Option (Grid 12) := box5125_4_gram14_run8Rows.map Grid.ofRows
private theorem box5125_4_gram14_run8_eq : (box5125_4_gram14_run0.bind (run row5125Orientation.signs 8 0x6194916464524270421064b9403143b9b396b47093a7a396b063b07293a7b396a396b253)) = box5125_4_gram14_run8 := by decide +kernel

private def box5125_4_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram14_run8.bind (run row5125Orientation.signs 8 0x6194916464524270421064b9403143b9b396b470))).map Grid.toRows)
private def box5125_4_gram14_run16 : Option (Grid 12) := box5125_4_gram14_run16Rows.map Grid.ofRows
private theorem box5125_4_gram14_run16_eq : (box5125_4_gram14_run8.bind (run row5125Orientation.signs 8 0x6194916464524270421064b9403143b9b396b470)) = box5125_4_gram14_run16 := by decide +kernel

private def box5125_4_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram14_run16.bind (run row5125Orientation.signs 2 0x61949164))).map Grid.toRows)
private def box5125_4_gram14_run24 : Option (Grid 12) := box5125_4_gram14_run24Rows.map Grid.ofRows
private theorem box5125_4_gram14_run24_eq : (box5125_4_gram14_run16.bind (run row5125Orientation.signs 2 0x61949164)) = box5125_4_gram14_run24 := by decide +kernel

private theorem box5125_4_gram14_run : box5125_4_gram12_right.bind (run row5125Orientation.signs 26 0x6194916464524270421064b9403143b9b396b47093a7a396b063b07293a7b396a396b25393a7b396a396706376b993a791a6a396) = box5125_4_gram14_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x6194916464524270421064b9403143b9b396b47093a7a396b063b07293a7b396a396b25393a7b396a396706376b993a791a6a396 box5125_4_gram14_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x6194916464524270421064b9403143b9b396b47093a7a396b063b07293a7b396a396b253 box5125_4_gram14_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x6194916464524270421064b9403143b9b396b470 box5125_4_gram14_run16_eq (box5125_4_gram14_run24_eq)))

def box5125_4_gram14 : Tree 12 := .close 26 0x6194916464524270421064b9403143b9b396b47093a7a396b063b07293a7b396a396b25393a7b396a396706376b993a791a6a396
private theorem box5125_4_gram14_checked : box5125_4_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box5125_4_gram14_run (by decide +kernel)

def box5125_4_gram12 : Tree 12 := .split 18 0x93b7b396918493b7b3658165b39686b5987565a9a4b893b787b585baa6b9b7a9b5a9b4a9 6 9 (-88303735957386) box5125_4_gram13 box5125_4_gram14
private theorem box5125_4_gram12_checked : box5125_4_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_4_gram12_run box5125_4_gram12_left_eq box5125_4_gram12_right_eq box5125_4_gram13_checked box5125_4_gram14_checked

def box5125_4_gram10 : Tree 12 := .split 1 0xa695 10 11 (56675710790169) box5125_4_gram11 box5125_4_gram12
private theorem box5125_4_gram10_checked : box5125_4_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_4_gram10_run box5125_4_gram10_left_eq box5125_4_gram10_right_eq box5125_4_gram11_checked box5125_4_gram12_checked

private def box5125_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163))).map Grid.toRows)
private def box5125_4_gram15_run0 : Option (Grid 12) := box5125_4_gram15_run0Rows.map Grid.ofRows
private theorem box5125_4_gram15_run0_eq : (box5125_4_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163)) = box5125_4_gram15_run0 := by decide +kernel

private theorem box5125_4_gram15_run : box5125_4_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163) = box5125_4_gram15_run0 :=
  box5125_4_gram15_run0_eq

private def box5125_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram15_run0 0 0 10 11 (56675710790169) false).map Grid.toRows)
private def box5125_4_gram15_left : Option (Grid 12) := box5125_4_gram15_leftRows.map Grid.ofRows
private theorem box5125_4_gram15_left_eq : splitChild? row5125Orientation.signs box5125_4_gram15_run0 0 0 10 11 (56675710790169) false = box5125_4_gram15_left := by decide +kernel

private def box5125_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram15_run0 0 0 10 11 (56675710790169) true).map Grid.toRows)
private def box5125_4_gram15_right : Option (Grid 12) := box5125_4_gram15_rightRows.map Grid.ofRows
private theorem box5125_4_gram15_right_eq : splitChild? row5125Orientation.signs box5125_4_gram15_run0 0 0 10 11 (56675710790169) true = box5125_4_gram15_right := by decide +kernel

private def box5125_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram15_left.bind (run row5125Orientation.signs 8 0xa39774b993b7b487817287bab7a9b5a9))).map Grid.toRows)
private def box5125_4_gram16_run0 : Option (Grid 12) := box5125_4_gram16_run0Rows.map Grid.ofRows
private theorem box5125_4_gram16_run0_eq : (box5125_4_gram15_left.bind (run row5125Orientation.signs 8 0xa39774b993b7b487817287bab7a9b5a9)) = box5125_4_gram16_run0 := by decide +kernel

private theorem box5125_4_gram16_run : box5125_4_gram15_left.bind (run row5125Orientation.signs 8 0xa39774b993b7b487817287bab7a9b5a9) = box5125_4_gram16_run0 :=
  box5125_4_gram16_run0_eq

private def box5125_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram16_run0 0 0 6 9 (-41371205271069) false).map Grid.toRows)
private def box5125_4_gram16_left : Option (Grid 12) := box5125_4_gram16_leftRows.map Grid.ofRows
private theorem box5125_4_gram16_left_eq : splitChild? row5125Orientation.signs box5125_4_gram16_run0 0 0 6 9 (-41371205271069) false = box5125_4_gram16_left := by decide +kernel

private def box5125_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram16_run0 0 0 6 9 (-41371205271069) true).map Grid.toRows)
private def box5125_4_gram16_right : Option (Grid 12) := box5125_4_gram16_rightRows.map Grid.ofRows
private theorem box5125_4_gram16_right_eq : splitChild? row5125Orientation.signs box5125_4_gram16_run0 0 0 6 9 (-41371205271069) true = box5125_4_gram16_right := by decide +kernel

private def box5125_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram16_left.bind (run row5125Orientation.signs 8 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194a693659365a9b1a993a791a6a396a196a6936473a6b976b964b993b7b3969163))).map Grid.toRows)
private def box5125_4_gram17_run0 : Option (Grid 12) := box5125_4_gram17_run0Rows.map Grid.ofRows
private theorem box5125_4_gram17_run0_eq : (box5125_4_gram16_left.bind (run row5125Orientation.signs 8 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194a693659365a9b1a993a791a6a396a196a6936473a6b976b964b993b7b3969163)) = box5125_4_gram17_run0 := by decide +kernel

private def box5125_4_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram17_run0.bind (run row5125Orientation.signs 8 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194a693659365a9b1a993a791a6a396a196))).map Grid.toRows)
private def box5125_4_gram17_run8 : Option (Grid 12) := box5125_4_gram17_run8Rows.map Grid.ofRows
private theorem box5125_4_gram17_run8_eq : (box5125_4_gram17_run0.bind (run row5125Orientation.signs 8 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194a693659365a9b1a993a791a6a396a196)) = box5125_4_gram17_run8 := by decide +kernel

private def box5125_4_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram17_run8.bind (run row5125Orientation.signs 8 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194))).map Grid.toRows)
private def box5125_4_gram17_run16 : Option (Grid 12) := box5125_4_gram17_run16Rows.map Grid.ofRows
private theorem box5125_4_gram17_run16_eq : (box5125_4_gram17_run8.bind (run row5125Orientation.signs 8 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194)) = box5125_4_gram17_run16 := by decide +kernel

private def box5125_4_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram17_run16.bind (run row5125Orientation.signs 8 0x312032b521b5b165b19451945163b2535461b2616521b1a9))).map Grid.toRows)
private def box5125_4_gram17_run24 : Option (Grid 12) := box5125_4_gram17_run24Rows.map Grid.ofRows
private theorem box5125_4_gram17_run24_eq : (box5125_4_gram17_run16.bind (run row5125Orientation.signs 8 0x312032b521b5b165b19451945163b2535461b2616521b1a9)) = box5125_4_gram17_run24 := by decide +kernel

private def box5125_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram17_run24.bind (run row5125Orientation.signs 4 0x312032b521b5b165))).map Grid.toRows)
private def box5125_4_gram17_run32 : Option (Grid 12) := box5125_4_gram17_run32Rows.map Grid.ofRows
private theorem box5125_4_gram17_run32_eq : (box5125_4_gram17_run24.bind (run row5125Orientation.signs 4 0x312032b521b5b165)) = box5125_4_gram17_run32 := by decide +kernel

private theorem box5125_4_gram17_run : box5125_4_gram16_left.bind (run row5125Orientation.signs 36 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194a693659365a9b1a993a791a6a396a196a6936473a6b976b964b993b7b3969163) = box5125_4_gram17_run32 :=
  run_from_eq row5125Orientation.signs 8 28 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194a693659365a9b1a993a791a6a396a196a6936473a6b976b964b993b7b3969163 box5125_4_gram17_run0_eq (run_from_eq row5125Orientation.signs 8 20 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194a693659365a9b1a993a791a6a396a196 box5125_4_gram17_run8_eq (run_from_eq row5125Orientation.signs 8 12 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194 box5125_4_gram17_run16_eq (run_from_eq row5125Orientation.signs 8 4 0x312032b521b5b165b19451945163b2535461b2616521b1a9 box5125_4_gram17_run24_eq (box5125_4_gram17_run32_eq))))

def box5125_4_gram17 : Tree 12 := .close 36 0x312032b521b5b165b19451945163b2535461b2616521b1a953a7a1b691a6b396a396b265b1945194a693659365a9b1a993a791a6a396a196a6936473a6b976b964b993b7b3969163
private theorem box5125_4_gram17_checked : box5125_4_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box5125_4_gram17_run (by decide +kernel)

private def box5125_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram16_right.bind (run row5125Orientation.signs 8 0x71a5a1757153516251ba65a951a7a196b176b1848174b17371635163a6b976b965b9a697))).map Grid.toRows)
private def box5125_4_gram18_run0 : Option (Grid 12) := box5125_4_gram18_run0Rows.map Grid.ofRows
private theorem box5125_4_gram18_run0_eq : (box5125_4_gram16_right.bind (run row5125Orientation.signs 8 0x71a5a1757153516251ba65a951a7a196b176b1848174b17371635163a6b976b965b9a697)) = box5125_4_gram18_run0 := by decide +kernel

private def box5125_4_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram18_run0.bind (run row5125Orientation.signs 8 0x71a5a1757153516251ba65a951a7a196b176b184))).map Grid.toRows)
private def box5125_4_gram18_run8 : Option (Grid 12) := box5125_4_gram18_run8Rows.map Grid.ofRows
private theorem box5125_4_gram18_run8_eq : (box5125_4_gram18_run0.bind (run row5125Orientation.signs 8 0x71a5a1757153516251ba65a951a7a196b176b184)) = box5125_4_gram18_run8 := by decide +kernel

private def box5125_4_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram18_run8.bind (run row5125Orientation.signs 2 0x71a5a175))).map Grid.toRows)
private def box5125_4_gram18_run16 : Option (Grid 12) := box5125_4_gram18_run16Rows.map Grid.ofRows
private theorem box5125_4_gram18_run16_eq : (box5125_4_gram18_run8.bind (run row5125Orientation.signs 2 0x71a5a175)) = box5125_4_gram18_run16 := by decide +kernel

private theorem box5125_4_gram18_run : box5125_4_gram16_right.bind (run row5125Orientation.signs 18 0x71a5a1757153516251ba65a951a7a196b176b1848174b17371635163a6b976b965b9a697) = box5125_4_gram18_run16 :=
  run_from_eq row5125Orientation.signs 8 10 0x71a5a1757153516251ba65a951a7a196b176b1848174b17371635163a6b976b965b9a697 box5125_4_gram18_run0_eq (run_from_eq row5125Orientation.signs 8 2 0x71a5a1757153516251ba65a951a7a196b176b184 box5125_4_gram18_run8_eq (box5125_4_gram18_run16_eq))

def box5125_4_gram18 : Tree 12 := .close 18 0x71a5a1757153516251ba65a951a7a196b176b1848174b17371635163a6b976b965b9a697
private theorem box5125_4_gram18_checked : box5125_4_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box5125_4_gram18_run (by decide +kernel)

def box5125_4_gram16 : Tree 12 := .split 8 0xa39774b993b7b487817287bab7a9b5a9 6 9 (-41371205271069) box5125_4_gram17 box5125_4_gram18
private theorem box5125_4_gram16_checked : box5125_4_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box5125_4_gram16_run box5125_4_gram16_left_eq box5125_4_gram16_right_eq box5125_4_gram17_checked box5125_4_gram18_checked

private def box5125_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram15_right.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b17361737143437132617621652165a951a7b37687b592b56173716386ba85baa6b976b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_4_gram19_run0 : Option (Grid 12) := box5125_4_gram19_run0Rows.map Grid.ofRows
private theorem box5125_4_gram19_run0_eq : (box5125_4_gram15_right.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b17361737143437132617621652165a951a7b37687b592b56173716386ba85baa6b976b9b7a9b5a9b4a9)) = box5125_4_gram19_run0 := by decide +kernel

private def box5125_4_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run0.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b17361737143437132617621652165a951a7b37687b592b56173))).map Grid.toRows)
private def box5125_4_gram19_run8 : Option (Grid 12) := box5125_4_gram19_run8Rows.map Grid.ofRows
private theorem box5125_4_gram19_run8_eq : (box5125_4_gram19_run0.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b17361737143437132617621652165a951a7b37687b592b56173)) = box5125_4_gram19_run8 := by decide +kernel

private def box5125_4_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run8.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b1736173714343713261))).map Grid.toRows)
private def box5125_4_gram19_run16 : Option (Grid 12) := box5125_4_gram19_run16Rows.map Grid.ofRows
private theorem box5125_4_gram19_run16_eq : (box5125_4_gram19_run8.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b1736173714343713261)) = box5125_4_gram19_run16 := by decide +kernel

private def box5125_4_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run16.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b176))).map Grid.toRows)
private def box5125_4_gram19_run24 : Option (Grid 12) := box5125_4_gram19_run24Rows.map Grid.ofRows
private theorem box5125_4_gram19_run24_eq : (box5125_4_gram19_run16.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b176)) = box5125_4_gram19_run24 := by decide +kernel

private def box5125_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run24.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b184516371434371))).map Grid.toRows)
private def box5125_4_gram19_run32 : Option (Grid 12) := box5125_4_gram19_run32Rows.map Grid.ofRows
private theorem box5125_4_gram19_run32_eq : (box5125_4_gram19_run24.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b184516371434371)) = box5125_4_gram19_run32 := by decide +kernel

private def box5125_4_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run32.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a697))).map Grid.toRows)
private def box5125_4_gram19_run40 : Option (Grid 12) := box5125_4_gram19_run40Rows.map Grid.ofRows
private theorem box5125_4_gram19_run40_eq : (box5125_4_gram19_run32.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a697)) = box5125_4_gram19_run40 := by decide +kernel

private def box5125_4_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run40.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b184))).map Grid.toRows)
private def box5125_4_gram19_run48 : Option (Grid 12) := box5125_4_gram19_run48Rows.map Grid.ofRows
private theorem box5125_4_gram19_run48_eq : (box5125_4_gram19_run40.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b184)) = box5125_4_gram19_run48 := by decide +kernel

private def box5125_4_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run48.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210))).map Grid.toRows)
private def box5125_4_gram19_run56 : Option (Grid 12) := box5125_4_gram19_run56Rows.map Grid.ofRows
private theorem box5125_4_gram19_run56_eq : (box5125_4_gram19_run48.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210)) = box5125_4_gram19_run56 := by decide +kernel

private def box5125_4_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run56.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295))).map Grid.toRows)
private def box5125_4_gram19_run64 : Option (Grid 12) := box5125_4_gram19_run64Rows.map Grid.ofRows
private theorem box5125_4_gram19_run64_eq : (box5125_4_gram19_run56.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295)) = box5125_4_gram19_run64 := by decide +kernel

private def box5125_4_gram19_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run64.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b26192618241))).map Grid.toRows)
private def box5125_4_gram19_run72 : Option (Grid 12) := box5125_4_gram19_run72Rows.map Grid.ofRows
private theorem box5125_4_gram19_run72_eq : (box5125_4_gram19_run64.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b26192618241)) = box5125_4_gram19_run72 := by decide +kernel

private def box5125_4_gram19_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_run72.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b1859184))).map Grid.toRows)
private def box5125_4_gram19_run80 : Option (Grid 12) := box5125_4_gram19_run80Rows.map Grid.ofRows
private theorem box5125_4_gram19_run80_eq : (box5125_4_gram19_run72.bind (run row5125Orientation.signs 8 0x21baa2b8b2a8a19682b5a295b1859184)) = box5125_4_gram19_run80 := by decide +kernel

private theorem box5125_4_gram19_run : box5125_4_gram15_right.bind (run row5125Orientation.signs 88 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b17361737143437132617621652165a951a7b37687b592b56173716386ba85baa6b976b9b7a9b5a9b4a9) = box5125_4_gram19_run80 :=
  run_from_eq row5125Orientation.signs 8 80 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b17361737143437132617621652165a951a7b37687b592b56173716386ba85baa6b976b9b7a9b5a9b4a9 box5125_4_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 72 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b17361737143437132617621652165a951a7b37687b592b56173 box5125_4_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 64 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b1736173714343713261 box5125_4_gram19_run16_eq (run_from_eq row5125Orientation.signs 8 56 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b176 box5125_4_gram19_run24_eq (run_from_eq row5125Orientation.signs 8 48 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b184516371434371 box5125_4_gram19_run32_eq (run_from_eq row5125Orientation.signs 8 40 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a697 box5125_4_gram19_run40_eq (run_from_eq row5125Orientation.signs 8 32 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b184 box5125_4_gram19_run48_eq (run_from_eq row5125Orientation.signs 8 24 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210 box5125_4_gram19_run56_eq (run_from_eq row5125Orientation.signs 8 16 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295 box5125_4_gram19_run64_eq (run_from_eq row5125Orientation.signs 8 8 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b26192618241 box5125_4_gram19_run72_eq (box5125_4_gram19_run80_eq))))))))))

private def box5125_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram19_run80 0 0 6 9 (-41371205271069) false).map Grid.toRows)
private def box5125_4_gram19_left : Option (Grid 12) := box5125_4_gram19_leftRows.map Grid.ofRows
private theorem box5125_4_gram19_left_eq : splitChild? row5125Orientation.signs box5125_4_gram19_run80 0 0 6 9 (-41371205271069) false = box5125_4_gram19_left := by decide +kernel

private def box5125_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_4_gram19_run80 0 0 6 9 (-41371205271069) true).map Grid.toRows)
private def box5125_4_gram19_right : Option (Grid 12) := box5125_4_gram19_rightRows.map Grid.ofRows
private theorem box5125_4_gram19_right_eq : splitChild? row5125Orientation.signs box5125_4_gram19_run80 0 0 6 9 (-41371205271069) true = box5125_4_gram19_right := by decide +kernel

private def box5125_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_left.bind (run row5125Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5125_4_gram20_run0 : Option (Grid 12) := box5125_4_gram20_run0Rows.map Grid.ofRows
private theorem box5125_4_gram20_run0_eq : (box5125_4_gram19_left.bind (run row5125Orientation.signs 1 0x3120)) = box5125_4_gram20_run0 := by decide +kernel

private theorem box5125_4_gram20_run : box5125_4_gram19_left.bind (run row5125Orientation.signs 1 0x3120) = box5125_4_gram20_run0 :=
  box5125_4_gram20_run0_eq

def box5125_4_gram20 : Tree 12 := .close 1 0x3120
private theorem box5125_4_gram20_checked : box5125_4_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box5125_4_gram20_run (by decide +kernel)

private def box5125_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram19_right.bind (run row5125Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5125_4_gram21_run0 : Option (Grid 12) := box5125_4_gram21_run0Rows.map Grid.ofRows
private theorem box5125_4_gram21_run0_eq : (box5125_4_gram19_right.bind (run row5125Orientation.signs 1 0x3120)) = box5125_4_gram21_run0 := by decide +kernel

private theorem box5125_4_gram21_run : box5125_4_gram19_right.bind (run row5125Orientation.signs 1 0x3120) = box5125_4_gram21_run0 :=
  box5125_4_gram21_run0_eq

def box5125_4_gram21 : Tree 12 := .close 1 0x3120
private theorem box5125_4_gram21_checked : box5125_4_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box5125_4_gram21_run (by decide +kernel)

def box5125_4_gram19 : Tree 12 := .split 88 0x21baa2b8b2a8a19682b5a295b185918451b2b1728172a2b18271b2619261824151bab1a8a1969184817282b5b2614295b1848172b2a682a5a295926121303210a697a297918492613261b17681b5b1849184516376212130321065a951a7a69781b5b184b17681b5b18451637143437132617621213065a951a7a6978196b17686b598758165b17361737143437132617621652165a951a7b37687b592b56173716386ba85baa6b976b9b7a9b5a9b4a9 6 9 (-41371205271069) box5125_4_gram20 box5125_4_gram21
private theorem box5125_4_gram19_checked : box5125_4_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box5125_4_gram19_run box5125_4_gram19_left_eq box5125_4_gram19_right_eq box5125_4_gram20_checked box5125_4_gram21_checked

def box5125_4_gram15 : Tree 12 := .split 5 0xa196a6b9a697b3969163 10 11 (56675710790169) box5125_4_gram16 box5125_4_gram19
private theorem box5125_4_gram15_checked : box5125_4_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_4_gram15_run box5125_4_gram15_left_eq box5125_4_gram15_right_eq box5125_4_gram16_checked box5125_4_gram19_checked

def box5125_4_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-64837470614227) box5125_4_gram10 box5125_4_gram15
private theorem box5125_4_gram9_checked : box5125_4_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_4_gram9_run box5125_4_gram9_left_eq box5125_4_gram9_right_eq box5125_4_gram10_checked box5125_4_gram15_checked

private def box5125_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram8_right.bind (run row5125Orientation.signs 8 0x4031432140214270429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_4_gram22_run0 : Option (Grid 12) := box5125_4_gram22_run0Rows.map Grid.ofRows
private theorem box5125_4_gram22_run0_eq : (box5125_4_gram8_right.bind (run row5125Orientation.signs 8 0x4031432140214270429574a954a9a4b854b7b7a9b4a9)) = box5125_4_gram22_run0 := by decide +kernel

private def box5125_4_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_4_gram22_run0.bind (run row5125Orientation.signs 3 0x403143214021))).map Grid.toRows)
private def box5125_4_gram22_run8 : Option (Grid 12) := box5125_4_gram22_run8Rows.map Grid.ofRows
private theorem box5125_4_gram22_run8_eq : (box5125_4_gram22_run0.bind (run row5125Orientation.signs 3 0x403143214021)) = box5125_4_gram22_run8 := by decide +kernel

private theorem box5125_4_gram22_run : box5125_4_gram8_right.bind (run row5125Orientation.signs 11 0x4031432140214270429574a954a9a4b854b7b7a9b4a9) = box5125_4_gram22_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x4031432140214270429574a954a9a4b854b7b7a9b4a9 box5125_4_gram22_run0_eq (box5125_4_gram22_run8_eq)

def box5125_4_gram22 : Tree 12 := .close 11 0x4031432140214270429574a954a9a4b854b7b7a9b4a9
private theorem box5125_4_gram22_checked : box5125_4_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_4_gram22_run (by decide +kernel)

def box5125_4_gram8 : Tree 12 := .split 20 0xa6972130421032105173326140317621213032107132603243713261213032107132326121303210 10 11 (95446481652429) box5125_4_gram9 box5125_4_gram22
private theorem box5125_4_gram8_checked : box5125_4_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_4_gram8_run box5125_4_gram8_left_eq box5125_4_gram8_right_eq box5125_4_gram9_checked box5125_4_gram22_checked

def box5125_4_gram0 : Tree 12 := .split 17 0x32612130321032612130321021303210326121702130321082b5ba75a17451637143 6 9 (-111770001300544) box5125_4_gram1 box5125_4_gram8
private theorem box5125_4_gram0_checked : box5125_4_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_4_start = true :=
  Tree.checkToFrom_split_eq box5125_4_gram0_run box5125_4_gram0_left_eq box5125_4_gram0_right_eq box5125_4_gram1_checked box5125_4_gram8_checked

def box5125_4 : CoherenceTree 12 := .box box5125_4_gram0

theorem box5125_4_checked : box5125_4.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5125_4_gram0)
    box5125_4_start_eq box5125_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
