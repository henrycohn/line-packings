module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box5125_3_start : Option (Grid 12) := box5125_3_startRows.map Grid.ofRows
private theorem box5125_3_start_eq : (some (angleStart row5125Pattern row5125Cuts (204896190859312, 205265626766245))) = box5125_3_start := by decide +kernel

private def box5125_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_start.bind (run row5125Orientation.signs 8 0x21303210326121303210714332612130321032612130a17451633261))).map Grid.toRows)
private def box5125_3_gram0_run0 : Option (Grid 12) := box5125_3_gram0_run0Rows.map Grid.ofRows
private theorem box5125_3_gram0_run0_eq : (box5125_3_start.bind (run row5125Orientation.signs 8 0x21303210326121303210714332612130321032612130a17451633261)) = box5125_3_gram0_run0 := by decide +kernel

private def box5125_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram0_run0.bind (run row5125Orientation.signs 6 0x213032103261213032107143))).map Grid.toRows)
private def box5125_3_gram0_run8 : Option (Grid 12) := box5125_3_gram0_run8Rows.map Grid.ofRows
private theorem box5125_3_gram0_run8_eq : (box5125_3_gram0_run0.bind (run row5125Orientation.signs 6 0x213032103261213032107143)) = box5125_3_gram0_run8 := by decide +kernel

private theorem box5125_3_gram0_run : box5125_3_start.bind (run row5125Orientation.signs 14 0x21303210326121303210714332612130321032612130a17451633261) = box5125_3_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 6 0x21303210326121303210714332612130321032612130a17451633261 box5125_3_gram0_run0_eq (box5125_3_gram0_run8_eq)

private def box5125_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram0_run8 0 0 6 9 (-111046945961444) false).map Grid.toRows)
private def box5125_3_gram0_left : Option (Grid 12) := box5125_3_gram0_leftRows.map Grid.ofRows
private theorem box5125_3_gram0_left_eq : splitChild? row5125Orientation.signs box5125_3_gram0_run8 0 0 6 9 (-111046945961444) false = box5125_3_gram0_left := by decide +kernel

private def box5125_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram0_run8 0 0 6 9 (-111046945961444) true).map Grid.toRows)
private def box5125_3_gram0_right : Option (Grid 12) := box5125_3_gram0_rightRows.map Grid.ofRows
private theorem box5125_3_gram0_right_eq : splitChild? row5125Orientation.signs box5125_3_gram0_run8 0 0 6 9 (-111046945961444) true = box5125_3_gram0_right := by decide +kernel

private def box5125_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram0_left.bind (run row5125Orientation.signs 8 0x403143713261213042103210a69571323261403121303210))).map Grid.toRows)
private def box5125_3_gram1_run0 : Option (Grid 12) := box5125_3_gram1_run0Rows.map Grid.ofRows
private theorem box5125_3_gram1_run0_eq : (box5125_3_gram0_left.bind (run row5125Orientation.signs 8 0x403143713261213042103210a69571323261403121303210)) = box5125_3_gram1_run0 := by decide +kernel

private def box5125_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram1_run0.bind (run row5125Orientation.signs 4 0x4031437132612130))).map Grid.toRows)
private def box5125_3_gram1_run8 : Option (Grid 12) := box5125_3_gram1_run8Rows.map Grid.ofRows
private theorem box5125_3_gram1_run8_eq : (box5125_3_gram1_run0.bind (run row5125Orientation.signs 4 0x4031437132612130)) = box5125_3_gram1_run8 := by decide +kernel

private theorem box5125_3_gram1_run : box5125_3_gram0_left.bind (run row5125Orientation.signs 12 0x403143713261213042103210a69571323261403121303210) = box5125_3_gram1_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x403143713261213042103210a69571323261403121303210 box5125_3_gram1_run0_eq (box5125_3_gram1_run8_eq)

private def box5125_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram1_run8 0 0 10 11 (95568913303728) false).map Grid.toRows)
private def box5125_3_gram1_left : Option (Grid 12) := box5125_3_gram1_leftRows.map Grid.ofRows
private theorem box5125_3_gram1_left_eq : splitChild? row5125Orientation.signs box5125_3_gram1_run8 0 0 10 11 (95568913303728) false = box5125_3_gram1_left := by decide +kernel

private def box5125_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram1_run8 0 0 10 11 (95568913303728) true).map Grid.toRows)
private def box5125_3_gram1_right : Option (Grid 12) := box5125_3_gram1_rightRows.map Grid.ofRows
private theorem box5125_3_gram1_right_eq : splitChild? row5125Orientation.signs box5125_3_gram1_run8 0 0 10 11 (95568913303728) true = box5125_3_gram1_right := by decide +kernel

private def box5125_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5))).map Grid.toRows)
private def box5125_3_gram2_run0 : Option (Grid 12) := box5125_3_gram2_run0Rows.map Grid.ofRows
private theorem box5125_3_gram2_run0_eq : (box5125_3_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5)) = box5125_3_gram2_run0 := by decide +kernel

private theorem box5125_3_gram2_run : box5125_3_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5) = box5125_3_gram2_run0 :=
  box5125_3_gram2_run0_eq

private def box5125_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram2_run0 0 0 6 9 (-158156286363845) false).map Grid.toRows)
private def box5125_3_gram2_left : Option (Grid 12) := box5125_3_gram2_leftRows.map Grid.ofRows
private theorem box5125_3_gram2_left_eq : splitChild? row5125Orientation.signs box5125_3_gram2_run0 0 0 6 9 (-158156286363845) false = box5125_3_gram2_left := by decide +kernel

private def box5125_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram2_run0 0 0 6 9 (-158156286363845) true).map Grid.toRows)
private def box5125_3_gram2_right : Option (Grid 12) := box5125_3_gram2_rightRows.map Grid.ofRows
private theorem box5125_3_gram2_right_eq : splitChild? row5125Orientation.signs box5125_3_gram2_run0 0 0 6 9 (-158156286363845) true = box5125_3_gram2_right := by decide +kernel

private def box5125_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9))).map Grid.toRows)
private def box5125_3_gram3_run0 : Option (Grid 12) := box5125_3_gram3_run0Rows.map Grid.ofRows
private theorem box5125_3_gram3_run0_eq : (box5125_3_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9)) = box5125_3_gram3_run0 := by decide +kernel

private theorem box5125_3_gram3_run : box5125_3_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9) = box5125_3_gram3_run0 :=
  box5125_3_gram3_run0_eq

def box5125_3_gram3 : Tree 12 := .close 2 0x976576b9
private theorem box5125_3_gram3_checked : box5125_3_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_3_gram3_run (by decide +kernel)

private def box5125_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9))).map Grid.toRows)
private def box5125_3_gram4_run0 : Option (Grid 12) := box5125_3_gram4_run0Rows.map Grid.ofRows
private theorem box5125_3_gram4_run0_eq : (box5125_3_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9)) = box5125_3_gram4_run0 := by decide +kernel

private theorem box5125_3_gram4_run : box5125_3_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9) = box5125_3_gram4_run0 :=
  box5125_3_gram4_run0_eq

private def box5125_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram4_run0 0 0 10 11 (56198589230185) false).map Grid.toRows)
private def box5125_3_gram4_left : Option (Grid 12) := box5125_3_gram4_leftRows.map Grid.ofRows
private theorem box5125_3_gram4_left_eq : splitChild? row5125Orientation.signs box5125_3_gram4_run0 0 0 10 11 (56198589230185) false = box5125_3_gram4_left := by decide +kernel

private def box5125_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram4_run0 0 0 10 11 (56198589230185) true).map Grid.toRows)
private def box5125_3_gram4_right : Option (Grid 12) := box5125_3_gram4_rightRows.map Grid.ofRows
private theorem box5125_3_gram4_right_eq : splitChild? row5125Orientation.signs box5125_3_gram4_run0 0 0 10 11 (56198589230185) true = box5125_3_gram4_right := by decide +kernel

private def box5125_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box5125_3_gram5_run0 : Option (Grid 12) := box5125_3_gram5_run0Rows.map Grid.ofRows
private theorem box5125_3_gram5_run0_eq : (box5125_3_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9)) = box5125_3_gram5_run0 := by decide +kernel

private theorem box5125_3_gram5_run : box5125_3_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9) = box5125_3_gram5_run0 :=
  box5125_3_gram5_run0_eq

def box5125_3_gram5 : Tree 12 := .close 1 0xa6b9
private theorem box5125_3_gram5_checked : box5125_3_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_3_gram5_run (by decide +kernel)

private def box5125_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram4_right.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba96b39642963296a4869376a27676a592a5a2656573647396ba86baa6b976b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_3_gram6_run0 : Option (Grid 12) := box5125_3_gram6_run0Rows.map Grid.ofRows
private theorem box5125_3_gram6_run0_eq : (box5125_3_gram4_right.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba96b39642963296a4869376a27676a592a5a2656573647396ba86baa6b976b964b9b7a9b4a9)) = box5125_3_gram6_run0 := by decide +kernel

private def box5125_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram6_run0.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba96b39642963296a4869376a27676a592a5a2656573))).map Grid.toRows)
private def box5125_3_gram6_run8 : Option (Grid 12) := box5125_3_gram6_run8Rows.map Grid.ofRows
private theorem box5125_3_gram6_run8_eq : (box5125_3_gram6_run0.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba96b39642963296a4869376a27676a592a5a2656573)) = box5125_3_gram6_run8 := by decide +kernel

private def box5125_3_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram6_run8.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba96b3964296))).map Grid.toRows)
private def box5125_3_gram6_run16 : Option (Grid 12) := box5125_3_gram6_run16Rows.map Grid.ofRows
private theorem box5125_3_gram6_run16_eq : (box5125_3_gram6_run8.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba96b3964296)) = box5125_3_gram6_run16 := by decide +kernel

private def box5125_3_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram6_run16.bind (run row5125Orientation.signs 2 0x432043b9))).map Grid.toRows)
private def box5125_3_gram6_run24 : Option (Grid 12) := box5125_3_gram6_run24Rows.map Grid.ofRows
private theorem box5125_3_gram6_run24_eq : (box5125_3_gram6_run16.bind (run row5125Orientation.signs 2 0x432043b9)) = box5125_3_gram6_run24 := by decide +kernel

private theorem box5125_3_gram6_run : box5125_3_gram4_right.bind (run row5125Orientation.signs 26 0x432043b942a9a4b8b4a692a642a6ba96b39642963296a4869376a27676a592a5a2656573647396ba86baa6b976b964b9b7a9b4a9) = box5125_3_gram6_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x432043b942a9a4b8b4a692a642a6ba96b39642963296a4869376a27676a592a5a2656573647396ba86baa6b976b964b9b7a9b4a9 box5125_3_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x432043b942a9a4b8b4a692a642a6ba96b39642963296a4869376a27676a592a5a2656573 box5125_3_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x432043b942a9a4b8b4a692a642a6ba96b3964296 box5125_3_gram6_run16_eq (box5125_3_gram6_run24_eq)))

def box5125_3_gram6 : Tree 12 := .close 26 0x432043b942a9a4b8b4a692a642a6ba96b39642963296a4869376a27676a592a5a2656573647396ba86baa6b976b964b9b7a9b4a9
private theorem box5125_3_gram6_checked : box5125_3_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_3_gram6_run (by decide +kernel)

def box5125_3_gram4 : Tree 12 := .split 2 0xa69776b9 10 11 (56198589230185) box5125_3_gram5 box5125_3_gram6
private theorem box5125_3_gram4_checked : box5125_3_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_3_gram4_run box5125_3_gram4_left_eq box5125_3_gram4_right_eq box5125_3_gram5_checked box5125_3_gram6_checked

def box5125_3_gram2 : Tree 12 := .split 2 0xa4b9b7a5 6 9 (-158156286363845) box5125_3_gram3 box5125_3_gram4
private theorem box5125_3_gram2_checked : box5125_3_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_3_gram2_run box5125_3_gram2_left_eq box5125_3_gram2_right_eq box5125_3_gram3_checked box5125_3_gram4_checked

private def box5125_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram1_right.bind (run row5125Orientation.signs 8 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9b4a8))).map Grid.toRows)
private def box5125_3_gram7_run0 : Option (Grid 12) := box5125_3_gram7_run0Rows.map Grid.ofRows
private theorem box5125_3_gram7_run0_eq : (box5125_3_gram1_right.bind (run row5125Orientation.signs 8 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9b4a8)) = box5125_3_gram7_run0 := by decide +kernel

private def box5125_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram7_run0.bind (run row5125Orientation.signs 5 0x40314321402142704320))).map Grid.toRows)
private def box5125_3_gram7_run8 : Option (Grid 12) := box5125_3_gram7_run8Rows.map Grid.ofRows
private theorem box5125_3_gram7_run8_eq : (box5125_3_gram7_run0.bind (run row5125Orientation.signs 5 0x40314321402142704320)) = box5125_3_gram7_run8 := by decide +kernel

private theorem box5125_3_gram7_run : box5125_3_gram1_right.bind (run row5125Orientation.signs 13 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9b4a8) = box5125_3_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9b4a8 box5125_3_gram7_run0_eq (box5125_3_gram7_run8_eq)

def box5125_3_gram7 : Tree 12 := .close 13 0x40314321402142704320429574a954a9a4b854b7b7a9b4a9b4a8
private theorem box5125_3_gram7_checked : box5125_3_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_3_gram7_run (by decide +kernel)

def box5125_3_gram1 : Tree 12 := .split 12 0x403143713261213042103210a69571323261403121303210 10 11 (95568913303728) box5125_3_gram2 box5125_3_gram7
private theorem box5125_3_gram1_checked : box5125_3_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_3_gram1_run box5125_3_gram1_left_eq box5125_3_gram1_right_eq box5125_3_gram2_checked box5125_3_gram7_checked

private def box5125_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram0_right.bind (run row5125Orientation.signs 8 0x7621421071323210a697213032105173326140317621213032104371326121303210326121303210))).map Grid.toRows)
private def box5125_3_gram8_run0 : Option (Grid 12) := box5125_3_gram8_run0Rows.map Grid.ofRows
private theorem box5125_3_gram8_run0_eq : (box5125_3_gram0_right.bind (run row5125Orientation.signs 8 0x7621421071323210a697213032105173326140317621213032104371326121303210326121303210)) = box5125_3_gram8_run0 := by decide +kernel

private def box5125_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram8_run0.bind (run row5125Orientation.signs 8 0x7621421071323210a6972130321051733261403176212130))).map Grid.toRows)
private def box5125_3_gram8_run8 : Option (Grid 12) := box5125_3_gram8_run8Rows.map Grid.ofRows
private theorem box5125_3_gram8_run8_eq : (box5125_3_gram8_run0.bind (run row5125Orientation.signs 8 0x7621421071323210a6972130321051733261403176212130)) = box5125_3_gram8_run8 := by decide +kernel

private def box5125_3_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram8_run8.bind (run row5125Orientation.signs 4 0x7621421071323210))).map Grid.toRows)
private def box5125_3_gram8_run16 : Option (Grid 12) := box5125_3_gram8_run16Rows.map Grid.ofRows
private theorem box5125_3_gram8_run16_eq : (box5125_3_gram8_run8.bind (run row5125Orientation.signs 4 0x7621421071323210)) = box5125_3_gram8_run16 := by decide +kernel

private theorem box5125_3_gram8_run : box5125_3_gram0_right.bind (run row5125Orientation.signs 20 0x7621421071323210a697213032105173326140317621213032104371326121303210326121303210) = box5125_3_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x7621421071323210a697213032105173326140317621213032104371326121303210326121303210 box5125_3_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x7621421071323210a6972130321051733261403176212130 box5125_3_gram8_run8_eq (box5125_3_gram8_run16_eq))

private def box5125_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram8_run16 0 0 10 11 (95568913303728) false).map Grid.toRows)
private def box5125_3_gram8_left : Option (Grid 12) := box5125_3_gram8_leftRows.map Grid.ofRows
private theorem box5125_3_gram8_left_eq : splitChild? row5125Orientation.signs box5125_3_gram8_run16 0 0 10 11 (95568913303728) false = box5125_3_gram8_left := by decide +kernel

private def box5125_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram8_run16 0 0 10 11 (95568913303728) true).map Grid.toRows)
private def box5125_3_gram8_right : Option (Grid 12) := box5125_3_gram8_rightRows.map Grid.ofRows
private theorem box5125_3_gram8_right_eq : splitChild? row5125Orientation.signs box5125_3_gram8_run16 0 0 10 11 (95568913303728) true = box5125_3_gram8_right := by decide +kernel

private def box5125_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_3_gram9_run0 : Option (Grid 12) := box5125_3_gram9_run0Rows.map Grid.ofRows
private theorem box5125_3_gram9_run0_eq : (box5125_3_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_3_gram9_run0 := by decide +kernel

private theorem box5125_3_gram9_run : box5125_3_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_3_gram9_run0 :=
  box5125_3_gram9_run0_eq

private def box5125_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram9_run0 0 0 6 9 (-63937605559043) false).map Grid.toRows)
private def box5125_3_gram9_left : Option (Grid 12) := box5125_3_gram9_leftRows.map Grid.ofRows
private theorem box5125_3_gram9_left_eq : splitChild? row5125Orientation.signs box5125_3_gram9_run0 0 0 6 9 (-63937605559043) false = box5125_3_gram9_left := by decide +kernel

private def box5125_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram9_run0 0 0 6 9 (-63937605559043) true).map Grid.toRows)
private def box5125_3_gram9_right : Option (Grid 12) := box5125_3_gram9_rightRows.map Grid.ofRows
private theorem box5125_3_gram9_right_eq : splitChild? row5125Orientation.signs box5125_3_gram9_run0 0 0 6 9 (-63937605559043) true = box5125_3_gram9_right := by decide +kernel

private def box5125_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram9_left.bind (run row5125Orientation.signs 1 0xa695))).map Grid.toRows)
private def box5125_3_gram10_run0 : Option (Grid 12) := box5125_3_gram10_run0Rows.map Grid.ofRows
private theorem box5125_3_gram10_run0_eq : (box5125_3_gram9_left.bind (run row5125Orientation.signs 1 0xa695)) = box5125_3_gram10_run0 := by decide +kernel

private theorem box5125_3_gram10_run : box5125_3_gram9_left.bind (run row5125Orientation.signs 1 0xa695) = box5125_3_gram10_run0 :=
  box5125_3_gram10_run0_eq

private def box5125_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram10_run0 0 0 10 11 (56198589230185) false).map Grid.toRows)
private def box5125_3_gram10_left : Option (Grid 12) := box5125_3_gram10_leftRows.map Grid.ofRows
private theorem box5125_3_gram10_left_eq : splitChild? row5125Orientation.signs box5125_3_gram10_run0 0 0 10 11 (56198589230185) false = box5125_3_gram10_left := by decide +kernel

private def box5125_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram10_run0 0 0 10 11 (56198589230185) true).map Grid.toRows)
private def box5125_3_gram10_right : Option (Grid 12) := box5125_3_gram10_rightRows.map Grid.ofRows
private theorem box5125_3_gram10_right_eq : splitChild? row5125Orientation.signs box5125_3_gram10_run0 0 0 10 11 (56198589230185) true = box5125_3_gram10_right := by decide +kernel

private def box5125_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram10_left.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_3_gram11_run0 : Option (Grid 12) := box5125_3_gram11_run0Rows.map Grid.ofRows
private theorem box5125_3_gram11_run0_eq : (box5125_3_gram10_left.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9)) = box5125_3_gram11_run0 := by decide +kernel

private def box5125_3_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b9))).map Grid.toRows)
private def box5125_3_gram11_run8 : Option (Grid 12) := box5125_3_gram11_run8Rows.map Grid.ofRows
private theorem box5125_3_gram11_run8_eq : (box5125_3_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b9)) = box5125_3_gram11_run8 := by decide +kernel

private def box5125_3_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram11_run8.bind (run row5125Orientation.signs 4 0x109791b661b5b165))).map Grid.toRows)
private def box5125_3_gram11_run16 : Option (Grid 12) := box5125_3_gram11_run16Rows.map Grid.ofRows
private theorem box5125_3_gram11_run16_eq : (box5125_3_gram11_run8.bind (run row5125Orientation.signs 4 0x109791b661b5b165)) = box5125_3_gram11_run16 := by decide +kernel

private theorem box5125_3_gram11_run : box5125_3_gram10_left.bind (run row5125Orientation.signs 20 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9) = box5125_3_gram11_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9 box5125_3_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x109791b661b5b165b1945194917471646473b17374b964b9 box5125_3_gram11_run8_eq (box5125_3_gram11_run16_eq))

def box5125_3_gram11 : Tree 12 := .close 20 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9
private theorem box5125_3_gram11_checked : box5125_3_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_3_gram11_run (by decide +kernel)

private def box5125_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram10_right.bind (run row5125Orientation.signs 8 0xb172b173b396918493b7b3658165b39686b59875b26565a9a4b893b787b5a6b585baa6b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_3_gram12_run0 : Option (Grid 12) := box5125_3_gram12_run0Rows.map Grid.ofRows
private theorem box5125_3_gram12_run0_eq : (box5125_3_gram10_right.bind (run row5125Orientation.signs 8 0xb172b173b396918493b7b3658165b39686b59875b26565a9a4b893b787b5a6b585baa6b9b7a9b5a9b4a9)) = box5125_3_gram12_run0 := by decide +kernel

private def box5125_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram12_run0.bind (run row5125Orientation.signs 8 0xb172b173b396918493b7b3658165b39686b59875b26565a9a4b8))).map Grid.toRows)
private def box5125_3_gram12_run8 : Option (Grid 12) := box5125_3_gram12_run8Rows.map Grid.ofRows
private theorem box5125_3_gram12_run8_eq : (box5125_3_gram12_run0.bind (run row5125Orientation.signs 8 0xb172b173b396918493b7b3658165b39686b59875b26565a9a4b8)) = box5125_3_gram12_run8 := by decide +kernel

private def box5125_3_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram12_run8.bind (run row5125Orientation.signs 5 0xb172b173b396918493b7))).map Grid.toRows)
private def box5125_3_gram12_run16 : Option (Grid 12) := box5125_3_gram12_run16Rows.map Grid.ofRows
private theorem box5125_3_gram12_run16_eq : (box5125_3_gram12_run8.bind (run row5125Orientation.signs 5 0xb172b173b396918493b7)) = box5125_3_gram12_run16 := by decide +kernel

private theorem box5125_3_gram12_run : box5125_3_gram10_right.bind (run row5125Orientation.signs 21 0xb172b173b396918493b7b3658165b39686b59875b26565a9a4b893b787b5a6b585baa6b9b7a9b5a9b4a9) = box5125_3_gram12_run16 :=
  run_from_eq row5125Orientation.signs 8 13 0xb172b173b396918493b7b3658165b39686b59875b26565a9a4b893b787b5a6b585baa6b9b7a9b5a9b4a9 box5125_3_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 5 0xb172b173b396918493b7b3658165b39686b59875b26565a9a4b8 box5125_3_gram12_run8_eq (box5125_3_gram12_run16_eq))

private def box5125_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram12_run16 0 0 6 9 (-87492275760244) false).map Grid.toRows)
private def box5125_3_gram12_left : Option (Grid 12) := box5125_3_gram12_leftRows.map Grid.ofRows
private theorem box5125_3_gram12_left_eq : splitChild? row5125Orientation.signs box5125_3_gram12_run16 0 0 6 9 (-87492275760244) false = box5125_3_gram12_left := by decide +kernel

private def box5125_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram12_run16 0 0 6 9 (-87492275760244) true).map Grid.toRows)
private def box5125_3_gram12_right : Option (Grid 12) := box5125_3_gram12_rightRows.map Grid.ofRows
private theorem box5125_3_gram12_right_eq : splitChild? row5125Orientation.signs box5125_3_gram12_run16 0 0 6 9 (-87492275760244) true = box5125_3_gram12_right := by decide +kernel

private def box5125_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram12_left.bind (run row5125Orientation.signs 8 0xa1747132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196))).map Grid.toRows)
private def box5125_3_gram13_run0 : Option (Grid 12) := box5125_3_gram13_run0Rows.map Grid.ofRows
private theorem box5125_3_gram13_run0_eq : (box5125_3_gram12_left.bind (run row5125Orientation.signs 8 0xa1747132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196)) = box5125_3_gram13_run0 := by decide +kernel

private def box5125_3_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram13_run0.bind (run row5125Orientation.signs 8 0xa1747132a461324143b993a7b396a396429692a5a265))).map Grid.toRows)
private def box5125_3_gram13_run8 : Option (Grid 12) := box5125_3_gram13_run8Rows.map Grid.ofRows
private theorem box5125_3_gram13_run8_eq : (box5125_3_gram13_run0.bind (run row5125Orientation.signs 8 0xa1747132a461324143b993a7b396a396429692a5a265)) = box5125_3_gram13_run8 := by decide +kernel

private def box5125_3_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram13_run8.bind (run row5125Orientation.signs 3 0xa1747132a461))).map Grid.toRows)
private def box5125_3_gram13_run16 : Option (Grid 12) := box5125_3_gram13_run16Rows.map Grid.ofRows
private theorem box5125_3_gram13_run16_eq : (box5125_3_gram13_run8.bind (run row5125Orientation.signs 3 0xa1747132a461)) = box5125_3_gram13_run16 := by decide +kernel

private theorem box5125_3_gram13_run : box5125_3_gram12_left.bind (run row5125Orientation.signs 19 0xa1747132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196) = box5125_3_gram13_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0xa1747132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196 box5125_3_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 3 0xa1747132a461324143b993a7b396a396429692a5a265 box5125_3_gram13_run8_eq (box5125_3_gram13_run16_eq))

def box5125_3_gram13 : Tree 12 := .close 19 0xa1747132a461324143b993a7b396a396429692a5a265a1646473a6b976b964b993b7b396a196
private theorem box5125_3_gram13_checked : box5125_3_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_3_gram13_run (by decide +kernel)

private def box5125_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram12_right.bind (run row5125Orientation.signs 8 0xb194915451b3b15353b251b2b472b352b261b396b1949184b253b16293a7b396a396429681655194b25364b965a993a791a6b396a396))).map Grid.toRows)
private def box5125_3_gram14_run0 : Option (Grid 12) := box5125_3_gram14_run0Rows.map Grid.ofRows
private theorem box5125_3_gram14_run0_eq : (box5125_3_gram12_right.bind (run row5125Orientation.signs 8 0xb194915451b3b15353b251b2b472b352b261b396b1949184b253b16293a7b396a396429681655194b25364b965a993a791a6b396a396)) = box5125_3_gram14_run0 := by decide +kernel

private def box5125_3_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram14_run0.bind (run row5125Orientation.signs 8 0xb194915451b3b15353b251b2b472b352b261b396b1949184b253b16293a7b396a39642968165))).map Grid.toRows)
private def box5125_3_gram14_run8 : Option (Grid 12) := box5125_3_gram14_run8Rows.map Grid.ofRows
private theorem box5125_3_gram14_run8_eq : (box5125_3_gram14_run0.bind (run row5125Orientation.signs 8 0xb194915451b3b15353b251b2b472b352b261b396b1949184b253b16293a7b396a39642968165)) = box5125_3_gram14_run8 := by decide +kernel

private def box5125_3_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram14_run8.bind (run row5125Orientation.signs 8 0xb194915451b3b15353b251b2b472b352b261b396b194))).map Grid.toRows)
private def box5125_3_gram14_run16 : Option (Grid 12) := box5125_3_gram14_run16Rows.map Grid.ofRows
private theorem box5125_3_gram14_run16_eq : (box5125_3_gram14_run8.bind (run row5125Orientation.signs 8 0xb194915451b3b15353b251b2b472b352b261b396b194)) = box5125_3_gram14_run16 := by decide +kernel

private def box5125_3_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram14_run16.bind (run row5125Orientation.signs 3 0xb194915451b3))).map Grid.toRows)
private def box5125_3_gram14_run24 : Option (Grid 12) := box5125_3_gram14_run24Rows.map Grid.ofRows
private theorem box5125_3_gram14_run24_eq : (box5125_3_gram14_run16.bind (run row5125Orientation.signs 3 0xb194915451b3)) = box5125_3_gram14_run24 := by decide +kernel

private theorem box5125_3_gram14_run : box5125_3_gram12_right.bind (run row5125Orientation.signs 27 0xb194915451b3b15353b251b2b472b352b261b396b1949184b253b16293a7b396a396429681655194b25364b965a993a791a6b396a396) = box5125_3_gram14_run24 :=
  run_from_eq row5125Orientation.signs 8 19 0xb194915451b3b15353b251b2b472b352b261b396b1949184b253b16293a7b396a396429681655194b25364b965a993a791a6b396a396 box5125_3_gram14_run0_eq (run_from_eq row5125Orientation.signs 8 11 0xb194915451b3b15353b251b2b472b352b261b396b1949184b253b16293a7b396a39642968165 box5125_3_gram14_run8_eq (run_from_eq row5125Orientation.signs 8 3 0xb194915451b3b15353b251b2b472b352b261b396b194 box5125_3_gram14_run16_eq (box5125_3_gram14_run24_eq)))

def box5125_3_gram14 : Tree 12 := .close 27 0xb194915451b3b15353b251b2b472b352b261b396b1949184b253b16293a7b396a396429681655194b25364b965a993a791a6b396a396
private theorem box5125_3_gram14_checked : box5125_3_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box5125_3_gram14_run (by decide +kernel)

def box5125_3_gram12 : Tree 12 := .split 21 0xb172b173b396918493b7b3658165b39686b59875b26565a9a4b893b787b5a6b585baa6b9b7a9b5a9b4a9 6 9 (-87492275760244) box5125_3_gram13 box5125_3_gram14
private theorem box5125_3_gram12_checked : box5125_3_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_3_gram12_run box5125_3_gram12_left_eq box5125_3_gram12_right_eq box5125_3_gram13_checked box5125_3_gram14_checked

def box5125_3_gram10 : Tree 12 := .split 1 0xa695 10 11 (56198589230185) box5125_3_gram11 box5125_3_gram12
private theorem box5125_3_gram10_checked : box5125_3_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_3_gram10_run box5125_3_gram10_left_eq box5125_3_gram10_right_eq box5125_3_gram11_checked box5125_3_gram12_checked

private def box5125_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163))).map Grid.toRows)
private def box5125_3_gram15_run0 : Option (Grid 12) := box5125_3_gram15_run0Rows.map Grid.ofRows
private theorem box5125_3_gram15_run0_eq : (box5125_3_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163)) = box5125_3_gram15_run0 := by decide +kernel

private theorem box5125_3_gram15_run : box5125_3_gram9_right.bind (run row5125Orientation.signs 5 0xa196a6b9a697b3969163) = box5125_3_gram15_run0 :=
  box5125_3_gram15_run0_eq

private def box5125_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram15_run0 0 0 10 11 (56198589230185) false).map Grid.toRows)
private def box5125_3_gram15_left : Option (Grid 12) := box5125_3_gram15_leftRows.map Grid.ofRows
private theorem box5125_3_gram15_left_eq : splitChild? row5125Orientation.signs box5125_3_gram15_run0 0 0 10 11 (56198589230185) false = box5125_3_gram15_left := by decide +kernel

private def box5125_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram15_run0 0 0 10 11 (56198589230185) true).map Grid.toRows)
private def box5125_3_gram15_right : Option (Grid 12) := box5125_3_gram15_rightRows.map Grid.ofRows
private theorem box5125_3_gram15_right_eq : splitChild? row5125Orientation.signs box5125_3_gram15_run0 0 0 10 11 (56198589230185) true = box5125_3_gram15_right := by decide +kernel

private def box5125_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram15_left.bind (run row5125Orientation.signs 7 0xa48774b993b7b48787bab7a9b5a9))).map Grid.toRows)
private def box5125_3_gram16_run0 : Option (Grid 12) := box5125_3_gram16_run0Rows.map Grid.ofRows
private theorem box5125_3_gram16_run0_eq : (box5125_3_gram15_left.bind (run row5125Orientation.signs 7 0xa48774b993b7b48787bab7a9b5a9)) = box5125_3_gram16_run0 := by decide +kernel

private theorem box5125_3_gram16_run : box5125_3_gram15_left.bind (run row5125Orientation.signs 7 0xa48774b993b7b48787bab7a9b5a9) = box5125_3_gram16_run0 :=
  box5125_3_gram16_run0_eq

private def box5125_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram16_run0 0 0 6 9 (-40382935357843) false).map Grid.toRows)
private def box5125_3_gram16_left : Option (Grid 12) := box5125_3_gram16_leftRows.map Grid.ofRows
private theorem box5125_3_gram16_left_eq : splitChild? row5125Orientation.signs box5125_3_gram16_run0 0 0 6 9 (-40382935357843) false = box5125_3_gram16_left := by decide +kernel

private def box5125_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_3_gram16_run0 0 0 6 9 (-40382935357843) true).map Grid.toRows)
private def box5125_3_gram16_right : Option (Grid 12) := box5125_3_gram16_rightRows.map Grid.ofRows
private theorem box5125_3_gram16_right_eq : splitChild? row5125Orientation.signs box5125_3_gram16_run0 0 0 6 9 (-40382935357843) true = box5125_3_gram16_right := by decide +kernel

private def box5125_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram16_left.bind (run row5125Orientation.signs 8 0x615265b151ba51b6b1a6b176b194a69376a965a9b1a993a791a6a396a196a693a6b976b993b7b396))).map Grid.toRows)
private def box5125_3_gram17_run0 : Option (Grid 12) := box5125_3_gram17_run0Rows.map Grid.ofRows
private theorem box5125_3_gram17_run0_eq : (box5125_3_gram16_left.bind (run row5125Orientation.signs 8 0x615265b151ba51b6b1a6b176b194a69376a965a9b1a993a791a6a396a196a693a6b976b993b7b396)) = box5125_3_gram17_run0 := by decide +kernel

private def box5125_3_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram17_run0.bind (run row5125Orientation.signs 8 0x615265b151ba51b6b1a6b176b194a69376a965a9b1a993a7))).map Grid.toRows)
private def box5125_3_gram17_run8 : Option (Grid 12) := box5125_3_gram17_run8Rows.map Grid.ofRows
private theorem box5125_3_gram17_run8_eq : (box5125_3_gram17_run0.bind (run row5125Orientation.signs 8 0x615265b151ba51b6b1a6b176b194a69376a965a9b1a993a7)) = box5125_3_gram17_run8 := by decide +kernel

private def box5125_3_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram17_run8.bind (run row5125Orientation.signs 4 0x615265b151ba51b6))).map Grid.toRows)
private def box5125_3_gram17_run16 : Option (Grid 12) := box5125_3_gram17_run16Rows.map Grid.ofRows
private theorem box5125_3_gram17_run16_eq : (box5125_3_gram17_run8.bind (run row5125Orientation.signs 4 0x615265b151ba51b6)) = box5125_3_gram17_run16 := by decide +kernel

private theorem box5125_3_gram17_run : box5125_3_gram16_left.bind (run row5125Orientation.signs 20 0x615265b151ba51b6b1a6b176b194a69376a965a9b1a993a791a6a396a196a693a6b976b993b7b396) = box5125_3_gram17_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x615265b151ba51b6b1a6b176b194a69376a965a9b1a993a791a6a396a196a693a6b976b993b7b396 box5125_3_gram17_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x615265b151ba51b6b1a6b176b194a69376a965a9b1a993a7 box5125_3_gram17_run8_eq (box5125_3_gram17_run16_eq))

def box5125_3_gram17 : Tree 12 := .close 20 0x615265b151ba51b6b1a6b176b194a69376a965a9b1a993a791a6a396a196a693a6b976b993b7b396
private theorem box5125_3_gram17_checked : box5125_3_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box5125_3_gram17_run (by decide +kernel)

private def box5125_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram16_right.bind (run row5125Orientation.signs 8 0x504354a2a4725062604260326431403143214270421042ba65a9b2a6a2954072926140314321a6b964b9a697a297429591639261))).map Grid.toRows)
private def box5125_3_gram18_run0 : Option (Grid 12) := box5125_3_gram18_run0Rows.map Grid.ofRows
private theorem box5125_3_gram18_run0_eq : (box5125_3_gram16_right.bind (run row5125Orientation.signs 8 0x504354a2a4725062604260326431403143214270421042ba65a9b2a6a2954072926140314321a6b964b9a697a297429591639261)) = box5125_3_gram18_run0 := by decide +kernel

private def box5125_3_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram18_run0.bind (run row5125Orientation.signs 8 0x504354a2a4725062604260326431403143214270421042ba65a9b2a6a295407292614031))).map Grid.toRows)
private def box5125_3_gram18_run8 : Option (Grid 12) := box5125_3_gram18_run8Rows.map Grid.ofRows
private theorem box5125_3_gram18_run8_eq : (box5125_3_gram18_run0.bind (run row5125Orientation.signs 8 0x504354a2a4725062604260326431403143214270421042ba65a9b2a6a295407292614031)) = box5125_3_gram18_run8 := by decide +kernel

private def box5125_3_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram18_run8.bind (run row5125Orientation.signs 8 0x504354a2a4725062604260326431403143214270))).map Grid.toRows)
private def box5125_3_gram18_run16 : Option (Grid 12) := box5125_3_gram18_run16Rows.map Grid.ofRows
private theorem box5125_3_gram18_run16_eq : (box5125_3_gram18_run8.bind (run row5125Orientation.signs 8 0x504354a2a4725062604260326431403143214270)) = box5125_3_gram18_run16 := by decide +kernel

private def box5125_3_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram18_run16.bind (run row5125Orientation.signs 2 0x504354a2))).map Grid.toRows)
private def box5125_3_gram18_run24 : Option (Grid 12) := box5125_3_gram18_run24Rows.map Grid.ofRows
private theorem box5125_3_gram18_run24_eq : (box5125_3_gram18_run16.bind (run row5125Orientation.signs 2 0x504354a2)) = box5125_3_gram18_run24 := by decide +kernel

private theorem box5125_3_gram18_run : box5125_3_gram16_right.bind (run row5125Orientation.signs 26 0x504354a2a4725062604260326431403143214270421042ba65a9b2a6a2954072926140314321a6b964b9a697a297429591639261) = box5125_3_gram18_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x504354a2a4725062604260326431403143214270421042ba65a9b2a6a2954072926140314321a6b964b9a697a297429591639261 box5125_3_gram18_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x504354a2a4725062604260326431403143214270421042ba65a9b2a6a295407292614031 box5125_3_gram18_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x504354a2a4725062604260326431403143214270 box5125_3_gram18_run16_eq (box5125_3_gram18_run24_eq)))

def box5125_3_gram18 : Tree 12 := .close 26 0x504354a2a4725062604260326431403143214270421042ba65a9b2a6a2954072926140314321a6b964b9a697a297429591639261
private theorem box5125_3_gram18_checked : box5125_3_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box5125_3_gram18_run (by decide +kernel)

def box5125_3_gram16 : Tree 12 := .split 7 0xa48774b993b7b48787bab7a9b5a9 6 9 (-40382935357843) box5125_3_gram17 box5125_3_gram18
private theorem box5125_3_gram16_checked : box5125_3_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box5125_3_gram16_run box5125_3_gram16_left_eq box5125_3_gram16_right_eq box5125_3_gram17_checked box5125_3_gram18_checked

private def box5125_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram15_right.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b18451638172713232617621652165a951a7b17687b592b582b56173716386ba85baa6b976b9b7a9b5a9b4a9b1a9))).map Grid.toRows)
private def box5125_3_gram19_run0 : Option (Grid 12) := box5125_3_gram19_run0Rows.map Grid.ofRows
private theorem box5125_3_gram19_run0_eq : (box5125_3_gram15_right.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b18451638172713232617621652165a951a7b17687b592b582b56173716386ba85baa6b976b9b7a9b5a9b4a9b1a9)) = box5125_3_gram19_run0 := by decide +kernel

private def box5125_3_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run0.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b18451638172713232617621652165a951a7b17687b592b582b561737163))).map Grid.toRows)
private def box5125_3_gram19_run8 : Option (Grid 12) := box5125_3_gram19_run8Rows.map Grid.ofRows
private theorem box5125_3_gram19_run8_eq : (box5125_3_gram19_run0.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b18451638172713232617621652165a951a7b17687b592b582b561737163)) = box5125_3_gram19_run8 := by decide +kernel

private def box5125_3_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run8.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b184516381727132326176216521))).map Grid.toRows)
private def box5125_3_gram19_run16 : Option (Grid 12) := box5125_3_gram19_run16Rows.map Grid.ofRows
private theorem box5125_3_gram19_run16_eq : (box5125_3_gram19_run8.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b184516381727132326176216521)) = box5125_3_gram19_run16 := by decide +kernel

private def box5125_3_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run16.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b59875))).map Grid.toRows)
private def box5125_3_gram19_run24 : Option (Grid 12) := box5125_3_gram19_run24Rows.map Grid.ofRows
private theorem box5125_3_gram19_run24_eq : (box5125_3_gram19_run16.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b59875)) = box5125_3_gram19_run24 := by decide +kernel

private def box5125_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run24.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b1849184516343713261))).map Grid.toRows)
private def box5125_3_gram19_run32 : Option (Grid 12) := box5125_3_gram19_run32Rows.map Grid.ofRows
private theorem box5125_3_gram19_run32_eq : (box5125_3_gram19_run24.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b1849184516343713261)) = box5125_3_gram19_run32 := by decide +kernel

private def box5125_3_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run32.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697))).map Grid.toRows)
private def box5125_3_gram19_run40 : Option (Grid 12) := box5125_3_gram19_run40Rows.map Grid.ofRows
private theorem box5125_3_gram19_run40_eq : (box5125_3_gram19_run32.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697)) = box5125_3_gram19_run40 := by decide +kernel

private def box5125_3_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run40.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b1849184617351637132))).map Grid.toRows)
private def box5125_3_gram19_run48 : Option (Grid 12) := box5125_3_gram19_run48Rows.map Grid.ofRows
private theorem box5125_3_gram19_run48_eq : (box5125_3_gram19_run40.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b1849184617351637132)) = box5125_3_gram19_run48 := by decide +kernel

private def box5125_3_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run48.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a297))).map Grid.toRows)
private def box5125_3_gram19_run56 : Option (Grid 12) := box5125_3_gram19_run56Rows.map Grid.ofRows
private theorem box5125_3_gram19_run56_eq : (box5125_3_gram19_run48.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a297)) = box5125_3_gram19_run56 := by decide +kernel

private def box5125_3_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run56.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b1849184))).map Grid.toRows)
private def box5125_3_gram19_run64 : Option (Grid 12) := box5125_3_gram19_run64Rows.map Grid.ofRows
private theorem box5125_3_gram19_run64_eq : (box5125_3_gram19_run56.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b1849184)) = box5125_3_gram19_run64 := by decide +kernel

private def box5125_3_gram19_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run64.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210))).map Grid.toRows)
private def box5125_3_gram19_run72 : Option (Grid 12) := box5125_3_gram19_run72Rows.map Grid.ofRows
private theorem box5125_3_gram19_run72_eq : (box5125_3_gram19_run64.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210)) = box5125_3_gram19_run72 := by decide +kernel

private def box5125_3_gram19_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run72.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a0628062))).map Grid.toRows)
private def box5125_3_gram19_run80 : Option (Grid 12) := box5125_3_gram19_run80Rows.map Grid.ofRows
private theorem box5125_3_gram19_run80_eq : (box5125_3_gram19_run72.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a0628062)) = box5125_3_gram19_run80 := by decide +kernel

private def box5125_3_gram19_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run80.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a196))).map Grid.toRows)
private def box5125_3_gram19_run88 : Option (Grid 12) := box5125_3_gram19_run88Rows.map Grid.ofRows
private theorem box5125_3_gram19_run88_eq : (box5125_3_gram19_run80.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a196)) = box5125_3_gram19_run88 := by decide +kernel

private def box5125_3_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run88.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b261))).map Grid.toRows)
private def box5125_3_gram19_run96 : Option (Grid 12) := box5125_3_gram19_run96Rows.map Grid.ofRows
private theorem box5125_3_gram19_run96_eq : (box5125_3_gram19_run88.bind (run row5125Orientation.signs 8 0xa0b8b085b075a0758075807487a24072b062a2b18271b261)) = box5125_3_gram19_run96 := by decide +kernel

private def box5125_3_gram19_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram19_run96.bind (run row5125Orientation.signs 4 0xa0b8b085b075a075))).map Grid.toRows)
private def box5125_3_gram19_run104 : Option (Grid 12) := box5125_3_gram19_run104Rows.map Grid.ofRows
private theorem box5125_3_gram19_run104_eq : (box5125_3_gram19_run96.bind (run row5125Orientation.signs 4 0xa0b8b085b075a075)) = box5125_3_gram19_run104 := by decide +kernel

private theorem box5125_3_gram19_run : box5125_3_gram15_right.bind (run row5125Orientation.signs 108 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b18451638172713232617621652165a951a7b17687b592b582b56173716386ba85baa6b976b9b7a9b5a9b4a9b1a9) = box5125_3_gram19_run104 :=
  run_from_eq row5125Orientation.signs 8 100 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b18451638172713232617621652165a951a7b17687b592b582b56173716386ba85baa6b976b9b7a9b5a9b4a9b1a9 box5125_3_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 92 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b18451638172713232617621652165a951a7b17687b592b582b561737163 box5125_3_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 84 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b184516381727132326176216521 box5125_3_gram19_run16_eq (run_from_eq row5125Orientation.signs 8 76 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b59875 box5125_3_gram19_run24_eq (run_from_eq row5125Orientation.signs 8 68 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b1849184516343713261 box5125_3_gram19_run32_eq (run_from_eq row5125Orientation.signs 8 60 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697 box5125_3_gram19_run40_eq (run_from_eq row5125Orientation.signs 8 52 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b1849184617351637132 box5125_3_gram19_run48_eq (run_from_eq row5125Orientation.signs 8 44 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a297 box5125_3_gram19_run56_eq (run_from_eq row5125Orientation.signs 8 36 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b1849184 box5125_3_gram19_run64_eq (run_from_eq row5125Orientation.signs 8 28 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210 box5125_3_gram19_run72_eq (run_from_eq row5125Orientation.signs 8 20 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a0628062 box5125_3_gram19_run80_eq (run_from_eq row5125Orientation.signs 8 12 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a196 box5125_3_gram19_run88_eq (run_from_eq row5125Orientation.signs 8 4 0xa0b8b085b075a0758075807487a24072b062a2b18271b261 box5125_3_gram19_run96_eq (box5125_3_gram19_run104_eq)))))))))))))

def box5125_3_gram19 : Tree 12 := .close 108 0xa0b8b085b075a0758075807487a24072b062a2b18271b2618041a03142b8b2a8b1a8a3975087a19682b5a2959184817280724072a062806250628271b26192618241804121304210321081b5b2a582a5a2954295b18491847132603292612130321093b751a7a29791a6b17681b5b184918461735163713292613261403176212130321065a9a697b17686b581b5b18491845163437132617621213065a951a7a697b17681b598758165b18451638172713232617621652165a951a7b17687b592b582b56173716386ba85baa6b976b9b7a9b5a9b4a9b1a9
private theorem box5125_3_gram19_checked : box5125_3_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box5125_3_gram19_run (by decide +kernel)

def box5125_3_gram15 : Tree 12 := .split 5 0xa196a6b9a697b3969163 10 11 (56198589230185) box5125_3_gram16 box5125_3_gram19
private theorem box5125_3_gram15_checked : box5125_3_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_3_gram15_run box5125_3_gram15_left_eq box5125_3_gram15_right_eq box5125_3_gram16_checked box5125_3_gram19_checked

def box5125_3_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-63937605559043) box5125_3_gram10 box5125_3_gram15
private theorem box5125_3_gram9_checked : box5125_3_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_3_gram9_run box5125_3_gram9_left_eq box5125_3_gram9_right_eq box5125_3_gram10_checked box5125_3_gram15_checked

private def box5125_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram8_right.bind (run row5125Orientation.signs 8 0x4031432140214270429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_3_gram20_run0 : Option (Grid 12) := box5125_3_gram20_run0Rows.map Grid.ofRows
private theorem box5125_3_gram20_run0_eq : (box5125_3_gram8_right.bind (run row5125Orientation.signs 8 0x4031432140214270429574a954a9a4b854b7b7a9b4a9)) = box5125_3_gram20_run0 := by decide +kernel

private def box5125_3_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_3_gram20_run0.bind (run row5125Orientation.signs 3 0x403143214021))).map Grid.toRows)
private def box5125_3_gram20_run8 : Option (Grid 12) := box5125_3_gram20_run8Rows.map Grid.ofRows
private theorem box5125_3_gram20_run8_eq : (box5125_3_gram20_run0.bind (run row5125Orientation.signs 3 0x403143214021)) = box5125_3_gram20_run8 := by decide +kernel

private theorem box5125_3_gram20_run : box5125_3_gram8_right.bind (run row5125Orientation.signs 11 0x4031432140214270429574a954a9a4b854b7b7a9b4a9) = box5125_3_gram20_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x4031432140214270429574a954a9a4b854b7b7a9b4a9 box5125_3_gram20_run0_eq (box5125_3_gram20_run8_eq)

def box5125_3_gram20 : Tree 12 := .close 11 0x4031432140214270429574a954a9a4b854b7b7a9b4a9
private theorem box5125_3_gram20_checked : box5125_3_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_3_gram20_run (by decide +kernel)

def box5125_3_gram8 : Tree 12 := .split 20 0x7621421071323210a697213032105173326140317621213032104371326121303210326121303210 10 11 (95568913303728) box5125_3_gram9 box5125_3_gram20
private theorem box5125_3_gram8_checked : box5125_3_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_3_gram8_run box5125_3_gram8_left_eq box5125_3_gram8_right_eq box5125_3_gram9_checked box5125_3_gram20_checked

def box5125_3_gram0 : Tree 12 := .split 14 0x21303210326121303210714332612130321032612130a17451633261 6 9 (-111046945961444) box5125_3_gram1 box5125_3_gram8
private theorem box5125_3_gram0_checked : box5125_3_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_3_start = true :=
  Tree.checkToFrom_split_eq box5125_3_gram0_run box5125_3_gram0_left_eq box5125_3_gram0_right_eq box5125_3_gram1_checked box5125_3_gram8_checked

def box5125_3 : CoherenceTree 12 := .box box5125_3_gram0

theorem box5125_3_checked : box5125_3.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5125_3_gram0)
    box5125_3_start_eq box5125_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
