module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box5091_7_start : Option (Grid 12) := box5091_7_startRows.map Grid.ofRows
private theorem box5091_7_start_eq : (some (angleStart row5091Pattern row5091Cuts (206373934487043, 206743370393976))) = box5091_7_start := by decide +kernel

private def box5091_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_start.bind (run row5091Orientation.signs 8 0x213065b23261403121303210b5a951634381326121303210))).map Grid.toRows)
private def box5091_7_gram0_run0 : Option (Grid 12) := box5091_7_gram0_run0Rows.map Grid.ofRows
private theorem box5091_7_gram0_run0_eq : (box5091_7_start.bind (run row5091Orientation.signs 8 0x213065b23261403121303210b5a951634381326121303210)) = box5091_7_gram0_run0 := by decide +kernel

private def box5091_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram0_run0.bind (run row5091Orientation.signs 4 0x213065b232614031))).map Grid.toRows)
private def box5091_7_gram0_run8 : Option (Grid 12) := box5091_7_gram0_run8Rows.map Grid.ofRows
private theorem box5091_7_gram0_run8_eq : (box5091_7_gram0_run0.bind (run row5091Orientation.signs 4 0x213065b232614031)) = box5091_7_gram0_run8 := by decide +kernel

private theorem box5091_7_gram0_run : box5091_7_start.bind (run row5091Orientation.signs 12 0x213065b23261403121303210b5a951634381326121303210) = box5091_7_gram0_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x213065b23261403121303210b5a951634381326121303210 box5091_7_gram0_run0_eq (box5091_7_gram0_run8_eq)

private def box5091_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram0_run8 0 0 6 7 (117582302744343) false).map Grid.toRows)
private def box5091_7_gram0_left : Option (Grid 12) := box5091_7_gram0_leftRows.map Grid.ofRows
private theorem box5091_7_gram0_left_eq : splitChild? row5091Orientation.signs box5091_7_gram0_run8 0 0 6 7 (117582302744343) false = box5091_7_gram0_left := by decide +kernel

private def box5091_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram0_run8 0 0 6 7 (117582302744343) true).map Grid.toRows)
private def box5091_7_gram0_right : Option (Grid 12) := box5091_7_gram0_rightRows.map Grid.ofRows
private theorem box5091_7_gram0_right_eq : splitChild? row5091Orientation.signs box5091_7_gram0_run8 0 0 6 7 (117582302744343) true = box5091_7_gram0_right := by decide +kernel

private def box5091_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram0_left.bind (run row5091Orientation.signs 2 0x32b7b376))).map Grid.toRows)
private def box5091_7_gram1_run0 : Option (Grid 12) := box5091_7_gram1_run0Rows.map Grid.ofRows
private theorem box5091_7_gram1_run0_eq : (box5091_7_gram0_left.bind (run row5091Orientation.signs 2 0x32b7b376)) = box5091_7_gram1_run0 := by decide +kernel

private theorem box5091_7_gram1_run : box5091_7_gram0_left.bind (run row5091Orientation.signs 2 0x32b7b376) = box5091_7_gram1_run0 :=
  box5091_7_gram1_run0_eq

private def box5091_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram1_run0 0 0 5 6 (104235779372519) false).map Grid.toRows)
private def box5091_7_gram1_left : Option (Grid 12) := box5091_7_gram1_leftRows.map Grid.ofRows
private theorem box5091_7_gram1_left_eq : splitChild? row5091Orientation.signs box5091_7_gram1_run0 0 0 5 6 (104235779372519) false = box5091_7_gram1_left := by decide +kernel

private def box5091_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram1_run0 0 0 5 6 (104235779372519) true).map Grid.toRows)
private def box5091_7_gram1_right : Option (Grid 12) := box5091_7_gram1_rightRows.map Grid.ofRows
private theorem box5091_7_gram1_right_eq : splitChild? row5091Orientation.signs box5091_7_gram1_run0 0 0 5 6 (104235779372519) true = box5091_7_gram1_right := by decide +kernel

private def box5091_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram1_left.bind (run row5091Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5091_7_gram2_run0 : Option (Grid 12) := box5091_7_gram2_run0Rows.map Grid.ofRows
private theorem box5091_7_gram2_run0_eq : (box5091_7_gram1_left.bind (run row5091Orientation.signs 1 0x3210)) = box5091_7_gram2_run0 := by decide +kernel

private theorem box5091_7_gram2_run : box5091_7_gram1_left.bind (run row5091Orientation.signs 1 0x3210) = box5091_7_gram2_run0 :=
  box5091_7_gram2_run0_eq

private def box5091_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram2_run0 0 0 6 7 (73791639299115) false).map Grid.toRows)
private def box5091_7_gram2_left : Option (Grid 12) := box5091_7_gram2_leftRows.map Grid.ofRows
private theorem box5091_7_gram2_left_eq : splitChild? row5091Orientation.signs box5091_7_gram2_run0 0 0 6 7 (73791639299115) false = box5091_7_gram2_left := by decide +kernel

private def box5091_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram2_run0 0 0 6 7 (73791639299115) true).map Grid.toRows)
private def box5091_7_gram2_right : Option (Grid 12) := box5091_7_gram2_rightRows.map Grid.ofRows
private theorem box5091_7_gram2_right_eq : splitChild? row5091Orientation.signs box5091_7_gram2_run0 0 0 6 7 (73791639299115) true = box5091_7_gram2_right := by decide +kernel

private def box5091_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram2_left.bind (run row5091Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5091_7_gram3_run0 : Option (Grid 12) := box5091_7_gram3_run0Rows.map Grid.ofRows
private theorem box5091_7_gram3_run0_eq : (box5091_7_gram2_left.bind (run row5091Orientation.signs 2 0x20636072)) = box5091_7_gram3_run0 := by decide +kernel

private theorem box5091_7_gram3_run : box5091_7_gram2_left.bind (run row5091Orientation.signs 2 0x20636072) = box5091_7_gram3_run0 :=
  box5091_7_gram3_run0_eq

def box5091_7_gram3 : Tree 12 := .close 2 0x20636072
private theorem box5091_7_gram3_checked : box5091_7_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_7_gram3_run (by decide +kernel)

private def box5091_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram2_right.bind (run row5091Orientation.signs 8 0xa3876032321021303210213032b7b376))).map Grid.toRows)
private def box5091_7_gram4_run0 : Option (Grid 12) := box5091_7_gram4_run0Rows.map Grid.ofRows
private theorem box5091_7_gram4_run0_eq : (box5091_7_gram2_right.bind (run row5091Orientation.signs 8 0xa3876032321021303210213032b7b376)) = box5091_7_gram4_run0 := by decide +kernel

private theorem box5091_7_gram4_run : box5091_7_gram2_right.bind (run row5091Orientation.signs 8 0xa3876032321021303210213032b7b376) = box5091_7_gram4_run0 :=
  box5091_7_gram4_run0_eq

private def box5091_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram4_run0 0 0 5 6 (62691190422649) false).map Grid.toRows)
private def box5091_7_gram4_left : Option (Grid 12) := box5091_7_gram4_leftRows.map Grid.ofRows
private theorem box5091_7_gram4_left_eq : splitChild? row5091Orientation.signs box5091_7_gram4_run0 0 0 5 6 (62691190422649) false = box5091_7_gram4_left := by decide +kernel

private def box5091_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram4_run0 0 0 5 6 (62691190422649) true).map Grid.toRows)
private def box5091_7_gram4_right : Option (Grid 12) := box5091_7_gram4_rightRows.map Grid.ofRows
private theorem box5091_7_gram4_right_eq : splitChild? row5091Orientation.signs box5091_7_gram4_run0 0 0 5 6 (62691190422649) true = box5091_7_gram4_right := by decide +kernel

private theorem box5091_7_gram5_run : box5091_7_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_7_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_7_gram4_left

private def box5091_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram4_left 0 0 6 7 (95686971021729) false).map Grid.toRows)
private def box5091_7_gram5_left : Option (Grid 12) := box5091_7_gram5_leftRows.map Grid.ofRows
private theorem box5091_7_gram5_left_eq : splitChild? row5091Orientation.signs box5091_7_gram4_left 0 0 6 7 (95686971021729) false = box5091_7_gram5_left := by decide +kernel

private def box5091_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram4_left 0 0 6 7 (95686971021729) true).map Grid.toRows)
private def box5091_7_gram5_right : Option (Grid 12) := box5091_7_gram5_rightRows.map Grid.ofRows
private theorem box5091_7_gram5_right_eq : splitChild? row5091Orientation.signs box5091_7_gram4_left 0 0 6 7 (95686971021729) true = box5091_7_gram5_right := by decide +kernel

private def box5091_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram5_left.bind (run row5091Orientation.signs 6 0x71627132213032b7b3767263))).map Grid.toRows)
private def box5091_7_gram6_run0 : Option (Grid 12) := box5091_7_gram6_run0Rows.map Grid.ofRows
private theorem box5091_7_gram6_run0_eq : (box5091_7_gram5_left.bind (run row5091Orientation.signs 6 0x71627132213032b7b3767263)) = box5091_7_gram6_run0 := by decide +kernel

private theorem box5091_7_gram6_run : box5091_7_gram5_left.bind (run row5091Orientation.signs 6 0x71627132213032b7b3767263) = box5091_7_gram6_run0 :=
  box5091_7_gram6_run0_eq

def box5091_7_gram6 : Tree 12 := .close 6 0x71627132213032b7b3767263
private theorem box5091_7_gram6_checked : box5091_7_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box5091_7_gram6_run (by decide +kernel)

private def box5091_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram5_right.bind (run row5091Orientation.signs 8 0x63727632321032767263213032b7b376))).map Grid.toRows)
private def box5091_7_gram7_run0 : Option (Grid 12) := box5091_7_gram7_run0Rows.map Grid.ofRows
private theorem box5091_7_gram7_run0_eq : (box5091_7_gram5_right.bind (run row5091Orientation.signs 8 0x63727632321032767263213032b7b376)) = box5091_7_gram7_run0 := by decide +kernel

private theorem box5091_7_gram7_run : box5091_7_gram5_right.bind (run row5091Orientation.signs 8 0x63727632321032767263213032b7b376) = box5091_7_gram7_run0 :=
  box5091_7_gram7_run0_eq

def box5091_7_gram7 : Tree 12 := .close 8 0x63727632321032767263213032b7b376
private theorem box5091_7_gram7_checked : box5091_7_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box5091_7_gram7_run (by decide +kernel)

def box5091_7_gram5 : Tree 12 := .split 0 0x0 6 7 (95686971021729) box5091_7_gram6 box5091_7_gram7
private theorem box5091_7_gram5_checked : box5091_7_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_7_gram5_run box5091_7_gram5_left_eq box5091_7_gram5_right_eq box5091_7_gram6_checked box5091_7_gram7_checked

private def box5091_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram4_right.bind (run row5091Orientation.signs 8 0xb3a5a3755341b570b563b063605351625062))).map Grid.toRows)
private def box5091_7_gram8_run0 : Option (Grid 12) := box5091_7_gram8_run0Rows.map Grid.ofRows
private theorem box5091_7_gram8_run0_eq : (box5091_7_gram4_right.bind (run row5091Orientation.signs 8 0xb3a5a3755341b570b563b063605351625062)) = box5091_7_gram8_run0 := by decide +kernel

private def box5091_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram8_run0.bind (run row5091Orientation.signs 1 0xb3a5))).map Grid.toRows)
private def box5091_7_gram8_run8 : Option (Grid 12) := box5091_7_gram8_run8Rows.map Grid.ofRows
private theorem box5091_7_gram8_run8_eq : (box5091_7_gram8_run0.bind (run row5091Orientation.signs 1 0xb3a5)) = box5091_7_gram8_run8 := by decide +kernel

private theorem box5091_7_gram8_run : box5091_7_gram4_right.bind (run row5091Orientation.signs 9 0xb3a5a3755341b570b563b063605351625062) = box5091_7_gram8_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0xb3a5a3755341b570b563b063605351625062 box5091_7_gram8_run0_eq (box5091_7_gram8_run8_eq)

def box5091_7_gram8 : Tree 12 := .close 9 0xb3a5a3755341b570b563b063605351625062
private theorem box5091_7_gram8_checked : box5091_7_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_7_gram8_run (by decide +kernel)

def box5091_7_gram4 : Tree 12 := .split 8 0xa3876032321021303210213032b7b376 5 6 (62691190422649) box5091_7_gram5 box5091_7_gram8
private theorem box5091_7_gram4_checked : box5091_7_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_7_gram4_run box5091_7_gram4_left_eq box5091_7_gram4_right_eq box5091_7_gram5_checked box5091_7_gram8_checked

def box5091_7_gram2 : Tree 12 := .split 1 0x3210 6 7 (73791639299115) box5091_7_gram3 box5091_7_gram4
private theorem box5091_7_gram2_checked : box5091_7_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_7_gram2_run box5091_7_gram2_left_eq box5091_7_gram2_right_eq box5091_7_gram3_checked box5091_7_gram4_checked

private def box5091_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram1_right.bind (run row5091Orientation.signs 8 0x204142314031435042502130541032b7b365516250626052603221303210))).map Grid.toRows)
private def box5091_7_gram9_run0 : Option (Grid 12) := box5091_7_gram9_run0Rows.map Grid.ofRows
private theorem box5091_7_gram9_run0_eq : (box5091_7_gram1_right.bind (run row5091Orientation.signs 8 0x204142314031435042502130541032b7b365516250626052603221303210)) = box5091_7_gram9_run0 := by decide +kernel

private def box5091_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram9_run0.bind (run row5091Orientation.signs 7 0x2041423140314350425021305410))).map Grid.toRows)
private def box5091_7_gram9_run8 : Option (Grid 12) := box5091_7_gram9_run8Rows.map Grid.ofRows
private theorem box5091_7_gram9_run8_eq : (box5091_7_gram9_run0.bind (run row5091Orientation.signs 7 0x2041423140314350425021305410)) = box5091_7_gram9_run8 := by decide +kernel

private theorem box5091_7_gram9_run : box5091_7_gram1_right.bind (run row5091Orientation.signs 15 0x204142314031435042502130541032b7b365516250626052603221303210) = box5091_7_gram9_run8 :=
  run_from_eq row5091Orientation.signs 8 7 0x204142314031435042502130541032b7b365516250626052603221303210 box5091_7_gram9_run0_eq (box5091_7_gram9_run8_eq)

def box5091_7_gram9 : Tree 12 := .close 15 0x204142314031435042502130541032b7b365516250626052603221303210
private theorem box5091_7_gram9_checked : box5091_7_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_7_gram9_run (by decide +kernel)

def box5091_7_gram1 : Tree 12 := .split 2 0x32b7b376 5 6 (104235779372519) box5091_7_gram2 box5091_7_gram9
private theorem box5091_7_gram1_checked : box5091_7_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_7_gram1_run box5091_7_gram1_left_eq box5091_7_gram1_right_eq box5091_7_gram2_checked box5091_7_gram9_checked

private def box5091_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram0_right.bind (run row5091Orientation.signs 8 0x32108062506260322130321032612130321032612130321032612130321085a7a387827665728762326121303210))).map Grid.toRows)
private def box5091_7_gram10_run0 : Option (Grid 12) := box5091_7_gram10_run0Rows.map Grid.ofRows
private theorem box5091_7_gram10_run0_eq : (box5091_7_gram0_right.bind (run row5091Orientation.signs 8 0x32108062506260322130321032612130321032612130321032612130321085a7a387827665728762326121303210)) = box5091_7_gram10_run0 := by decide +kernel

private def box5091_7_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram10_run0.bind (run row5091Orientation.signs 8 0x321080625062603221303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_7_gram10_run8 : Option (Grid 12) := box5091_7_gram10_run8Rows.map Grid.ofRows
private theorem box5091_7_gram10_run8_eq : (box5091_7_gram10_run0.bind (run row5091Orientation.signs 8 0x321080625062603221303210326121303210326121303210326121303210)) = box5091_7_gram10_run8 := by decide +kernel

private def box5091_7_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram10_run8.bind (run row5091Orientation.signs 7 0x3210806250626032213032103261))).map Grid.toRows)
private def box5091_7_gram10_run16 : Option (Grid 12) := box5091_7_gram10_run16Rows.map Grid.ofRows
private theorem box5091_7_gram10_run16_eq : (box5091_7_gram10_run8.bind (run row5091Orientation.signs 7 0x3210806250626032213032103261)) = box5091_7_gram10_run16 := by decide +kernel

private theorem box5091_7_gram10_run : box5091_7_gram0_right.bind (run row5091Orientation.signs 23 0x32108062506260322130321032612130321032612130321032612130321085a7a387827665728762326121303210) = box5091_7_gram10_run16 :=
  run_from_eq row5091Orientation.signs 8 15 0x32108062506260322130321032612130321032612130321032612130321085a7a387827665728762326121303210 box5091_7_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 7 0x321080625062603221303210326121303210326121303210326121303210 box5091_7_gram10_run8_eq (box5091_7_gram10_run16_eq))

private def box5091_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram10_run16 0 0 5 6 (76349698100186) false).map Grid.toRows)
private def box5091_7_gram10_left : Option (Grid 12) := box5091_7_gram10_leftRows.map Grid.ofRows
private theorem box5091_7_gram10_left_eq : splitChild? row5091Orientation.signs box5091_7_gram10_run16 0 0 5 6 (76349698100186) false = box5091_7_gram10_left := by decide +kernel

private def box5091_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram10_run16 0 0 5 6 (76349698100186) true).map Grid.toRows)
private def box5091_7_gram10_right : Option (Grid 12) := box5091_7_gram10_rightRows.map Grid.ofRows
private theorem box5091_7_gram10_right_eq : splitChild? row5091Orientation.signs box5091_7_gram10_run16 0 0 5 6 (76349698100186) true = box5091_7_gram10_right := by decide +kernel

private def box5091_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram10_left.bind (run row5091Orientation.signs 3 0x76a5a6755063))).map Grid.toRows)
private def box5091_7_gram11_run0 : Option (Grid 12) := box5091_7_gram11_run0Rows.map Grid.ofRows
private theorem box5091_7_gram11_run0_eq : (box5091_7_gram10_left.bind (run row5091Orientation.signs 3 0x76a5a6755063)) = box5091_7_gram11_run0 := by decide +kernel

private theorem box5091_7_gram11_run : box5091_7_gram10_left.bind (run row5091Orientation.signs 3 0x76a5a6755063) = box5091_7_gram11_run0 :=
  box5091_7_gram11_run0_eq

private def box5091_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram11_run0 0 0 6 7 (145530283113959) false).map Grid.toRows)
private def box5091_7_gram11_left : Option (Grid 12) := box5091_7_gram11_leftRows.map Grid.ofRows
private theorem box5091_7_gram11_left_eq : splitChild? row5091Orientation.signs box5091_7_gram11_run0 0 0 6 7 (145530283113959) false = box5091_7_gram11_left := by decide +kernel

private def box5091_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram11_run0 0 0 6 7 (145530283113959) true).map Grid.toRows)
private def box5091_7_gram11_right : Option (Grid 12) := box5091_7_gram11_rightRows.map Grid.ofRows
private theorem box5091_7_gram11_right_eq : splitChild? row5091Orientation.signs box5091_7_gram11_run0 0 0 6 7 (145530283113959) true = box5091_7_gram11_right := by decide +kernel

private def box5091_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram11_left.bind (run row5091Orientation.signs 6 0xa052b832a2b393b7b3768276))).map Grid.toRows)
private def box5091_7_gram12_run0 : Option (Grid 12) := box5091_7_gram12_run0Rows.map Grid.ofRows
private theorem box5091_7_gram12_run0_eq : (box5091_7_gram11_left.bind (run row5091Orientation.signs 6 0xa052b832a2b393b7b3768276)) = box5091_7_gram12_run0 := by decide +kernel

private theorem box5091_7_gram12_run : box5091_7_gram11_left.bind (run row5091Orientation.signs 6 0xa052b832a2b393b7b3768276) = box5091_7_gram12_run0 :=
  box5091_7_gram12_run0_eq

private def box5091_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram12_run0 0 0 5 6 (48748149786483) false).map Grid.toRows)
private def box5091_7_gram12_left : Option (Grid 12) := box5091_7_gram12_leftRows.map Grid.ofRows
private theorem box5091_7_gram12_left_eq : splitChild? row5091Orientation.signs box5091_7_gram12_run0 0 0 5 6 (48748149786483) false = box5091_7_gram12_left := by decide +kernel

private def box5091_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram12_run0 0 0 5 6 (48748149786483) true).map Grid.toRows)
private def box5091_7_gram12_right : Option (Grid 12) := box5091_7_gram12_rightRows.map Grid.ofRows
private theorem box5091_7_gram12_right_eq : splitChild? row5091Orientation.signs box5091_7_gram12_run0 0 0 5 6 (48748149786483) true = box5091_7_gram12_right := by decide +kernel

private def box5091_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram12_left.bind (run row5091Orientation.signs 3 0xb5a393659265))).map Grid.toRows)
private def box5091_7_gram13_run0 : Option (Grid 12) := box5091_7_gram13_run0Rows.map Grid.ofRows
private theorem box5091_7_gram13_run0_eq : (box5091_7_gram12_left.bind (run row5091Orientation.signs 3 0xb5a393659265)) = box5091_7_gram13_run0 := by decide +kernel

private theorem box5091_7_gram13_run : box5091_7_gram12_left.bind (run row5091Orientation.signs 3 0xb5a393659265) = box5091_7_gram13_run0 :=
  box5091_7_gram13_run0_eq

private def box5091_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram13_run0 0 0 6 7 (131556292929151) false).map Grid.toRows)
private def box5091_7_gram13_left : Option (Grid 12) := box5091_7_gram13_leftRows.map Grid.ofRows
private theorem box5091_7_gram13_left_eq : splitChild? row5091Orientation.signs box5091_7_gram13_run0 0 0 6 7 (131556292929151) false = box5091_7_gram13_left := by decide +kernel

private def box5091_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_7_gram13_run0 0 0 6 7 (131556292929151) true).map Grid.toRows)
private def box5091_7_gram13_right : Option (Grid 12) := box5091_7_gram13_rightRows.map Grid.ofRows
private theorem box5091_7_gram13_right_eq : splitChild? row5091Orientation.signs box5091_7_gram13_run0 0 0 6 7 (131556292929151) true = box5091_7_gram13_right := by decide +kernel

private def box5091_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram13_left.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b2867263706350639253b832213093baa3b753b732b7b286b876b576b3768276b173))).map Grid.toRows)
private def box5091_7_gram14_run0 : Option (Grid 12) := box5091_7_gram14_run0Rows.map Grid.ofRows
private theorem box5091_7_gram14_run0_eq : (box5091_7_gram13_left.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b2867263706350639253b832213093baa3b753b732b7b286b876b576b3768276b173)) = box5091_7_gram14_run0 := by decide +kernel

private def box5091_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram14_run0.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b2867263706350639253b832213093baa3b7))).map Grid.toRows)
private def box5091_7_gram14_run8 : Option (Grid 12) := box5091_7_gram14_run8Rows.map Grid.ofRows
private theorem box5091_7_gram14_run8_eq : (box5091_7_gram14_run0.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b2867263706350639253b832213093baa3b7)) = box5091_7_gram14_run8 := by decide +kernel

private def box5091_7_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram14_run8.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b286))).map Grid.toRows)
private def box5091_7_gram14_run16 : Option (Grid 12) := box5091_7_gram14_run16Rows.map Grid.ofRows
private theorem box5091_7_gram14_run16_eq : (box5091_7_gram14_run8.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b286)) = box5091_7_gram14_run16 := by decide +kernel

private def box5091_7_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram14_run16.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b1329132713251327130))).map Grid.toRows)
private def box5091_7_gram14_run24 : Option (Grid 12) := box5091_7_gram14_run24Rows.map Grid.ofRows
private theorem box5091_7_gram14_run24_eq : (box5091_7_gram14_run16.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b1329132713251327130)) = box5091_7_gram14_run24 := by decide +kernel

private def box5091_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram14_run24.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b28687659184617372639853925382538172))).map Grid.toRows)
private def box5091_7_gram14_run32 : Option (Grid 12) := box5091_7_gram14_run32Rows.map Grid.ofRows
private theorem box5091_7_gram14_run32_eq : (box5091_7_gram14_run24.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b28687659184617372639853925382538172)) = box5091_7_gram14_run32 := by decide +kernel

private def box5091_7_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram14_run32.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286))).map Grid.toRows)
private def box5091_7_gram14_run40 : Option (Grid 12) := box5091_7_gram14_run40Rows.map Grid.ofRows
private theorem box5091_7_gram14_run40_eq : (box5091_7_gram14_run32.bind (run row5091Orientation.signs 8 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286)) = box5091_7_gram14_run40 := by decide +kernel

private def box5091_7_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram14_run40.bind (run row5091Orientation.signs 8 0x91849853915383725362816261528532513265219321))).map Grid.toRows)
private def box5091_7_gram14_run48 : Option (Grid 12) := box5091_7_gram14_run48Rows.map Grid.ofRows
private theorem box5091_7_gram14_run48_eq : (box5091_7_gram14_run40.bind (run row5091Orientation.signs 8 0x91849853915383725362816261528532513265219321)) = box5091_7_gram14_run48 := by decide +kernel

private def box5091_7_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram14_run48.bind (run row5091Orientation.signs 3 0x918498539153))).map Grid.toRows)
private def box5091_7_gram14_run56 : Option (Grid 12) := box5091_7_gram14_run56Rows.map Grid.ofRows
private theorem box5091_7_gram14_run56_eq : (box5091_7_gram14_run48.bind (run row5091Orientation.signs 3 0x918498539153)) = box5091_7_gram14_run56 := by decide +kernel

private theorem box5091_7_gram14_run : box5091_7_gram13_left.bind (run row5091Orientation.signs 59 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b2867263706350639253b832213093baa3b753b732b7b286b876b576b3768276b173) = box5091_7_gram14_run56 :=
  run_from_eq row5091Orientation.signs 8 51 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b2867263706350639253b832213093baa3b753b732b7b286b876b576b3768276b173 box5091_7_gram14_run0_eq (run_from_eq row5091Orientation.signs 8 43 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b2867263706350639253b832213093baa3b7 box5091_7_gram14_run8_eq (run_from_eq row5091Orientation.signs 8 35 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b286 box5091_7_gram14_run16_eq (run_from_eq row5091Orientation.signs 8 27 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b1329132713251327130 box5091_7_gram14_run24_eq (run_from_eq row5091Orientation.signs 8 19 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b28687659184617372639853925382538172 box5091_7_gram14_run32_eq (run_from_eq row5091Orientation.signs 8 11 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286 box5091_7_gram14_run40_eq (run_from_eq row5091Orientation.signs 8 3 0x91849853915383725362816261528532513265219321 box5091_7_gram14_run48_eq (box5091_7_gram14_run56_eq)))))))

def box5091_7_gram14 : Tree 12 := .close 59 0x918498539153837253628162615285325132652193212130321093ba51b932b7a38783b6b286876591846173726398539253825381726152b8328532b132913271325132713021305120321032b785a787b683b6b2867263706350639253b832213093baa3b753b732b7b286b876b576b3768276b173
private theorem box5091_7_gram14_checked : box5091_7_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box5091_7_gram14_run (by decide +kernel)

private def box5091_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram13_right.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072b8322130a3b7a38787b683b632b6b286b876b5768576b3768276a67574657063))).map Grid.toRows)
private def box5091_7_gram15_run0 : Option (Grid 12) := box5091_7_gram15_run0Rows.map Grid.ofRows
private theorem box5091_7_gram15_run0_eq : (box5091_7_gram13_right.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072b8322130a3b7a38787b683b632b6b286b876b5768576b3768276a67574657063)) = box5091_7_gram15_run0 := by decide +kernel

private def box5091_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram15_run0.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072b8322130a3b7a38787b683b632b6b286))).map Grid.toRows)
private def box5091_7_gram15_run8 : Option (Grid 12) := box5091_7_gram15_run8Rows.map Grid.ofRows
private theorem box5091_7_gram15_run8_eq : (box5091_7_gram15_run0.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072b8322130a3b7a38787b683b632b6b286)) = box5091_7_gram15_run8 := by decide +kernel

private def box5091_7_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram15_run8.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072))).map Grid.toRows)
private def box5091_7_gram15_run16 : Option (Grid 12) := box5091_7_gram15_run16Rows.map Grid.ofRows
private theorem box5091_7_gram15_run16_eq : (box5091_7_gram15_run8.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072)) = box5091_7_gram15_run16 := by decide +kernel

private def box5091_7_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram15_run16.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286))).map Grid.toRows)
private def box5091_7_gram15_run24 : Option (Grid 12) := box5091_7_gram15_run24Rows.map Grid.ofRows
private theorem box5091_7_gram15_run24_eq : (box5091_7_gram15_run16.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286)) = box5091_7_gram15_run24 := by decide +kernel

private def box5091_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram15_run24.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a7))).map Grid.toRows)
private def box5091_7_gram15_run32 : Option (Grid 12) := box5091_7_gram15_run32Rows.map Grid.ofRows
private theorem box5091_7_gram15_run32_eq : (box5091_7_gram15_run24.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a7)) = box5091_7_gram15_run32 := by decide +kernel

private def box5091_7_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram15_run32.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b8328532))).map Grid.toRows)
private def box5091_7_gram15_run40 : Option (Grid 12) := box5091_7_gram15_run40Rows.map Grid.ofRows
private theorem box5091_7_gram15_run40_eq : (box5091_7_gram15_run32.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b8328532)) = box5091_7_gram15_run40 := by decide +kernel

private def box5091_7_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram15_run40.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b6))).map Grid.toRows)
private def box5091_7_gram15_run48 : Option (Grid 12) := box5091_7_gram15_run48Rows.map Grid.ofRows
private theorem box5091_7_gram15_run48_eq : (box5091_7_gram15_run40.bind (run row5091Orientation.signs 8 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b6)) = box5091_7_gram15_run48 := by decide +kernel

private def box5091_7_gram15_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram15_run48.bind (run row5091Orientation.signs 8 0x925454839283428382734253984383728732853243214270))).map Grid.toRows)
private def box5091_7_gram15_run56 : Option (Grid 12) := box5091_7_gram15_run56Rows.map Grid.ofRows
private theorem box5091_7_gram15_run56_eq : (box5091_7_gram15_run48.bind (run row5091Orientation.signs 8 0x925454839283428382734253984383728732853243214270)) = box5091_7_gram15_run56 := by decide +kernel

private def box5091_7_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram15_run56.bind (run row5091Orientation.signs 4 0x9254548392834283))).map Grid.toRows)
private def box5091_7_gram15_run64 : Option (Grid 12) := box5091_7_gram15_run64Rows.map Grid.ofRows
private theorem box5091_7_gram15_run64_eq : (box5091_7_gram15_run56.bind (run row5091Orientation.signs 4 0x9254548392834283)) = box5091_7_gram15_run64 := by decide +kernel

private theorem box5091_7_gram15_run : box5091_7_gram13_right.bind (run row5091Orientation.signs 68 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072b8322130a3b7a38787b683b632b6b286b876b5768576b3768276a67574657063) = box5091_7_gram15_run64 :=
  run_from_eq row5091Orientation.signs 8 60 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072b8322130a3b7a38787b683b632b6b286b876b5768576b3768276a67574657063 box5091_7_gram15_run0_eq (run_from_eq row5091Orientation.signs 8 52 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072b8322130a3b7a38787b683b632b6b286 box5091_7_gram15_run8_eq (run_from_eq row5091Orientation.signs 8 44 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072 box5091_7_gram15_run16_eq (run_from_eq row5091Orientation.signs 8 36 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286 box5091_7_gram15_run24_eq (run_from_eq row5091Orientation.signs 8 28 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a7 box5091_7_gram15_run32_eq (run_from_eq row5091Orientation.signs 8 20 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b8328532 box5091_7_gram15_run40_eq (run_from_eq row5091Orientation.signs 8 12 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b6 box5091_7_gram15_run48_eq (run_from_eq row5091Orientation.signs 8 4 0x925454839283428382734253984383728732853243214270 box5091_7_gram15_run56_eq (box5091_7_gram15_run64_eq))))))))

def box5091_7_gram15 : Tree 12 := .close 68 0x9254548392834283827342539843837287328532432142702130321093ba54b9a3875387428787b632b6b586b286b483b4538372b832853240314321427021304310321042a885a753a7a3874287408787b683b632b6b286827672a5a265a2b3a483748354838072b8322130a3b7a38787b683b632b6b286b876b5768576b3768276a67574657063
private theorem box5091_7_gram15_checked : box5091_7_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box5091_7_gram15_run (by decide +kernel)

def box5091_7_gram13 : Tree 12 := .split 3 0xb5a393659265 6 7 (131556292929151) box5091_7_gram14 box5091_7_gram15
private theorem box5091_7_gram13_checked : box5091_7_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box5091_7_gram13_run box5091_7_gram13_left_eq box5091_7_gram13_right_eq box5091_7_gram14_checked box5091_7_gram15_checked

private def box5091_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram12_right.bind (run row5091Orientation.signs 8 0x70a5a075a065a07370635063605350626052))).map Grid.toRows)
private def box5091_7_gram16_run0 : Option (Grid 12) := box5091_7_gram16_run0Rows.map Grid.ofRows
private theorem box5091_7_gram16_run0_eq : (box5091_7_gram12_right.bind (run row5091Orientation.signs 8 0x70a5a075a065a07370635063605350626052)) = box5091_7_gram16_run0 := by decide +kernel

private def box5091_7_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram16_run0.bind (run row5091Orientation.signs 1 0x70a5))).map Grid.toRows)
private def box5091_7_gram16_run8 : Option (Grid 12) := box5091_7_gram16_run8Rows.map Grid.ofRows
private theorem box5091_7_gram16_run8_eq : (box5091_7_gram16_run0.bind (run row5091Orientation.signs 1 0x70a5)) = box5091_7_gram16_run8 := by decide +kernel

private theorem box5091_7_gram16_run : box5091_7_gram12_right.bind (run row5091Orientation.signs 9 0x70a5a075a065a07370635063605350626052) = box5091_7_gram16_run8 :=
  run_from_eq row5091Orientation.signs 8 1 0x70a5a075a065a07370635063605350626052 box5091_7_gram16_run0_eq (box5091_7_gram16_run8_eq)

def box5091_7_gram16 : Tree 12 := .close 9 0x70a5a075a065a07370635063605350626052
private theorem box5091_7_gram16_checked : box5091_7_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box5091_7_gram16_run (by decide +kernel)

def box5091_7_gram12 : Tree 12 := .split 6 0xa052b832a2b393b7b3768276 5 6 (48748149786483) box5091_7_gram13 box5091_7_gram16
private theorem box5091_7_gram12_checked : box5091_7_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box5091_7_gram12_run box5091_7_gram12_left_eq box5091_7_gram12_right_eq box5091_7_gram13_checked box5091_7_gram16_checked

private def box5091_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram11_right.bind (run row5091Orientation.signs 8 0x8276728383728732321032b6b286b876b37687a576a572a5a285a2b3b83285322130a3b785a765a7a38732b68576b3768276a6758762))).map Grid.toRows)
private def box5091_7_gram17_run0 : Option (Grid 12) := box5091_7_gram17_run0Rows.map Grid.ofRows
private theorem box5091_7_gram17_run0_eq : (box5091_7_gram11_right.bind (run row5091Orientation.signs 8 0x8276728383728732321032b6b286b876b37687a576a572a5a285a2b3b83285322130a3b785a765a7a38732b68576b3768276a6758762)) = box5091_7_gram17_run0 := by decide +kernel

private def box5091_7_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram17_run0.bind (run row5091Orientation.signs 8 0x8276728383728732321032b6b286b876b37687a576a572a5a285a2b3b83285322130a3b785a7))).map Grid.toRows)
private def box5091_7_gram17_run8 : Option (Grid 12) := box5091_7_gram17_run8Rows.map Grid.ofRows
private theorem box5091_7_gram17_run8_eq : (box5091_7_gram17_run0.bind (run row5091Orientation.signs 8 0x8276728383728732321032b6b286b876b37687a576a572a5a285a2b3b83285322130a3b785a7)) = box5091_7_gram17_run8 := by decide +kernel

private def box5091_7_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram17_run8.bind (run row5091Orientation.signs 8 0x8276728383728732321032b6b286b876b37687a576a5))).map Grid.toRows)
private def box5091_7_gram17_run16 : Option (Grid 12) := box5091_7_gram17_run16Rows.map Grid.ofRows
private theorem box5091_7_gram17_run16_eq : (box5091_7_gram17_run8.bind (run row5091Orientation.signs 8 0x8276728383728732321032b6b286b876b37687a576a5)) = box5091_7_gram17_run16 := by decide +kernel

private def box5091_7_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram17_run16.bind (run row5091Orientation.signs 3 0x827672838372))).map Grid.toRows)
private def box5091_7_gram17_run24 : Option (Grid 12) := box5091_7_gram17_run24Rows.map Grid.ofRows
private theorem box5091_7_gram17_run24_eq : (box5091_7_gram17_run16.bind (run row5091Orientation.signs 3 0x827672838372)) = box5091_7_gram17_run24 := by decide +kernel

private theorem box5091_7_gram17_run : box5091_7_gram11_right.bind (run row5091Orientation.signs 27 0x8276728383728732321032b6b286b876b37687a576a572a5a285a2b3b83285322130a3b785a765a7a38732b68576b3768276a6758762) = box5091_7_gram17_run24 :=
  run_from_eq row5091Orientation.signs 8 19 0x8276728383728732321032b6b286b876b37687a576a572a5a285a2b3b83285322130a3b785a765a7a38732b68576b3768276a6758762 box5091_7_gram17_run0_eq (run_from_eq row5091Orientation.signs 8 11 0x8276728383728732321032b6b286b876b37687a576a572a5a285a2b3b83285322130a3b785a7 box5091_7_gram17_run8_eq (run_from_eq row5091Orientation.signs 8 3 0x8276728383728732321032b6b286b876b37687a576a5 box5091_7_gram17_run16_eq (box5091_7_gram17_run24_eq)))

def box5091_7_gram17 : Tree 12 := .close 27 0x8276728383728732321032b6b286b876b37687a576a572a5a285a2b3b83285322130a3b785a765a7a38732b68576b3768276a6758762
private theorem box5091_7_gram17_checked : box5091_7_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box5091_7_gram17_run (by decide +kernel)

def box5091_7_gram11 : Tree 12 := .split 3 0x76a5a6755063 6 7 (145530283113959) box5091_7_gram12 box5091_7_gram17
private theorem box5091_7_gram11_checked : box5091_7_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box5091_7_gram11_run box5091_7_gram11_left_eq box5091_7_gram11_right_eq box5091_7_gram12_checked box5091_7_gram17_checked

private def box5091_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram10_right.bind (run row5091Orientation.signs 8 0x50a7a086a675a07580758765a0737063765380535062))).map Grid.toRows)
private def box5091_7_gram18_run0 : Option (Grid 12) := box5091_7_gram18_run0Rows.map Grid.ofRows
private theorem box5091_7_gram18_run0_eq : (box5091_7_gram10_right.bind (run row5091Orientation.signs 8 0x50a7a086a675a07580758765a0737063765380535062)) = box5091_7_gram18_run0 := by decide +kernel

private def box5091_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_7_gram18_run0.bind (run row5091Orientation.signs 3 0x50a7a086a675))).map Grid.toRows)
private def box5091_7_gram18_run8 : Option (Grid 12) := box5091_7_gram18_run8Rows.map Grid.ofRows
private theorem box5091_7_gram18_run8_eq : (box5091_7_gram18_run0.bind (run row5091Orientation.signs 3 0x50a7a086a675)) = box5091_7_gram18_run8 := by decide +kernel

private theorem box5091_7_gram18_run : box5091_7_gram10_right.bind (run row5091Orientation.signs 11 0x50a7a086a675a07580758765a0737063765380535062) = box5091_7_gram18_run8 :=
  run_from_eq row5091Orientation.signs 8 3 0x50a7a086a675a07580758765a0737063765380535062 box5091_7_gram18_run0_eq (box5091_7_gram18_run8_eq)

def box5091_7_gram18 : Tree 12 := .close 11 0x50a7a086a675a07580758765a0737063765380535062
private theorem box5091_7_gram18_checked : box5091_7_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box5091_7_gram18_run (by decide +kernel)

def box5091_7_gram10 : Tree 12 := .split 23 0x32108062506260322130321032612130321032612130321032612130321085a7a387827665728762326121303210 5 6 (76349698100186) box5091_7_gram11 box5091_7_gram18
private theorem box5091_7_gram10_checked : box5091_7_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_7_gram10_run box5091_7_gram10_left_eq box5091_7_gram10_right_eq box5091_7_gram11_checked box5091_7_gram18_checked

def box5091_7_gram0 : Tree 12 := .split 12 0x213065b23261403121303210b5a951634381326121303210 6 7 (117582302744343) box5091_7_gram1 box5091_7_gram10
private theorem box5091_7_gram0_checked : box5091_7_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_7_start = true :=
  Tree.checkToFrom_split_eq box5091_7_gram0_run box5091_7_gram0_left_eq box5091_7_gram0_right_eq box5091_7_gram1_checked box5091_7_gram10_checked

def box5091_7 : CoherenceTree 12 := .box box5091_7_gram0

theorem box5091_7_checked : box5091_7.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5091_7_gram0)
    box5091_7_start_eq box5091_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
